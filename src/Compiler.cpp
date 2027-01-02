#include "Compiler.h"

#include "DocComments.h"
#include "ForeignABI.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "Semantics.h"

#if defined(_WIN32)
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <algorithm>
#include <cctype>
#include <chrono>
#include <random>
#else
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#if !defined(_WIN32)
extern char** environ;
#endif

namespace Rhenium
{
	namespace
	{
		void Append(std::vector<Diagnostic>& destination, std::vector<Diagnostic> source)
		{
			destination.insert(
				destination.end(),
				std::make_move_iterator(source.begin()),
				std::make_move_iterator(source.end())
			);
		}

		void DriverError(
			std::vector<Diagnostic>& diagnostics,
			const std::string&       message,
			const std::string&       detail = {}
		)
		{
			diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Driver,
					SourceSpan{},
					message,
					detail,
				}
			);
		}

		bool WriteText(
			const std::string&       path,
			const std::string&       contents,
			std::vector<Diagnostic>& diagnostics
		)
		{
			std::ofstream output(path, std::ios::binary | std::ios::trunc);
			if (!output)
			{
				DriverError(diagnostics, "cannot open output file `" + path + "`");
				return false;
			}
			output.write(contents.data(), static_cast<std::streamsize>(contents.size()));
			output.flush();
			const bool write_ok = static_cast<bool>(output);
			output.close();
			if (!write_ok || !output)
			{
				DriverError(diagnostics, "failed while writing output file `" + path + "`");
				return false;
			}
			return true;
		}

		std::string TempDirectory()
		{
#if defined(_WIN32)
			char        buf[MAX_PATH + 1]{};
			const DWORD len = GetTempPathA(static_cast<DWORD>(sizeof(buf) - 1), buf);
			std::string dir;
			if (len > 0 && len < sizeof(buf))
			{
				dir.assign(buf, len);
			}
			else if (const char* env_tmp = std::getenv("TEMP"); env_tmp && env_tmp[0] != '\0')
			{
				dir = env_tmp;
			}
			else if (const char* env_tmp2 = std::getenv("TMP"); env_tmp2 && env_tmp2[0] != '\0')
			{
				dir = env_tmp2;
			}
			else
			{
				dir = ".";
			}
			while (dir.size() > 1 && (dir.back() == '/' || dir.back() == '\\')
			       && !(dir.size() == 3 && dir[1] == ':'))
				dir.pop_back();
			return dir;
#else
			const char* env_tmp = std::getenv("TMPDIR");
			std::string dir     = (env_tmp && env_tmp[0] != '\0') ? std::string(env_tmp) : "/tmp";
			while (dir.size() > 1 && dir.back() == '/')
				dir.pop_back();
			return dir;
#endif
		}

#if defined(_WIN32)
		bool Win32FileExists(const std::string& path)
		{
			const DWORD attr = GetFileAttributesA(path.c_str());
			return attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) == 0;
		}

		bool EndsWithCaseInsensitive(std::string_view s, std::string_view suffix)
		{
			if (s.size() < suffix.size())
				return false;
			const std::size_t off = s.size() - suffix.size();
			for (std::size_t i = 0; i < suffix.size(); ++i)
			{
				if (std::tolower(static_cast<unsigned char>(s[off + i]))
				    != std::tolower(static_cast<unsigned char>(suffix[i])))
					return false;
			}
			return true;
		}

		std::string QuoteWindowsArg(std::string_view arg)
		{
			if (!arg.empty() && arg.find_first_of(" \t\n\v\"") == std::string_view::npos)
				return std::string(arg);
			std::string out;
			out.push_back('"');
			for (std::size_t i = 0; i < arg.size();)
			{
				std::size_t bs = 0;
				while (i < arg.size() && arg[i] == '\\')
				{
					++bs;
					++i;
				}
				if (i == arg.size())
				{
					out.append(bs * 2u, '\\');
					break;
				}
				if (arg[i] == '"')
				{
					out.append(bs * 2u + 1u, '\\');
					out.push_back('"');
					++i;
				}
				else
				{
					out.append(bs, '\\');
					out.push_back(arg[i]);
					++i;
				}
			}
			out.push_back('"');
			return out;
		}

		bool IsAbsoluteWindowsDir(std::string_view dir)
		{
			if (dir.size() >= 3 && std::isalpha(static_cast<unsigned char>(dir[0])) && dir[1] == ':'
			    && (dir[2] == '\\' || dir[2] == '/'))
				return true;
			if (dir.size() >= 2 && (dir[0] == '\\' || dir[0] == '/')
			    && (dir[1] == '\\' || dir[1] == '/'))
				return true;
			return false;
		}

		bool IsUnsafeBatchDriver(std::string_view path)
		{
			return EndsWithCaseInsensitive(path, ".bat") || EndsWithCaseInsensitive(path, ".cmd");
		}

		std::string ResolveWindowsExecutable(std::string_view tool, std::string& reason_out)
		{
			reason_out.clear();
			if (tool.empty())
			{
				reason_out = "empty executable path";
				return {};
			}
			if (IsUnsafeBatchDriver(tool))
			{
				reason_out = "refusing to execute batch script driver (.bat/.cmd)";
				return {};
			}
			if (tool.find_first_of("\\/") != std::string_view::npos)
			{
				auto try_full = [&](const std::string& p) -> std::string
				{
					char        full_buf[32768];
					const DWORD n = GetFullPathNameA(
						p.c_str(), static_cast<DWORD>(sizeof(full_buf)), full_buf, nullptr
					);
					if (n == 0 || n >= sizeof(full_buf))
						return {};
					std::string full(full_buf, n);
					if (IsUnsafeBatchDriver(full))
						return {};
					return Win32FileExists(full) ? full : std::string{};
				};
				const std::string raw(tool);
				if (std::string resolved = try_full(raw); !resolved.empty())
					return resolved;
				if (!EndsWithCaseInsensitive(raw, ".exe"))
				{
					if (std::string resolved = try_full(raw + ".exe"); !resolved.empty())
						return resolved;
				}
				reason_out = "executable not found";
				return {};
			}
			const char* path_env = std::getenv("PATH");
			if (!path_env || !*path_env)
			{
				reason_out = "executable not found on PATH";
				return {};
			}
			std::string_view remaining(path_env);
			while (!remaining.empty())
			{
				const std::size_t sep = remaining.find(';');
				std::string_view  dir =
					sep == std::string_view::npos ? remaining : remaining.substr(0, sep);
				while (dir.size() >= 2 && dir.front() == '"' && dir.back() == '"')
				{
					dir.remove_prefix(1);
					dir.remove_suffix(1);
				}
				// Security: skip empty and relative PATH entries (e.g. `.`) so CWD is never searched.
				if (IsAbsoluteWindowsDir(dir))
				{
					std::string base(dir);
					if (base.back() != '\\' && base.back() != '/')
						base.push_back('\\');
					base.append(tool.data(), tool.size());
					if (EndsWithCaseInsensitive(tool, ".exe"))
					{
						if (Win32FileExists(base))
							return base;
					}
					else
					{
						const std::string with_exe = base + ".exe";
						if (Win32FileExists(with_exe))
							return with_exe;
						if (Win32FileExists(base) && !IsUnsafeBatchDriver(base))
							return base;
					}
				}
				if (sep == std::string_view::npos)
					break;
				remaining.remove_prefix(sep + 1);
			}
			reason_out = "executable not found on PATH";
			return {};
		}

		std::string CreateUniqueTempDirWin32(const std::string& prefix, DWORD& out_err)
		{
			const DWORD     pid = GetCurrentProcessId();
			std::mt19937_64 rng(
				static_cast<std::uint64_t>(
					std::chrono::steady_clock::now().time_since_epoch().count()
				)
				^ (static_cast<std::uint64_t>(pid) << 32u)
			);
			out_err = 0;
			for (int attempt = 0; attempt < 256; ++attempt)
			{
				std::string candidate =
					prefix + std::to_string(pid) + "-" + std::to_string(rng());
				if (CreateDirectoryA(candidate.c_str(), nullptr))
					return candidate;
				out_err = GetLastError();
				if (out_err != ERROR_ALREADY_EXISTS)
					return {};
			}
			return {};
		}
#endif

		std::string TemporaryObject(std::vector<Diagnostic>& diagnostics)
		{
#if defined(_WIN32)
			const DWORD     pid = GetCurrentProcessId();
			std::mt19937_64 rng(
				static_cast<std::uint64_t>(
					std::chrono::steady_clock::now().time_since_epoch().count()
				)
				^ (static_cast<std::uint64_t>(pid) << 32u)
			);
			const std::string base     = TempDirectory();
			DWORD             last_err = 0;
			for (int attempt = 0; attempt < 256; ++attempt)
			{
				std::string candidate = base + "\\rhenium-" + std::to_string(pid) + "-"
				                      + std::to_string(rng()) + ".o";
				HANDLE h = CreateFileA(
					candidate.c_str(),
					GENERIC_WRITE,
					0,
					nullptr,
					CREATE_NEW,
					FILE_ATTRIBUTE_NORMAL,
					nullptr
				);
				if (h != INVALID_HANDLE_VALUE)
				{
					CloseHandle(h);
					return candidate;
				}
				last_err = GetLastError();
				if (last_err != ERROR_FILE_EXISTS)
					break;
			}
			DriverError(
				diagnostics,
				"cannot create a temporary object file",
				"Win32 error " + std::to_string(last_err)
			);
			return {};
#else
			const std::string tmpl = TempDirectory() + "/rhenium-XXXXXX";
			std::vector<char> pattern(tmpl.begin(), tmpl.end());
			pattern.push_back('\0');
			const int         descriptor = mkstemp(pattern.data());
			if (descriptor < 0)
			{
				DriverError(
					diagnostics,
					"cannot create a temporary object file",
					std::strerror(errno)
				);
				return {};
			}
			close(descriptor);
			return pattern.data();
#endif
		}

		std::string FindExecutableOnPath(std::string_view tool)
		{
#if defined(_WIN32)
			std::string ignore_reason;
			return ResolveWindowsExecutable(tool, ignore_reason);
#else
			const char* path_env = std::getenv("PATH");
			if (!path_env || !*path_env)
				return {};
			std::string_view remaining(path_env);
			while (!remaining.empty())
			{
				const std::size_t sep = remaining.find(':');
				const std::string_view dir =
					sep == std::string_view::npos ? remaining : remaining.substr(0, sep);
				if (!dir.empty())
				{
					std::string candidate(dir);
					if (candidate.back() != '/')
						candidate.push_back('/');
					candidate.append(tool.data(), tool.size());
					if (access(candidate.c_str(), X_OK) == 0)
						return candidate;
				}
				if (sep == std::string_view::npos)
					break;
				remaining.remove_prefix(sep + 1);
			}
			return {};
#endif
		}

		std::string PinnedTool(std::string_view tool)
		{
#if defined(RHENIUM_SYSTEM_BIN_DIR)
			std::string path = std::string(RHENIUM_SYSTEM_BIN_DIR) + "/" + std::string(tool);
#if defined(_WIN32)
			if (!EndsWithCaseInsensitive(tool, ".exe") && Win32FileExists(path + ".exe"))
				return path + ".exe";
			if (Win32FileExists(path))
				return path;
#else
			if (access(path.c_str(), X_OK) == 0)
				return path;
#endif
#else
			(void)tool;
#endif
			return {};
		}

		bool DriverAcceptsClangTargetFlag(std::string_view driver)
		{
			const std::size_t      slash = driver.find_last_of("/\\");
			const std::string_view base  = slash == std::string_view::npos
			                                 ? driver
			                                 : driver.substr(slash + 1);
			if (base.find("clang") != std::string_view::npos)
				return true;
#if defined(__APPLE__)
			if (base == "cc")
				return true;
#endif
			return false;
		}

		std::string LinkerDriver()
		{
			const char* configured = std::getenv("RHENIUM_CC");
			if (configured && *configured)
				return configured;
			if (std::string pinned = PinnedTool("clang"); !pinned.empty())
				return pinned;
#if defined(_WIN32)
			if (std::string on_path = FindExecutableOnPath("clang"); !on_path.empty())
				return on_path;
			if (std::string on_path = FindExecutableOnPath("gcc"); !on_path.empty())
				return on_path;
			if (std::string on_path = FindExecutableOnPath("cc"); !on_path.empty())
				return on_path;
			return "clang";
#else
			if (access("/usr/bin/clang", X_OK) == 0)
				return "/usr/bin/clang";
			if (std::string on_path = FindExecutableOnPath("clang"); !on_path.empty())
				return on_path;
			if (access("/usr/bin/cc", X_OK) == 0)
				return "/usr/bin/cc";
			if (std::string on_path = FindExecutableOnPath("cc"); !on_path.empty())
				return on_path;
			if (access("/usr/bin/gcc", X_OK) == 0)
				return "/usr/bin/gcc";
			if (std::string on_path = FindExecutableOnPath("gcc"); !on_path.empty())
				return on_path;
			return "cc";
#endif
		}

		std::string ArchiveDriver()
		{
			const char* configured = std::getenv("RHENIUM_AR");
			if (configured && *configured)
				return configured;
			if (std::string pinned = PinnedTool("llvm-ar"); !pinned.empty())
				return pinned;
#if defined(_WIN32)
			if (std::string on_path = FindExecutableOnPath("llvm-ar"); !on_path.empty())
				return on_path;
			if (std::string on_path = FindExecutableOnPath("ar"); !on_path.empty())
				return on_path;
			return "llvm-ar";
#else
			if (access("/usr/bin/llvm-ar", X_OK) == 0)
				return "/usr/bin/llvm-ar";
			if (access("/usr/bin/ar", X_OK) == 0)
				return "/usr/bin/ar";
			return "llvm-ar";
#endif
		}

		bool RunDriver(
			const std::string&       driver,
			std::vector<std::string> arguments_storage,
			std::string_view         action,
			std::vector<Diagnostic>& diagnostics
		)
		{
#if defined(_WIN32)
			std::string       resolve_err;
			const std::string resolved_exe = ResolveWindowsExecutable(driver, resolve_err);
			if (resolved_exe.empty())
			{
				DriverError(
					diagnostics,
					"failed to start native " + std::string(action) + " driver `" + driver + "`",
					resolve_err
				);
				return false;
			}
			std::string cmdline = QuoteWindowsArg(resolved_exe);
			for (const std::string& arg: arguments_storage)
			{
				cmdline.push_back(' ');
				cmdline += QuoteWindowsArg(arg);
			}
			std::vector<char> cmd_buf(cmdline.begin(), cmdline.end());
			cmd_buf.push_back('\0');

			SECURITY_ATTRIBUTES sa{};
			sa.nLength        = sizeof(sa);
			sa.bInheritHandle = TRUE;

			HANDLE read_pipe  = nullptr;
			HANDLE write_pipe = nullptr;
			bool   has_pipe   = CreatePipe(&read_pipe, &write_pipe, &sa, 0) != 0;
			if (has_pipe)
				SetHandleInformation(read_pipe, HANDLE_FLAG_INHERIT, 0);

			HANDLE nul_in = CreateFileA(
				"NUL",
				GENERIC_READ,
				FILE_SHARE_READ | FILE_SHARE_WRITE,
				&sa,
				OPEN_EXISTING,
				FILE_ATTRIBUTE_NORMAL,
				nullptr
			);

			STARTUPINFOEXA           siex{};
			siex.StartupInfo.cb = sizeof(siex);
			HANDLE                   inherit_list[2]{};
			DWORD                    inherit_count = 0;
			if (has_pipe)
			{
				siex.StartupInfo.dwFlags    = STARTF_USESTDHANDLES;
				siex.StartupInfo.hStdInput  =
					nul_in != INVALID_HANDLE_VALUE ? nul_in : GetStdHandle(STD_INPUT_HANDLE);
				siex.StartupInfo.hStdOutput = write_pipe;
				siex.StartupInfo.hStdError  = write_pipe;
				inherit_list[inherit_count++] = write_pipe;
				if (nul_in != INVALID_HANDLE_VALUE)
					inherit_list[inherit_count++] = nul_in;
			}

			std::vector<char> attr_buf;
			bool              has_attr_list = false;
			if (inherit_count > 0)
			{
				SIZE_T attr_size = 0;
				InitializeProcThreadAttributeList(nullptr, 1, 0, &attr_size);
				if (attr_size > 0)
				{
					attr_buf.resize(attr_size);
					auto* attr_list =
						reinterpret_cast<LPPROC_THREAD_ATTRIBUTE_LIST>(attr_buf.data());
					if (InitializeProcThreadAttributeList(attr_list, 1, 0, &attr_size))
					{
						if (UpdateProcThreadAttribute(
						        attr_list,
						        0,
						        PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
						        inherit_list,
						        inherit_count * sizeof(HANDLE),
						        nullptr,
						        nullptr
						    ))
						{
							siex.lpAttributeList = attr_list;
							has_attr_list        = true;
						}
						else
						{
							DeleteProcThreadAttributeList(attr_list);
						}
					}
				}
			}

			PROCESS_INFORMATION pi{};
			const DWORD         create_flags =
				CREATE_NO_WINDOW | (has_attr_list ? EXTENDED_STARTUPINFO_PRESENT : 0u);
			const BOOL ok = CreateProcessA(
				resolved_exe.c_str(),
				cmd_buf.data(),
				nullptr,
				nullptr,
				inherit_count > 0 ? TRUE : FALSE,
				create_flags,
				nullptr,
				nullptr,
				&siex.StartupInfo,
				&pi
			);
			const DWORD spawn_err = ok ? 0u : GetLastError();
			if (has_attr_list)
				DeleteProcThreadAttributeList(siex.lpAttributeList);
			if (nul_in != INVALID_HANDLE_VALUE)
				CloseHandle(nul_in);
			if (has_pipe)
				CloseHandle(write_pipe);
			if (!ok)
			{
				if (has_pipe)
					CloseHandle(read_pipe);
				DriverError(
					diagnostics,
					"failed to start native " + std::string(action) + " driver `" + driver + "`",
					"Win32 error " + std::to_string(spawn_err)
				);
				return false;
			}
			CloseHandle(pi.hThread);

			std::string child_output;
			if (has_pipe)
			{
				char  buf[1024];
				DWORD got = 0;
				while (ReadFile(read_pipe, buf, static_cast<DWORD>(sizeof(buf)), &got, nullptr)
				       && got > 0)
				{
					if (child_output.size() < 8192u)
						child_output.append(
							buf,
							std::min<std::size_t>(
								static_cast<std::size_t>(got), 8192u - child_output.size()
							)
						);
				}
				CloseHandle(read_pipe);
				while (!child_output.empty()
				       && (child_output.back() == '\n' || child_output.back() == '\r'
				           || child_output.back() == ' ' || child_output.back() == '\t'))
					child_output.pop_back();
			}

			const DWORD wait_rc = WaitForSingleObject(pi.hProcess, INFINITE);
			DWORD       exit_code = 1;
			const BOOL  got_code  = (wait_rc == WAIT_OBJECT_0)
			                        && GetExitCodeProcess(pi.hProcess, &exit_code);
			const DWORD wait_err  = got_code ? 0u : GetLastError();
			CloseHandle(pi.hProcess);

			if (wait_rc != WAIT_OBJECT_0 || !got_code)
			{
				DriverError(
					diagnostics,
					"failed while waiting for native " + std::string(action),
					"Win32 error " + std::to_string(wait_err)
				);
				return false;
			}
			if (exit_code != 0)
			{
				std::string detail = "exit status " + std::to_string(exit_code);
				if (!child_output.empty())
					detail += ": " + child_output;
				DriverError(
					diagnostics,
					"native " + std::string(action) + " failed",
					std::move(detail)
				);
				return false;
			}
			if (!child_output.empty())
			{
				diagnostics.push_back(Diagnostic{
					DiagnosticSeverity::Warning,
					DiagnosticPhase::Driver,
					SourceSpan{},
					"native " + std::string(action) + " driver output",
					std::move(child_output),
				});
			}
			return true;
#else
			arguments_storage.insert(arguments_storage.begin(), driver);
			std::vector<char*> arguments;
			arguments.reserve(arguments_storage.size() + 1);
			for (std::string& argument: arguments_storage)
				arguments.push_back(argument.data());
			arguments.push_back(nullptr);

			int  pipe_fds[2] = {-1, -1};
			bool has_pipe    = ::pipe(pipe_fds) == 0;
			posix_spawn_file_actions_t actions;
			bool                       actions_init = false;
			if (has_pipe)
			{
				if (posix_spawn_file_actions_init(&actions) == 0)
				{
					actions_init = true;
					posix_spawn_file_actions_addclose(&actions, pipe_fds[0]);
					posix_spawn_file_actions_adddup2(&actions, pipe_fds[1], STDOUT_FILENO);
					posix_spawn_file_actions_adddup2(&actions, pipe_fds[1], STDERR_FILENO);
					posix_spawn_file_actions_addclose(&actions, pipe_fds[1]);
				}
				else
				{
					::close(pipe_fds[0]);
					::close(pipe_fds[1]);
					has_pipe = false;
				}
			}

			pid_t     process = 0;
			const int spawn_status = posix_spawnp(
				&process,
				driver.c_str(),
				actions_init ? &actions : nullptr,
				nullptr,
				arguments.data(),
				environ
			);
			if (actions_init)
				posix_spawn_file_actions_destroy(&actions);
			if (spawn_status != 0)
			{
				if (has_pipe)
				{
					::close(pipe_fds[0]);
					::close(pipe_fds[1]);
				}
				DriverError(
					diagnostics,
					"failed to start native " + std::string(action) + " driver `" + driver + "`",
					std::strerror(spawn_status)
				);
				return false;
			}
			std::string child_output;
			if (has_pipe)
			{
				::close(pipe_fds[1]);
				char buf[1024];
				for (;;)
				{
					const ssize_t n = ::read(pipe_fds[0], buf, sizeof(buf));
					if (n > 0)
					{
						if (child_output.size() < 8192u)
							child_output.append(
								buf,
								std::min<std::size_t>(
									static_cast<std::size_t>(n), 8192u - child_output.size()
								)
							);
					}
					else if (n < 0 && errno == EINTR)
					{
						continue;
					}
					else
					{
						break;
					}
				}
				::close(pipe_fds[0]);
				while (!child_output.empty()
				       && (child_output.back() == '\n' || child_output.back() == '\r'
				           || child_output.back() == ' ' || child_output.back() == '\t'))
					child_output.pop_back();
			}
			int status = 0;
			while (waitpid(process, &status, 0) < 0)
			{
				if (errno == EINTR)
					continue;
				DriverError(
					diagnostics,
					"failed while waiting for native " + std::string(action),
					std::strerror(errno)
				);
				return false;
			}
			if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
			{
				std::string detail = WIFEXITED(status)
				                       ? ("exit status " + std::to_string(WEXITSTATUS(status)))
				                       : "terminated by a signal";
				if (!child_output.empty())
					detail += ": " + child_output;
				DriverError(
					diagnostics,
					"native " + std::string(action) + " failed",
					std::move(detail)
				);
				return false;
			}
			if (!child_output.empty())
			{
				diagnostics.push_back(Diagnostic{
					DiagnosticSeverity::Warning,
					DiagnosticPhase::Driver,
					SourceSpan{},
					"native " + std::string(action) + " driver output",
					std::move(child_output),
				});
			}
			return true;
#endif
		}

		struct TemporaryArchiveLocation
		{
			std::string directory;
			std::string archive;
		};

		TemporaryArchiveLocation TemporaryArchive(
			const std::string&       output_path,
			std::vector<Diagnostic>& diagnostics
		)
		{
#if defined(_WIN32)
			DWORD             err       = 0;
			const std::string directory = CreateUniqueTempDirWin32(output_path + ".dir-", err);
			if (directory.empty())
			{
				DriverError(
					diagnostics,
					"cannot create a temporary directory beside `" + output_path + "`",
					"Win32 error " + std::to_string(err)
				);
				return {};
			}
			return TemporaryArchiveLocation{directory, directory + "\\archive.a"};
#else
			const std::string template_path = output_path + ".dir-XXXXXX";
			std::vector<char> pattern(template_path.begin(), template_path.end());
			pattern.push_back('\0');
			char* created = mkdtemp(pattern.data());
			if (created == nullptr)
			{
				DriverError(
					diagnostics,
					"cannot create a temporary directory beside `" + output_path + "`",
					std::strerror(errno)
				);
				return {};
			}
			std::string directory(created);
			return TemporaryArchiveLocation{directory, directory + "/archive.a"};
#endif
		}

		std::string DirectoryOf(const std::string& path)
		{
			if (path.empty() || path.front() == '<')
				return {};
			const std::size_t slash = path.find_last_of("/\\");
			if (slash == std::string::npos)
				return ".";
			return slash == 0 ? "/" : path.substr(0, slash);
		}

		std::string HostDefaultTriple()
		{
#if defined(__APPLE__)
#if defined(__aarch64__) || defined(__arm64__)
			return "arm64-apple-darwin";
#elif defined(__x86_64__)
			return "x86_64-apple-darwin";
#else
			return "unknown-apple-darwin";
#endif
#elif defined(_WIN32)
#if defined(__aarch64__) || defined(_M_ARM64)
#if defined(_MSC_VER)
			return "aarch64-pc-windows-msvc";
#else
			return "aarch64-w64-windows-gnu";
#endif
#elif defined(__x86_64__) || defined(_M_X64)
#if defined(_MSC_VER)
			return "x86_64-pc-windows-msvc";
#else
			return "x86_64-w64-windows-gnu";
#endif
#else
			return "unknown-w64-windows-gnu";
#endif
#elif defined(__aarch64__)
			return "aarch64-unknown-linux-gnu";
#elif defined(__x86_64__)
			return "x86_64-unknown-linux-gnu";
#else
			return "unknown-unknown-linux-gnu";
#endif
		}

		bool ValidateTargetPointerWidthEarly(
			const CompileOptions&    options,
			std::vector<Diagnostic>& diagnostics,
			bool                     emit_feature_warnings = true
		)
		{
			if (!options.target_triple.empty())
			{
				const CanonicalTargetTriple parsed =
					ParseCanonicalTargetTriple(options.target_triple, false);
				if (parsed.has_delimiter)
				{
					DriverError(
						diagnostics,
						"target triple `" + options.target_triple
							+ "` contains invalid metadata delimiter `;`",
						"ABI metadata tags are reserved for `.rhi` interface records"
					);
					return false;
				}
				if (parsed.unsupported_format)
				{
					DriverError(
						diagnostics,
						"target `" + options.target_triple
							+ "` uses an unsupported object format `" + parsed.format + "`",
						"supported object formats are ELF, COFF, Mach-O, and Wasm (wasm64)"
					);
					return false;
				}
				if (!parsed.valid)
				{
					DriverError(
						diagnostics,
						"target `" + options.target_triple
							+ "` does not use 64-bit pointers or is not a supported 64-bit target",
						"the current usize/isize model supports only lowercase 64-bit x86_64, "
						"AArch64, RISC-V 64, and wasm64 targets"
					);
					return false;
				}
			}
			const std::string effective_triple =
				options.target_triple.empty() ? HostDefaultTriple() : options.target_triple;
			return ValidateTargetCpuAndFeaturesEarly(
				effective_triple,
				options.cpu,
				options.features,
				emit_feature_warnings && options.check_only,
				diagnostics
			);
		}

		bool TargetsCompatible(
			std::string_view iface_triple,
			std::string_view active_triple,
			std::string_view active_cpu      = {},
			std::string_view active_features = {},
			std::string*     abi_mismatch    = nullptr
		)
		{
			if (iface_triple.empty())
				return true;
			const CanonicalTargetTriple b = ParseCanonicalTargetTriple(active_triple, false);
			if (b.has_delimiter)
			{
				if (abi_mismatch)
					*abi_mismatch = "active target triple `" + std::string(active_triple)
					              + "` contains invalid metadata delimiter `;`";
				return false;
			}
			const CanonicalTargetTriple a = ParseCanonicalTargetTriple(iface_triple, true);
			if (!a.valid || !b.valid || a.arch.empty() || a.arch != b.arch || a.os != b.os
			    || a.format != b.format)
				return false;
			if (!a.abi.empty() && !b.abi.empty() && a.abi != b.abi)
				return false;

			// Authoritative calling-convention and floating-point ABI compatibility check
			// backed directly by LLVM across x86-64, AArch64, and RISC-V 64 (catches
			// `+soft-float`, `-sse,-x87`, `-fp-armv8`, RV64 `lp64`/`lp64f`/`lp64d`/`lp64e`,
			// and SysV64 vs Win64 mismatches).
			std::string iface_abi = a.abi_tag;
			if (iface_abi.empty())
			{
				const std::size_t      semi      = iface_triple.find(';');
				const std::string_view base_view =
					semi == std::string_view::npos ? iface_triple : iface_triple.substr(0, semi);
				const TargetProbeResult iface_probe = ProbeTargetConfig(base_view, "generic", "");
				if (!iface_probe.error.empty())
				{
					if (abi_mismatch)
						*abi_mismatch = iface_probe.error;
					return false;
				}
				iface_abi = iface_probe.target_abi;
			}
			const TargetProbeResult active_probe =
				ProbeTargetConfig(active_triple, active_cpu, active_features);
			if (!active_probe.error.empty())
			{
				if (abi_mismatch)
					*abi_mismatch = active_probe.error;
				return false;
			}
			const std::string& active_abi = active_probe.target_abi;
			if (iface_abi.empty() || active_abi.empty())
			{
				if (abi_mismatch)
					*abi_mismatch = "cannot verify target ABI compatibility for `"
					              + std::string(iface_triple)
					              + "` (LLVM target ABI could not be resolved)";
				return false;
			}
			if (iface_abi != active_abi)
			{
				if (abi_mismatch)
					*abi_mismatch = "interface expects target ABI `" + iface_abi
					              + "`, but current target/cpu/features select `" + active_abi
					              + "`";
				return false;
			}
			return true;
		}

		std::string NormalizeLinkObjectPath(const std::string& raw_path)
		{
			namespace fs = std::filesystem;
			std::error_code ec;
			const fs::path  p(raw_path);
			if (fs::exists(p, ec))
			{
				const fs::path canon = fs::weakly_canonical(p, ec);
				if (!ec)
					return canon.string();
			}
			return p.lexically_normal().string();
		}

		void AppendUniqueLinkInputs(
			const std::vector<std::shared_ptr<LoadedModuleInterface>>& interfaces,
			std::vector<std::string>&                                  out_objects,
			std::unordered_set<std::string>&                           seen_objects,
			std::vector<std::string>&                                  out_libraries,
			std::unordered_set<std::string>&                           seen_libraries
		)
		{
			for (const auto& iface: interfaces)
			{
				if (!iface)
					continue;
				const std::string iface_dir = DirectoryOf(iface->source_path);
				for (const std::string& obj: iface->link_objects)
				{
					const std::string resolved =
						(!obj.empty() && obj.front() != '/' && !iface_dir.empty())
							? (iface_dir + "/" + obj)
							: obj;
					const std::string key = NormalizeLinkObjectPath(resolved);
					if (seen_objects.insert(key).second)
						out_objects.push_back(resolved);
				}
				for (const std::string& lib: iface->link_libraries)
					if (seen_libraries.insert(lib).second)
						out_libraries.push_back(lib);
			}
		}

		std::vector<std::shared_ptr<LoadedModuleInterface>> LoadImportedInterfaces(
			const Module&                   module,
			const std::vector<std::string>& search_paths,
			const std::string&              active_target_triple,
			const std::string&              active_cpu,
			const std::string&              active_features,
			std::vector<Diagnostic>&        diagnostics
		)
		{
			std::vector<std::shared_ptr<LoadedModuleInterface>> ordered_list;
			if (module.imports.empty())
				return ordered_list;
			const std::string effective_target =
				active_target_triple.empty() ? HostDefaultTriple() : active_target_triple;

			std::unordered_map<std::string, std::shared_ptr<LoadedModuleInterface>> loaded_by_name;
			std::unordered_map<std::string, int>                                    visit_state;
			std::unordered_set<std::string>                                         failed_modules;
			std::unordered_set<std::string>                                         reported_stale;

			auto load_one = [&](const std::string&              mod_name,
			                    const std::vector<std::string>& local_paths,
			                    SourceSpan                      span,
			                    bool                            is_direct)
				-> std::shared_ptr<LoadedModuleInterface>
			{
				if (const auto it = loaded_by_name.find(mod_name); it != loaded_by_name.end())
					return it->second;
				if (failed_modules.count(mod_name) != 0)
					return nullptr;
				const auto path = ResolveModuleInterfacePath(mod_name, local_paths);
				if (!path)
					return nullptr;
				std::string err;
				auto        iface = ReadModuleInterfaceFile(*path, err);
				if (!iface)
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"failed to load " + std::string(is_direct ? "" : "transitive ")
							+ "module interface `" + *path + "`",
						err,
					});
					return nullptr;
				}
				if (iface->module_name != mod_name)
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"module interface `" + *path + "` declares module `" + iface->module_name
							+ "`, expected `" + mod_name + "`",
						{},
					});
					return nullptr;
				}
				std::string abi_mismatch;
				if (!TargetsCompatible(
						iface->target_triple,
						effective_target,
						active_cpu,
						active_features,
						&abi_mismatch
					))
				{
					failed_modules.insert(mod_name);
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						span,
						"target mismatch for imported module interface `" + *path + "`",
						abi_mismatch.empty()
							? ("interface was generated for `" + iface->target_triple
							   + "`, but current compilation target is `" + effective_target + "`")
							: abi_mismatch,
					});
					return nullptr;
				}
				auto shared = std::make_shared<LoadedModuleInterface>(std::move(*iface));
				loaded_by_name.emplace(mod_name, shared);
				return shared;
			};

			std::vector<std::string> chain;
			auto visit = [&](auto&&                                         self,
			                 const std::shared_ptr<LoadedModuleInterface>&  iface,
			                 SourceSpan                                     root_span) -> void
			{
				if (!iface)
					return;
				int& st = visit_state[iface->module_name];
				if (st == 2)
					return;
				if (st == 1)
				{
					diagnostics.push_back(Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Driver,
						root_span,
						"circular module interface dependency involving `" + iface->module_name
							+ "`",
						{},
					});
					return;
				}
				st = 1;
				chain.push_back(iface->module_name);

				std::vector<std::string> dep_paths = search_paths;
				if (const std::string iface_dir = DirectoryOf(iface->source_path);
				    !iface_dir.empty())
					dep_paths.push_back(iface_dir);

				for (const InterfaceDependency& dep: iface->dependencies)
				{
					auto dep_iface = load_one(dep.module_name, dep_paths, root_span, false);
					if (!dep_iface)
					{
						const std::string edge_key =
							"missing:" + iface->module_name + "->" + dep.module_name;
						if (reported_stale.insert(edge_key).second)
						{
							std::string chain_str;
							for (const std::string& m: chain)
							{
								if (!chain_str.empty())
									chain_str += " -> ";
								chain_str += m;
							}
							chain_str += " -> " + dep.module_name;
							diagnostics.push_back(Diagnostic{
								DiagnosticSeverity::Error,
								DiagnosticPhase::Driver,
								root_span,
								"cannot find transitive module interface `" + dep.module_name
									+ "` required by `" + iface->module_name + "`",
								"dependency chain: " + chain_str
									+ "; pass `-I <dir>` containing `" + dep.module_name + ".rhi`",
							});
						}
						continue;
					}
					if (dep_iface->interface_hash != dep.interface_hash)
					{
						const std::string edge_key =
							iface->module_name + "->" + dep.module_name;
						if (reported_stale.insert(edge_key).second)
						{
							std::string chain_str;
							for (const std::string& m: chain)
							{
								if (!chain_str.empty())
									chain_str += " -> ";
								chain_str += m;
							}
							chain_str += " -> " + dep.module_name;
							diagnostics.push_back(Diagnostic{
								DiagnosticSeverity::Error,
								DiagnosticPhase::Driver,
								root_span,
								"stale module interface: `" + iface->module_name
									+ "` was built against a different interface of `"
									+ dep.module_name + "`",
								"dependency chain: " + chain_str + "; rebuild `"
									+ iface->module_name + "` against `" + dep_iface->source_path
									+ "`",
							});
						}
					}
					self(self, dep_iface, root_span);
				}

				chain.pop_back();
				st = 2;
				ordered_list.push_back(iface);
			};

			for (const ImportDecl& imp: module.imports)
			{
				auto iface = load_one(imp.module_name, search_paths, imp.module_span, true);
				if (iface)
					visit(visit, iface, imp.module_span);
			}
			return ordered_list;
		}
	}  // namespace

	CompileResult Compiler::Compile(const std::string& source, const CompileOptions& options) const
	{
		CompileResult result;
		if (!ValidateTargetPointerWidthEarly(options, result.diagnostics))
			return result;
		ParseResult   parsed = Parser(source).ParseModule();
		Append(result.diagnostics, parsed.diagnostics);
		if (HasErrors(result.diagnostics) || !parsed.module)
			return result;

		std::vector<std::string> search_paths = options.module_paths;
		if (const std::string input_dir = DirectoryOf(options.input_name); !input_dir.empty())
			search_paths.push_back(input_dir);
		auto loaded_interfaces = LoadImportedInterfaces(
			*parsed.module,
			search_paths,
			options.target_triple,
			options.cpu,
			options.features,
			result.diagnostics
		);
		if (HasErrors(result.diagnostics))
			return result;

		CheckOptions check_options;
		check_options.forbid_abort_alloc = options.forbid_abort_alloc;
		check_options.max_stack_bytes    = options.max_stack_bytes;
		check_options.cfg_flags          = options.cfg_flags;
		SemanticModel semantics =
			TypeChecker().Check(*parsed.module, loaded_interfaces, check_options);
		if (!HasErrors(semantics.diagnostics))
		{
			if (!options.target_triple.empty())
				(void)ValidateSemanticModelForTarget(
					semantics, options.target_triple, semantics.diagnostics
				);
		}
		if (!HasErrors(semantics.diagnostics))
		{
			ProofOptions proof_options = options.proof_options;
			if (proof_options.target_triple.empty())
				proof_options.target_triple =
					options.target_triple.empty() ? HostDefaultTriple() : options.target_triple;
			proof_options.collect_explain = options.explain_proof;
			Prover().Prove(*parsed.module, semantics, proof_options);
			if (options.explain_proof && semantics.proof_checked)
			{
				ProofExplainReport rep;
				rep.module_name =
					parsed.module->name.empty() ? options.input_name : parsed.module->name;
				rep.proved                      = semantics.proof_complete;
				rep.codegen_eligible            = semantics.proof_complete;
				rep.codegen_attempted           = false;
				rep.codegen_succeeded           = false;
				rep.checked_exports             = options.checked_exports;
				rep.minimal_tcb_requested       = proof_options.strict_kernel;
				rep.kernel_verified             = semantics.proof_complete && semantics.kernel_result.ok;
				rep.kernel_total_obligations    = semantics.kernel_result.total_obligations;
				rep.kernel_elementary_verified  = semantics.kernel_result.elementary_verified;
				rep.kernel_domain_step_accepted = semantics.kernel_result.domain_step_accepted;
				rep.prover_trusted_steps        = semantics.kernel_result.domain_step_present;
				if (rep.prover_trusted_steps == 0)
				{
					for (const FunctionProofExplain& fn_rep: semantics.proof_function_reports)
						rep.prover_trusted_steps += fn_rep.witness_domain_step;
				}
				rep.rejected_obligations = semantics.kernel_result.rejected_obligations;
				rep.minimal_tcb_passed   = proof_options.strict_kernel && rep.kernel_verified
				                        && rep.prover_trusted_steps == 0;
				rep.functions            = std::move(semantics.proof_function_reports);
				result.proof_report      = std::move(rep);
			}
		}
		Append(result.diagnostics, semantics.diagnostics);
		if (HasErrors(result.diagnostics))
			return result;

		{
			std::unordered_set<std::string> seen_objs;
			std::unordered_set<std::string> seen_libs;
			AppendUniqueLinkInputs(
				loaded_interfaces,
				result.resolved_link_objects,
				seen_objs,
				result.resolved_link_libraries,
				seen_libs
			);
		}

		if (options.certificate_path && options.proof_options.strict_kernel
		    && semantics.proof_certificate.obligations.empty())
		{
			result.diagnostics.push_back(
				Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Prover,
					SourceSpan{},
					"cannot emit standalone strict proof certificate for a module with zero proof obligations",
					"standalone strict verification rejects empty certificates without a VerificationModule; pass `--allow-prover-steps` to emit a zero-obligation certificate",
				}
			);
			return result;
		}

		if (options.interface_path)
		{
			std::unordered_set<std::string> direct_names;
			for (const ImportDecl& imp: parsed.module->imports)
				direct_names.insert(imp.module_name);
			std::vector<InterfaceDependency> deps;
			for (const auto& iface: loaded_interfaces)
				if (direct_names.count(iface->module_name) != 0)
					deps.push_back(InterfaceDependency{iface->module_name, iface->interface_hash});
			FunctionOutFieldMaskMap out_field_masks;
			for (const auto& [fn_name, fn_sym]: semantics.functions)
			{
				if (fn_sym.is_imported)
					continue;
				std::vector<std::pair<bool, std::uint64_t>> masks;
				masks.reserve(fn_sym.parameters.size());
				for (const ParameterSymbol& ps: fn_sym.parameters)
					masks.emplace_back(ps.out_fields_known, ps.out_written_field_mask);
				out_field_masks.emplace(fn_name, std::move(masks));
			}
			InterfaceMetadata iface_meta;
			const std::string effective_iface_triple =
				options.target_triple.empty() ? HostDefaultTriple() : options.target_triple;
			bool iface_meta_ok = true;
			{
				const TargetProbeResult probe =
					ProbeTargetConfig(effective_iface_triple, options.cpu, options.features);
				if (!probe.error.empty() || probe.target_abi.empty())
				{
					DriverError(
						result.diagnostics,
						"cannot emit module interface `" + *options.interface_path
							+ "` without authoritative LLVM target ABI metadata",
						probe.error.empty()
							? "an LLVM target backend is required to stamp authoritative ABI "
							  "metadata onto `.rhi` interfaces"
							: probe.error
					);
					iface_meta_ok = false;
				}
				else
				{
					const std::string base = probe.normalized_triple.empty()
					                           ? effective_iface_triple
					                           : probe.normalized_triple;
					iface_meta.target_triple = base + ";abi=" + probe.target_abi;
				}
			}
			if (iface_meta_ok)
			{
			InterfaceEmitResult emitted = SerializeModuleInterface(
				*parsed.module,
				deps,
				iface_meta,
				semantics.function_stack_bytes,
				out_field_masks,
				options.cfg_flags
			);
			if (!emitted.error.empty())
			{
				DriverError(
					result.diagnostics,
					"cannot emit module interface `" + *options.interface_path + "`",
					emitted.error
				);
			}
			else
			{
				result.interface_hash = emitted.interface_hash;
				std::string write_err;
				if (!WriteModuleInterfaceFile(*options.interface_path, emitted.bytes, write_err))
					DriverError(result.diagnostics, write_err);
				else
				{
					result.interface_emitted = true;
					// Emit `.rhidoc` companion without perturbing `.rhi` bytes. Validate size
					// limits, surface write errors, and remove any stale companion on failure.
					const std::vector<std::uint8_t> doc_bytes =
						SerializeModuleDocCompanion(*parsed.module, source, emitted.interface_hash);
					std::string doc_err;
					const std::string doc_path =
						CompanionDocPathForInterface(*options.interface_path);
					if (doc_bytes.size() > 32u * 1024u * 1024u)
					{
						std::remove(doc_path.c_str());
						DriverError(
							result.diagnostics,
							"documentation companion `" + doc_path
								+ "` exceeds the 32 MiB reader limit"
						);
					}
					else if (!DeserializeModuleDocCompanion(
								 doc_bytes.data(), doc_bytes.size(), doc_err
							 ))
					{
						std::remove(doc_path.c_str());
						DriverError(
							result.diagnostics,
							"cannot validate documentation companion `" + doc_path + "`",
							doc_err
						);
					}
					else if (!WriteModuleInterfaceFile(doc_path, doc_bytes, doc_err))
					{
						std::remove(doc_path.c_str());
						DriverError(result.diagnostics, doc_err);
					}
				}
			}
			}
		}
		if (!HasErrors(result.diagnostics) && options.doc_ir_path)
		{
			const std::string ir = EmitModuleDocIR(*parsed.module, source);
			if (WriteText(*options.doc_ir_path, ir, result.diagnostics))
				result.doc_ir_emitted = true;
		}
		if (!HasErrors(result.diagnostics) && options.certificate_path)
		{
			std::string write_err;
			if (!WriteProofCertificateFile(
					*options.certificate_path,
					semantics.proof_certificate,
					write_err
				))
				DriverError(result.diagnostics, write_err);
			else
				result.certificate_emitted = true;
		}
		if (HasErrors(result.diagnostics) || options.check_only)
			return result;

		bool                       temporary_object = false;
		std::optional<std::string> object_path      = options.object_path;
		if (options.link && !object_path)
		{
			object_path      = TemporaryObject(result.diagnostics);
			temporary_object = true;
		}
		if (HasErrors(result.diagnostics))
			return result;

		LLVMCodegenOptions codegen_options;
		codegen_options.module_name =
			parsed.module->name.empty() ? options.input_name : parsed.module->name;
		codegen_options.source_path   = options.input_name;
		codegen_options.target_triple = options.target_triple;
		codegen_options.cpu           = options.cpu;
		codegen_options.features      = options.features;
		codegen_options.optimize      = options.optimize;
		codegen_options.opt_level     = options.opt_level;
		codegen_options.debug_info             = options.debug_info;
		codegen_options.checked_exports        = options.checked_exports;
		codegen_options.has_max_stack_budget   = options.max_stack_bytes.has_value();
		codegen_options.verify_translation     = options.verify_translation;
		codegen_options.translation_validation = options.translation_validation;
		codegen_options.explain_codegen        = options.explain_codegen;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, codegen_options, object_path);
		result.llvm_ir                = std::move(generated.llvm_ir);
		result.object_emitted         = generated.object_emitted;
		result.translation_validation = std::move(generated.translation_validation);
		const bool codegen_ok         = !HasErrors(generated.diagnostics);
		if (result.proof_report)
		{
			result.proof_report->codegen_attempted = true;
			result.proof_report->codegen_succeeded = codegen_ok;
		}
		Append(result.diagnostics, std::move(generated.diagnostics));
		if (!HasErrors(result.diagnostics) && options.explain_codegen)
		{
			CodegenExplainReport report = AnalyzeLLVMIRForExplain(
				result.llvm_ir,
				codegen_options.module_name,
				options.EffectiveOptLevel(),
				generated.target_triple,
				generated.resolved_cpu,
				generated.resolved_features,
				generated.target_abi
			);
			if (result.object_emitted)
				report.object_undefined_symbols = std::move(generated.object_undefined_symbols);
			result.codegen_report = std::move(report);
		}
		if (!HasErrors(result.diagnostics) && options.header_path)
		{
			result.foreign_header =
				GenerateForeignHeader(*parsed.module, semantics, options.checked_exports);
			result.header_emitted =
				WriteText(*options.header_path, result.foreign_header, result.diagnostics);
		}
		if (!HasErrors(result.diagnostics) && options.ir_path)
			WriteText(*options.ir_path, result.llvm_ir, result.diagnostics);

		if (!HasErrors(result.diagnostics) && options.link && object_path && result.object_emitted)
		{
			std::vector<std::string>        link_objects;
			std::unordered_set<std::string> seen_objs;
			auto add_obj = [&](const std::string& p)
			{
				if (seen_objs.insert(NormalizeLinkObjectPath(p)).second)
					link_objects.push_back(p);
			};
			add_obj(*object_path);
			for (const std::string& extra: options.extra_link_inputs)
				add_obj(extra);
			for (const std::string& dep_obj: result.resolved_link_objects)
				add_obj(dep_obj);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(link_objects, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					link_objects,
					result.resolved_link_libraries,
					options.output_path,
					generated.target_triple,
					options.output_kind == LinkedOutputKind::SharedLibrary,
					result.diagnostics
				);
			result.executable_linked =
				options.output_kind == LinkedOutputKind::Executable && result.linked_output_emitted;
		}

		if (temporary_object && object_path)
			std::remove(object_path->c_str());
		return result;
	}

	CompileResult Compiler::CompileFiles(
		const std::vector<std::string>& input_paths,
		const CompileOptions&           options
	) const
	{
		CompileResult result;
		if (!ValidateTargetPointerWidthEarly(options, result.diagnostics, false))
			return result;
		if (input_paths.empty())
		{
			DriverError(result.diagnostics, "no input files specified");
			return result;
		}
		struct Unit
		{
			std::string             path;
			std::string             source;
			std::string             module_name;
			std::vector<std::string> imports;
		};
		std::vector<Unit> units;
		units.reserve(input_paths.size());
		std::unordered_map<std::string, std::size_t> module_to_unit;
		for (const std::string& path: input_paths)
		{
			auto source = ReadSourceFile(path);
			if (!source)
			{
				DriverError(
					result.diagnostics,
					"cannot read `" + path + "`",
					std::strerror(errno)
				);
				return result;
			}
			ParseResult parsed = Parser(*source).ParseModule();
			if (HasErrors(parsed.diagnostics) || !parsed.module)
			{
				result.diagnostic_file   = path;
				result.diagnostic_source = std::move(*source);
				for (Diagnostic& d: parsed.diagnostics)
					if (d.file.empty())
						d.file = path;
				Append(result.diagnostics, std::move(parsed.diagnostics));
				return result;
			}
			Unit unit;
			unit.path        = path;
			unit.source      = std::move(*source);
			unit.module_name = parsed.module->name;
			for (const ImportDecl& imp: parsed.module->imports)
				unit.imports.push_back(imp.module_name);
			if (!unit.module_name.empty())
			{
				if (!module_to_unit.emplace(unit.module_name, units.size()).second)
				{
					DriverError(
						result.diagnostics,
						"duplicate module `" + unit.module_name + "` across input files"
					);
					return result;
				}
			}
			units.push_back(std::move(unit));
		}

		// Topological sort by intra-build module imports (Kahn's algorithm), including
		// transitive dependencies through prebuilt `.rhi` interfaces so a source unit
		// providing an updated module `a` always builds before any unit importing a
		// prebuilt `b.rhi` that depends on `a` regardless of CLI file order.
		const std::size_t                     n = units.size();
		std::vector<std::vector<std::size_t>> dependents(n);
		std::vector<std::size_t>              in_degree(n, 0);
		for (std::size_t idx = 0; idx < n; ++idx)
		{
			std::unordered_set<std::size_t> seen_deps;
			std::vector<std::string>        search_paths = options.module_paths;
			if (const std::string input_dir = DirectoryOf(units[idx].path); !input_dir.empty())
				search_paths.push_back(input_dir);
			std::vector<std::string>        dep_queue = units[idx].imports;
			std::unordered_set<std::string> visited_mods(dep_queue.begin(), dep_queue.end());
			for (std::size_t qi = 0; qi < dep_queue.size(); ++qi)
			{
				const std::string dep_name = dep_queue[qi];
				const auto        found    = module_to_unit.find(dep_name);
				if (found != module_to_unit.end())
				{
					if (found->second == idx)
					{
						DriverError(
							result.diagnostics,
							"module `" + dep_name + "` cannot import itself"
						);
						return result;
					}
					if (seen_deps.insert(found->second).second)
					{
						dependents[found->second].push_back(idx);
						++in_degree[idx];
					}
					continue;
				}
				if (const auto rhi_path = ResolveModuleInterfacePath(dep_name, search_paths))
				{
					std::string err;
					if (auto loaded = ReadModuleInterfaceFile(*rhi_path, err))
					{
						for (const InterfaceDependency& tdep: loaded->dependencies)
							if (visited_mods.insert(tdep.module_name).second)
								dep_queue.push_back(tdep.module_name);
					}
				}
			}
		}
		std::vector<std::size_t> order;
		order.reserve(n);
		std::vector<std::size_t> ready;
		for (std::size_t idx = 0; idx < n; ++idx)
			if (in_degree[idx] == 0)
				ready.push_back(idx);
		while (!ready.empty())
		{
			const std::size_t cur = ready.back();
			ready.pop_back();
			order.push_back(cur);
			for (std::size_t dep_idx: dependents[cur])
				if (--in_degree[dep_idx] == 0)
					ready.push_back(dep_idx);
		}
		if (order.size() != n)
		{
			DriverError(result.diagnostics, "circular module import dependency among input files");
			return result;
		}

#if defined(_WIN32)
		DWORD             staging_err = 0;
		const std::string staging_dir =
			CreateUniqueTempDirWin32(TempDirectory() + "\\rhenium-mods-", staging_err);
		if (staging_dir.empty())
		{
			DriverError(
				result.diagnostics,
				"cannot create temporary module staging directory",
				"Win32 error " + std::to_string(staging_err)
			);
			return result;
		}
#else
		const std::string dir_tmpl = TempDirectory() + "/rhenium-mods-XXXXXX";
		std::vector<char> dir_pattern(dir_tmpl.begin(), dir_tmpl.end());
		dir_pattern.push_back('\0');
		char*             created_dir = mkdtemp(dir_pattern.data());
		if (!created_dir)
		{
			DriverError(
				result.diagnostics,
				"cannot create temporary module staging directory",
				std::strerror(errno)
			);
			return result;
		}
		const std::string        staging_dir(created_dir);
#endif
		std::vector<std::string> temp_files;
		std::vector<std::string> object_paths;
		auto cleanup = [&]()
		{
			for (const std::string& f: temp_files)
				std::remove(f.c_str());
#if defined(_WIN32)
			RemoveDirectoryA(staging_dir.c_str());
#else
			rmdir(staging_dir.c_str());
#endif
		};

		std::vector<std::string>        collected_link_objects;
		std::unordered_set<std::string> seen_link_objects;
		std::vector<std::string>        collected_link_libraries;
		std::unordered_set<std::string> seen_link_libraries;
		std::string                     target_triple = options.target_triple;
		for (std::size_t step = 0; step < order.size(); ++step)
		{
			const Unit&    unit = units[order[step]];
			CompileOptions unit_opts;
			unit_opts.input_name             = unit.path;
			unit_opts.target_triple          = options.target_triple;
			unit_opts.cpu                    = options.cpu;
			unit_opts.features               = options.features;
			unit_opts.cfg_flags              = options.cfg_flags;
			unit_opts.proof_options          = options.proof_options;
			unit_opts.max_stack_bytes        = options.max_stack_bytes;
			unit_opts.forbid_abort_alloc     = options.forbid_abort_alloc;
			unit_opts.optimize               = options.optimize;
			unit_opts.opt_level              = options.opt_level;
			unit_opts.debug_info             = options.debug_info;
			unit_opts.checked_exports        = options.checked_exports;
			unit_opts.explain_proof          = options.explain_proof;
			unit_opts.explain_codegen        = options.explain_codegen;
			unit_opts.verify_translation     = options.verify_translation;
			unit_opts.translation_validation = options.translation_validation;
			unit_opts.check_only             = options.check_only;
			unit_opts.link                   = false;
			unit_opts.module_paths.push_back(staging_dir);
			unit_opts.module_paths.insert(
				unit_opts.module_paths.end(),
				options.module_paths.begin(),
				options.module_paths.end()
			);
			if (!unit.module_name.empty())
			{
				const std::string rhi_path = staging_dir + "/" + unit.module_name + ".rhi";
				unit_opts.interface_path   = rhi_path;
				temp_files.push_back(rhi_path);
				temp_files.push_back(CompanionDocPathForInterface(rhi_path));
			}
			if (!options.check_only)
			{
				const std::string obj_path =
					staging_dir + "/unit_" + std::to_string(step) + ".o";
				unit_opts.object_path = obj_path;
				temp_files.push_back(obj_path);
				object_paths.push_back(obj_path);
			}
			CompileResult unit_res = Compile(unit.source, unit_opts);
			if (unit_res.proof_report)
				result.unit_proof_reports.push_back(std::move(*unit_res.proof_report));
			if (unit_res.codegen_report)
				result.unit_codegen_reports.push_back(std::move(*unit_res.codegen_report));
			const bool unit_has_errors = HasErrors(unit_res.diagnostics);
			if (!unit_res.diagnostics.empty())
			{
				for (Diagnostic& d: unit_res.diagnostics)
					if (d.file.empty())
						d.file = unit.path;
				if (unit_has_errors || result.diagnostic_file.empty())
				{
					result.diagnostic_file   = unit.path;
					result.diagnostic_source = unit.source;
				}
				Append(result.diagnostics, std::move(unit_res.diagnostics));
			}
			if (unit_has_errors)
			{
				cleanup();
				return result;
			}
			for (const std::string& obj: unit_res.resolved_link_objects)
				if (seen_link_objects.insert(NormalizeLinkObjectPath(obj)).second)
					collected_link_objects.push_back(obj);
			for (const std::string& lib: unit_res.resolved_link_libraries)
				if (seen_link_libraries.insert(lib).second)
					collected_link_libraries.push_back(lib);
		}

		if (!options.check_only && options.link && !object_paths.empty())
		{
			std::vector<std::string>        all_inputs;
			std::unordered_set<std::string> seen_all;
			auto add_input = [&](const std::string& p)
			{
				if (seen_all.insert(NormalizeLinkObjectPath(p)).second)
					all_inputs.push_back(p);
			};
			for (const std::string& p: object_paths)
				add_input(p);
			for (const std::string& p: options.extra_link_inputs)
				add_input(p);
			for (const std::string& p: collected_link_objects)
				add_input(p);
			if (options.output_kind == LinkedOutputKind::StaticLibrary)
				result.linked_output_emitted =
					Archive(all_inputs, options.output_path, result.diagnostics);
			else
				result.linked_output_emitted = Link(
					all_inputs,
					collected_link_libraries,
					options.output_path,
					target_triple,
					options.output_kind == LinkedOutputKind::SharedLibrary,
					result.diagnostics
				);
			result.executable_linked =
				options.output_kind == LinkedOutputKind::Executable && result.linked_output_emitted;
		}
		cleanup();
		return result;
	}

	bool Compiler::Link(
		const std::vector<std::string>& object_paths,
		const std::vector<std::string>& link_libraries,
		const std::string&              output_path,
		const std::string&              target_triple,
		bool                            shared,
		std::vector<Diagnostic>&        diagnostics
	) const
	{
		const char*              explicit_cc = std::getenv("RHENIUM_CC");
		const bool               has_explicit_cc = explicit_cc != nullptr && explicit_cc[0] != '\0';
		const std::string        driver = LinkerDriver();
		std::vector<std::string> arguments_storage;
		if (!target_triple.empty())
		{
			if (DriverAcceptsClangTargetFlag(driver))
			{
				arguments_storage.push_back("--target=" + target_triple);
			}
			else if (!has_explicit_cc && !TargetsCompatible(target_triple, HostDefaultTriple()))
			{
				DriverError(
					diagnostics,
					"linker driver `" + driver + "` does not support cross-target `--target="
						+ target_triple + "`",
					"install `clang` or set `RHENIUM_CC` to a target-specific cross-compiler"
				);
				return false;
			}
		}
		if (shared)
			arguments_storage.push_back("-shared");
		for (const std::string& obj: object_paths)
			arguments_storage.push_back(obj);
		bool has_libm = false;
		for (const std::string& lib: link_libraries)
		{
			if (lib == "m")
				has_libm = true;
			arguments_storage.push_back("-l" + lib);
		}
		const std::string link_triple = target_triple.empty() ? HostDefaultTriple() : target_triple;
		if (!has_libm && link_triple.find("windows") == std::string::npos
		    && link_triple.find("msvc") == std::string::npos)
			arguments_storage.push_back("-lm");
		arguments_storage.push_back("-o");
		arguments_storage.push_back(output_path);
		return RunDriver(driver, std::move(arguments_storage), "linker", diagnostics);
	}

	bool Compiler::Archive(
		const std::vector<std::string>& object_paths,
		const std::string&              output_path,
		std::vector<Diagnostic>&        diagnostics
	) const
	{
		const TemporaryArchiveLocation temporary = TemporaryArchive(output_path, diagnostics);
		if (temporary.archive.empty())
			return false;
		const std::string        driver = ArchiveDriver();
		std::vector<std::string> args{"rcs", temporary.archive};
		for (const std::string& obj: object_paths)
			args.push_back(obj);
		if (!RunDriver(driver, std::move(args), "archiver", diagnostics))
		{
			std::remove(temporary.archive.c_str());
#if defined(_WIN32)
			RemoveDirectoryA(temporary.directory.c_str());
#else
			rmdir(temporary.directory.c_str());
#endif
			return false;
		}
#if defined(_WIN32)
		bool  moved  = false;
		DWORD mv_err = 0;
		for (int retry = 0; retry < 20; ++retry)
		{
			if (MoveFileExA(
			        temporary.archive.c_str(), output_path.c_str(), MOVEFILE_REPLACE_EXISTING
			    ))
			{
				moved = true;
				break;
			}
			mv_err = GetLastError();
			if (mv_err != ERROR_SHARING_VIOLATION && mv_err != ERROR_ACCESS_DENIED)
				break;
			Sleep(50u);
		}
		if (!moved)
		{
			DriverError(
				diagnostics,
				"cannot replace static library `" + output_path + "`",
				"Win32 error " + std::to_string(mv_err)
			);
			DeleteFileA(temporary.archive.c_str());
			RemoveDirectoryA(temporary.directory.c_str());
			return false;
		}
		RemoveDirectoryA(temporary.directory.c_str());
#else
		if (std::rename(temporary.archive.c_str(), output_path.c_str()) != 0)
		{
			DriverError(
				diagnostics,
				"cannot replace static library `" + output_path + "`",
				std::strerror(errno)
			);
			std::remove(temporary.archive.c_str());
			rmdir(temporary.directory.c_str());
			return false;
		}
		rmdir(temporary.directory.c_str());
#endif
		return true;
	}
}  // namespace Rhenium
