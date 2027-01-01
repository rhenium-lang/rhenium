#include "CompilerCLI.h"

#include "LLVMCodeGenerator.h"
#include "PlatformThread.h"
#include "Source.h"

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <algorithm>
#include <fcntl.h>
#include <io.h>
#include <windows.h>
#else
#if defined(__linux__)
#include <sys/mman.h>
#endif
#include <unistd.h>
#endif

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <system_error>
#include <thread>
#include <unordered_set>
#include <vector>

namespace
{
	bool UseDiagnosticColor()
	{
		if (std::getenv("NO_COLOR") != nullptr)
			return false;
		const char* term = std::getenv("TERM");
#if defined(_WIN32)
		if (::_isatty(::_fileno(stderr)) == 0)
			return false;
		if (term != nullptr && std::string(term) == "dumb")
			return false;
		HANDLE h = GetStdHandle(STD_ERROR_HANDLE);
		DWORD  mode = 0;
		if (h == nullptr || h == INVALID_HANDLE_VALUE || !GetConsoleMode(h, &mode))
			return false;
		if ((mode & ENABLE_VIRTUAL_TERMINAL_PROCESSING) != 0)
			return true;
		return SetConsoleMode(h, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING) != 0;
#else
		return isatty(STDERR_FILENO) != 0 && (term == nullptr || std::string(term) != "dumb");
#endif
	}

	std::string SpliceBackendWarningsIntoJson(
		std::string              json_doc,
		const std::string&       captured_stderr
	)
	{
		if (captured_stderr.empty())
			return json_doc;
		std::vector<Rhenium::Diagnostic> extra;
		std::unordered_set<std::string>  seen;
		std::size_t                      pos = 0;
		while (pos < captured_stderr.size())
		{
			const std::size_t nl = captured_stderr.find('\n', pos);
			std::string       ln = nl == std::string::npos
			                         ? captured_stderr.substr(pos)
			                         : captured_stderr.substr(pos, nl - pos);
			if (!ln.empty() && ln.back() == '\r')
				ln.pop_back();
			if (!ln.empty() && seen.insert(ln).second)
			{
				extra.push_back(Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Warning,
					Rhenium::DiagnosticPhase::CodeGenerator,
					Rhenium::SourceSpan{},
					std::move(ln),
					{},
				});
			}
			if (nl == std::string::npos)
				break;
			pos = nl + 1;
		}
		if (extra.empty())
			return json_doc;

		std::ostringstream arr_stream;
		Rhenium::AppendDiagnosticsJsonArray(arr_stream, extra, "rheniumc");
		const std::string arr = arr_stream.str();
		if (arr.size() < 2u || arr.front() != '[' || arr.back() != ']')
			return json_doc;
		const std::string items = arr.substr(1, arr.size() - 2);

		constexpr std::string_view kKey = "\"diagnostics\":[";
		const std::size_t          idx  = json_doc.find(kKey);
		if (idx == std::string::npos)
			return json_doc;
		const std::size_t insert_at = idx + kKey.size();
		const bool        was_empty = insert_at < json_doc.size() && json_doc[insert_at] == ']';
		json_doc.insert(insert_at, was_empty ? items : (items + ","));
		return json_doc;
	}
}  // namespace

int main(int argc, char* argv[])
{
#if defined(_WIN32)
	(void)SetDllDirectoryA("");
#endif
	const std::string_view executable_path =
		(argc > 0 && argv[0] != nullptr) ? std::string_view(argv[0]) : std::string_view{};
	std::vector<std::string> arguments;
	arguments.reserve(argc > 1 ? static_cast<std::size_t>(argc - 1) : 0);
	for (int index = 1; index < argc; ++index)
		arguments.emplace_back(argv[index]);

	const Rhenium::CliOutputPolicy policy = Rhenium::ResolveCliOutputPolicy(arguments);
	if (!policy.json_mode)
	{
		return Rhenium::RunCompilerCLI(
			arguments,
			std::cin,
			std::cout,
			std::cerr,
			UseDiagnosticColor(),
			executable_path
		);
	}

	// Standalone CLI JSON mode ONLY: capture any stray raw stderr lines emitted directly
	// by LLVM in memory (zero temporary files) and install an LLVM fatal-error JSON handler
	// targeting the original stderr descriptor so fatal LLVM errors are never silently
	// dropped. On Linux, prefer anonymous `memfd_create` (1 fd, zero extra threads, zero
	// stack virtual-memory overhead, immune to pipe-full deadlocks); if `memfd_create` is
	// unavailable (e.g. restricted seccomp), fall back cleanly to the POSIX pipe + 128 KiB
	// `SizedThread` reader. Fail closed with a valid JSON error if capture cannot initialize.
	int orig_stderr = -1;
	int capture_err = 0;
#if defined(_WIN32)
	int pipe_fds[2] = {-1, -1};
	if (::_pipe(pipe_fds, 65536u, _O_BINARY | _O_NOINHERIT) == 0)
	{
		std::fflush(stderr);
		orig_stderr = ::_dup(2);
		if (orig_stderr >= 0 && ::_dup2(pipe_fds[1], 2) == 0)
		{
			::_close(pipe_fds[1]);
			pipe_fds[1] = -1;
			Rhenium::TryInstallLLVMFatalJsonErrorHandler(orig_stderr);

			std::string          captured;
			Rhenium::SizedThread reader;
			try
			{
				constexpr std::size_t kReaderStackBytes = 128u * 1024u;
				reader = Rhenium::SizedThread(
					[&captured, read_fd = pipe_fds[0]]()
					{
						char buf[1024];
						for (;;)
						{
							const int n = ::_read(read_fd, buf, static_cast<unsigned>(sizeof(buf)));
							if (n > 0)
								captured.append(buf, static_cast<std::size_t>(n));
							else
								break;
						}
						::_close(read_fd);
					},
					kReaderStackBytes
				);
			}
			catch (const std::exception& ex)
			{
				Rhenium::ResetLLVMFatalJsonErrorHandler();
				(void)::_dup2(orig_stderr, 2);
				::_close(orig_stderr);
				::_close(pipe_fds[0]);
				const std::vector<Rhenium::Diagnostic> thread_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"failed to initialize JSON stderr capture thread",
					ex.what(),
				}};
				std::cerr << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(std::cerr, thread_diags, "rheniumc");
				std::cerr << "}\n";
				return 1;
			}

			std::ostringstream cli_err;
			int                rc = 1;
			try
			{
				rc = Rhenium::RunCompilerCLI(
					arguments, std::cin, std::cout, cli_err, false, executable_path
				);
			}
			catch (const std::exception& ex)
			{
				cli_err.str("");
				cli_err.clear();
				const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"internal compiler error",
					ex.what(),
				}};
				cli_err << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
				cli_err << "}\n";
				rc = 1;
			}
			catch (...)
			{
				cli_err.str("");
				cli_err.clear();
				const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"internal compiler error",
					"unhandled non-standard exception",
				}};
				cli_err << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
				cli_err << "}\n";
				rc = 1;
			}

			std::fflush(stderr);
			Rhenium::ResetLLVMFatalJsonErrorHandler();
			const bool restored_stderr = (::_dup2(orig_stderr, 2) == 0);
			if (!restored_stderr)
				::_close(2);
			reader.join();

			const std::string final_json = SpliceBackendWarningsIntoJson(cli_err.str(), captured);
			if (restored_stderr)
			{
				::_close(orig_stderr);
				std::cerr << final_json;
				return rc;
			}
			std::size_t written = 0;
			while (written < final_json.size())
			{
				const unsigned chunk = static_cast<unsigned>(
					std::min<std::size_t>(final_json.size() - written, 0x7fffffffu)
				);
				const int n = ::_write(orig_stderr, final_json.data() + written, chunk);
				if (n > 0)
					written += static_cast<std::size_t>(n);
				else
					break;
			}
			::_close(orig_stderr);
			return rc;
		}
		capture_err = errno;
		if (orig_stderr >= 0)
			::_close(orig_stderr);
		::_close(pipe_fds[0]);
		::_close(pipe_fds[1]);
	}
	else if (capture_err == 0)
	{
		capture_err = errno;
	}
#else
#if defined(__linux__)
	{
		const int capture_fd = ::memfd_create("rhenium-stderr", MFD_CLOEXEC);
		if (capture_fd >= 0)
		{
			std::fflush(stderr);
			orig_stderr = ::dup(STDERR_FILENO);
			if (orig_stderr >= 0 && ::dup2(capture_fd, STDERR_FILENO) >= 0)
			{
				Rhenium::TryInstallLLVMFatalJsonErrorHandler(orig_stderr);

				std::ostringstream cli_err;
				int                rc = 1;
				try
				{
					rc = Rhenium::RunCompilerCLI(
					arguments, std::cin, std::cout, cli_err, false, executable_path
				);
				}
				catch (const std::exception& ex)
				{
					cli_err.str("");
					cli_err.clear();
					const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
						Rhenium::DiagnosticSeverity::Error,
						Rhenium::DiagnosticPhase::Driver,
						Rhenium::SourceSpan{},
						"internal compiler error",
						ex.what(),
					}};
					cli_err << "{\"ok\":false,\"diagnostics\":";
					Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
					cli_err << "}\n";
					rc = 1;
				}
				catch (...)
				{
					cli_err.str("");
					cli_err.clear();
					const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
						Rhenium::DiagnosticSeverity::Error,
						Rhenium::DiagnosticPhase::Driver,
						Rhenium::SourceSpan{},
						"internal compiler error",
						"unhandled non-standard exception",
					}};
					cli_err << "{\"ok\":false,\"diagnostics\":";
					Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
					cli_err << "}\n";
					rc = 1;
				}

				std::fflush(stderr);
				Rhenium::ResetLLVMFatalJsonErrorHandler();
				bool restored_stderr = false;
				for (;;)
				{
					if (::dup2(orig_stderr, STDERR_FILENO) >= 0)
					{
						restored_stderr = true;
						break;
					}
					if (errno != EINTR)
						break;
				}
				std::string captured;
				if (::lseek(capture_fd, 0, SEEK_SET) == 0)
				{
					char buf[1024];
					for (;;)
					{
						const ssize_t n = ::read(capture_fd, buf, sizeof(buf));
						if (n > 0)
							captured.append(buf, static_cast<std::size_t>(n));
						else if (n < 0 && errno == EINTR)
							continue;
						else
							break;
					}
				}
				::close(capture_fd);

				const std::string final_json =
					SpliceBackendWarningsIntoJson(cli_err.str(), captured);
				if (restored_stderr)
				{
					::close(orig_stderr);
					std::cerr << final_json;
					return rc;
				}
				std::size_t written = 0;
				while (written < final_json.size())
				{
					const ssize_t n = ::write(
						orig_stderr, final_json.data() + written, final_json.size() - written
					);
					if (n > 0)
						written += static_cast<std::size_t>(n);
					else if (n < 0 && errno == EINTR)
						continue;
					else
						break;
				}
				::close(orig_stderr);
				return rc;
			}
			capture_err = errno;
			if (orig_stderr >= 0)
			{
				::close(orig_stderr);
				orig_stderr = -1;
			}
			::close(capture_fd);
		}
		else
		{
			capture_err = errno;
		}
	}
#endif
	int pipe_fds[2] = {-1, -1};
	if (::pipe(pipe_fds) == 0)
	{
		std::fflush(stderr);
		orig_stderr = ::dup(STDERR_FILENO);
		if (orig_stderr >= 0 && ::dup2(pipe_fds[1], STDERR_FILENO) >= 0)
		{
			::close(pipe_fds[1]);
			pipe_fds[1] = -1;
			Rhenium::TryInstallLLVMFatalJsonErrorHandler(orig_stderr);

			std::string          captured;
			Rhenium::SizedThread reader;
			try
			{
				// Use a minimal 128 KiB stack for the pipe reader so `--diagnostics=json`
				// stays usable even under tight `RLIMIT_AS` / `RLIMIT_STACK` sandboxes.
				constexpr std::size_t kReaderStackBytes = 128u * 1024u;
				reader = Rhenium::SizedThread(
					[&captured, read_fd = pipe_fds[0]]()
					{
						char buf[1024];
						for (;;)
						{
							const ssize_t n = ::read(read_fd, buf, sizeof(buf));
							if (n > 0)
								captured.append(buf, static_cast<std::size_t>(n));
							else if (n < 0 && errno == EINTR)
								continue;
							else
								break;
						}
						::close(read_fd);
					},
					kReaderStackBytes
				);
			}
			catch (const std::exception& ex)
			{
				Rhenium::ResetLLVMFatalJsonErrorHandler();
				while (::dup2(orig_stderr, STDERR_FILENO) < 0 && errno == EINTR)
				{}
				::close(orig_stderr);
				::close(pipe_fds[0]);
				const std::vector<Rhenium::Diagnostic> thread_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"failed to initialize JSON stderr capture thread",
					ex.what(),
				}};
				std::cerr << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(std::cerr, thread_diags, "rheniumc");
				std::cerr << "}\n";
				return 1;
			}

			std::ostringstream cli_err;
			int                rc = 1;
			try
			{
				rc = Rhenium::RunCompilerCLI(
					arguments,
					std::cin,
					std::cout,
					cli_err,
					false,
					executable_path
				);
			}
			catch (const std::exception& ex)
			{
				cli_err.str("");
				cli_err.clear();
				const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"internal compiler error",
					ex.what(),
				}};
				cli_err << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
				cli_err << "}\n";
				rc = 1;
			}
			catch (...)
			{
				cli_err.str("");
				cli_err.clear();
				const std::vector<Rhenium::Diagnostic> uncaught_diags{Rhenium::Diagnostic{
					Rhenium::DiagnosticSeverity::Error,
					Rhenium::DiagnosticPhase::Driver,
					Rhenium::SourceSpan{},
					"internal compiler error",
					"unhandled non-standard exception",
				}};
				cli_err << "{\"ok\":false,\"diagnostics\":";
				Rhenium::AppendDiagnosticsJsonArray(cli_err, uncaught_diags, "rheniumc");
				cli_err << "}\n";
				rc = 1;
			}

			std::fflush(stderr);
			Rhenium::ResetLLVMFatalJsonErrorHandler();
			bool restored_stderr = false;
			for (;;)
			{
				if (::dup2(orig_stderr, STDERR_FILENO) >= 0)
				{
					restored_stderr = true;
					break;
				}
				if (errno != EINTR)
					break;
			}
			if (!restored_stderr)
			{
				// Explicitly close fd 2 so the pipe write end reaches EOF and `reader.join()`
				// can never deadlock even if restoring `STDERR_FILENO` fails.
				::close(STDERR_FILENO);
			}
			reader.join();

			const std::string final_json = SpliceBackendWarningsIntoJson(cli_err.str(), captured);
			if (restored_stderr)
			{
				::close(orig_stderr);
				std::cerr << final_json;
				return rc;
			}
			std::size_t written = 0;
			while (written < final_json.size())
			{
				const ssize_t n = ::write(
					orig_stderr, final_json.data() + written, final_json.size() - written
				);
				if (n > 0)
					written += static_cast<std::size_t>(n);
				else if (n < 0 && errno == EINTR)
					continue;
				else
					break;
			}
			::close(orig_stderr);
			return rc;
		}
		capture_err = errno;
		if (orig_stderr >= 0)
			::close(orig_stderr);
		::close(pipe_fds[0]);
		::close(pipe_fds[1]);
	}
	else if (capture_err == 0)
	{
		capture_err = errno;
	}
#endif

	const std::vector<Rhenium::Diagnostic> setup_diags{Rhenium::Diagnostic{
		Rhenium::DiagnosticSeverity::Error,
		Rhenium::DiagnosticPhase::Driver,
		Rhenium::SourceSpan{},
		"failed to initialize JSON stderr capture",
		capture_err != 0 ? std::strerror(capture_err) : std::string{},
	}};
	std::cerr << "{\"ok\":false,\"diagnostics\":";
	Rhenium::AppendDiagnosticsJsonArray(std::cerr, setup_diags, "rheniumc");
	std::cerr << "}\n";
	return 1;
}
