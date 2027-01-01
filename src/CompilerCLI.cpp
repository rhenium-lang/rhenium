#include "CompilerCLI.h"

#include "Compiler.h"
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
#include <windows.h>
#else
#if defined(__APPLE__)
#include <mach-o/dyld.h>
#endif
#include <unistd.h>
#endif

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <charconv>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <optional>
#include <ostream>
#include <sstream>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	namespace
	{
		void PrintUsage(std::ostream& output)
		{
			output << "Usage: rheniumc [OPTIONS] INPUT.rhn [MORE.rhn|OBJ.o|LIB.a ...]\n\n"
				   << "Compile and prove one or more Rhenium translation units. INPUT may be `-` "
					  "for stdin.\n\n"
				   << "Options:\n"
				   << "  -h, --help                Show this help\n"
				   << "  -V, --version             Show compiler version\n"
				   << "  -o PATH                   Write the linked output to PATH (default: a.out)\n"
				   << "  -I DIR, --module-path=DIR Add a search directory for `.rhi` interfaces\n"
				   << "      --check               Parse, type-check, and prove only\n"
				   << "      --emit-ir             Print verified LLVM IR\n"
				   << "      --emit-ir=PATH        Write verified LLVM IR to PATH\n"
				   << "      --emit-obj            Emit an object without linking\n"
				   << "      --emit-obj=PATH       Emit an object to PATH without linking\n"
				   << "      --emit-interface      Emit a binary `.rhi` module interface\n"
				   << "      --emit-interface=PATH Emit a binary `.rhi` module interface to PATH\n"
				   << "      --emit-certificate    Emit a kernel-only `.rhcert` proof certificate (minimal TCB)\n"
				   << "      --emit-certificate=PATH Emit a kernel-only `.rhcert` proof certificate to PATH\n"
				   << "      --minimal-tcb         Require 100% elementary kernel-verified witnesses (default with --emit-certificate)\n"
				   << "      --allow-prover-steps  Allow prover-trusted DomainStep witnesses in emitted `.rhcert` certificates\n"
				   << "      --emit-header         Emit a C/C++ header beside the input\n"
				   << "      --emit-header=PATH    Emit a C/C++ header to PATH\n"
				   << "      --checked-exports     Emit `<sym>_checked` C-boundary wrappers validating contracts & overlap\n"
				   << "      --emit-doc-ir=PATH    Emit structured API documentation IR (`RHNDOC1`) to PATH\n"
				   << "      --static-library      Build a static library (use -o to name it)\n"
				   << "      --shared-library      Build a shared library (use -o to name it)\n"
				   << "      --target TRIPLE       Select an LLVM target triple\n"
				   << "      --mcpu=CPU            Select target CPU (e.g. generic, native, skylake-avx512)\n"
				   << "      --mattr=FEATURES      Pass comma-separated LLVM target feature flags\n"
				   << "      --cfg NAME[=true|false], -D NAME[=true|false]\n"
				   << "                            Set a compile-time `cfg(\"NAME\")` boolean flag\n"
				   << "      --diagnostics=FORMAT  Select diagnostic output: text (default) or json\n"
				   << "      --explain-proof[=FORMAT]\n"
				   << "                            Print per-function verification summary (text or json)\n"
				   << "      --explain-codegen[=FORMAT]\n"
				   << "                            Print per-function LLVM IR annotation & symbol summary (text or json)\n"
				   << "      --smt-solver=SOLVER   Select Tier-2 SMT backend (auto|rhenium|builtin|none|z3|cvc5|bitwuzla|PATH)\n"
				   << "      --smt-rlimit=N        Set deterministic Tier-2 SMT step/resource budget\n"
				   << "      --proof-cache=PATH    Persist content-addressed VC proof cache at PATH\n"
				   << "      --proof-cache-dir=DIR Persist content-addressed per-function proof cache in DIR\n"
				   << "      --no-abort-alloc      Require explicit `else` OOM handlers on runtime arrays\n"
				   << "      --max-stack-bytes=N   Enforce static call-graph worst-case stack budget\n"
				   << "      --verify-translation  Validate pre-opt vs optimized LLVM IR refinement\n"
				   << "      --require-formal-tv   Fail translation validation if any function is structural-only\n"
				   << "      --translation-validator=MODE  Select validator: builtin (default) or alive-tv\n"
				   << "  -g, --debug-info          Emit DWARF debug information\n"
				   << "  -O0, -O1, -O2, -O3, -Os, -Oz\n"
				   << "                            Select code-generation optimization level (default: -O2)\n";
		}

		bool HasNativeLinkExtension(std::string_view path)
		{
			auto ends_with = [&](std::string_view suffix)
			{
				return path.size() >= suffix.size()
				    && path.compare(path.size() - suffix.size(), suffix.size(), suffix) == 0;
			};
#if defined(_WIN32)
			return ends_with(".o") || ends_with(".obj") || ends_with(".a") || ends_with(".lib")
			    || ends_with(".dll");
#else
			return ends_with(".o") || ends_with(".a") || ends_with(".so") || ends_with(".dylib");
#endif
		}

		std::optional<std::string> ReadInput(const std::string& path, std::istream& standard_input)
		{
			if (path == "-")
				return ReadSource(standard_input);
			return ReadSourceFile(path);
		}

		std::string ReplaceExtension(std::string path, std::string_view extension)
		{
			const std::size_t slash = path.find_last_of("/\\");
			const std::size_t dot   = path.find_last_of('.');
			if (dot != std::string::npos && (slash == std::string::npos || dot > slash))
				path.resize(dot);
			path += extension;
			return path;
		}

		std::string LibraryPath(const std::string& input, std::string_view extension)
		{
			if (input == "-")
				return "librhenium" + std::string(extension);
			const std::size_t slash = input.find_last_of("/\\");
			const std::size_t begin = slash == std::string::npos ? 0 : slash + 1;
			std::size_t       end   = input.find_last_of('.');
			if (end == std::string::npos || end < begin)
				end = input.size();
			return input.substr(0, begin) + "lib" + input.substr(begin, end - begin)
			     + std::string(extension);
		}
		void EmitCliErrorJson(std::ostream& out, const std::string& message)
		{
			const std::vector<Diagnostic> diags{Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Driver,
				SourceSpan{},
				message,
				{},
			}};
			out << "{\"ok\":false,\"diagnostics\":";
			AppendDiagnosticsJsonArray(out, diags, "rheniumc");
			out << "}\n";
		}

		bool FlagTakesSeparateArg(const std::string& arg)
		{
			return arg == "-o" || arg == "-I" || arg == "-D" || arg == "--cfg"
			    || arg == "--target" || arg == "--mcpu" || arg == "--mattr"
			    || arg == "--module-path";
		}

		bool HasPathSeparator(std::string_view path)
		{
#if defined(_WIN32)
			return path.find_first_of("/\\") != std::string_view::npos;
#else
			return path.find('/') != std::string_view::npos;
#endif
		}

		void PushUniquePath(
			std::vector<std::filesystem::path>& dirs,
			const std::filesystem::path&        dir
		)
		{
			if (dir.empty())
				return;
			const std::filesystem::path normalized = dir.lexically_normal();
			for (const std::filesystem::path& existing: dirs)
			{
				if (existing == normalized)
					return;
			}
			dirs.push_back(normalized);
		}

		void AddExecutableDirsFromPath(
			std::vector<std::filesystem::path>& dirs,
			const std::filesystem::path&        raw_exe_path
		)
		{
			if (raw_exe_path.empty())
				return;
			std::error_code       ec;
			std::filesystem::path abs_exe = raw_exe_path;
			if (abs_exe.is_relative())
			{
				const std::filesystem::path resolved = std::filesystem::absolute(abs_exe, ec);
				if (!ec && !resolved.empty())
					abs_exe = resolved;
			}
			PushUniquePath(dirs, abs_exe.parent_path());

			ec.clear();
			const std::filesystem::path canon_exe = std::filesystem::weakly_canonical(abs_exe, ec);
			if (!ec && !canon_exe.empty())
				PushUniquePath(dirs, canon_exe.parent_path());
		}

		std::optional<std::filesystem::path> FindExecutableOnPath(std::string_view cmd)
		{
			if (cmd.empty())
				return std::nullopt;
			const char* path_env = std::getenv("PATH");
			if (path_env == nullptr || path_env[0] == '\0')
				return std::nullopt;

#if defined(_WIN32)
			constexpr char kPathListSep = ';';
			bool           has_exe_ext  = false;
			if (cmd.size() >= 4)
			{
				std::string tail(cmd.substr(cmd.size() - 4));
				for (char& ch: tail)
					ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
				has_exe_ext = (tail == ".exe");
			}
#else
			constexpr char kPathListSep = ':';
#endif
			const std::string_view path_view(path_env);
			std::size_t            pos = 0;
			while (pos <= path_view.size())
			{
				const std::size_t      sep = path_view.find(kPathListSep, pos);
				const std::string_view seg = sep == std::string_view::npos
				                               ? path_view.substr(pos)
				                               : path_view.substr(pos, sep - pos);
				if (!seg.empty())
				{
					const std::filesystem::path dir(seg);
					std::error_code             ec;
					const std::filesystem::path direct = dir / std::filesystem::path(cmd);
#if defined(_WIN32)
					if (std::filesystem::is_regular_file(direct, ec) && !ec)
						return direct;
					if (!has_exe_ext)
					{
						ec.clear();
						const std::filesystem::path with_exe =
							dir / std::filesystem::path(std::string(cmd) + ".exe");
						if (std::filesystem::is_regular_file(with_exe, ec) && !ec)
							return with_exe;
					}
#else
					if (std::filesystem::is_regular_file(direct, ec) && !ec
					    && ::access(direct.c_str(), X_OK) == 0)
					{
						return direct;
					}
#endif
				}
				if (sep == std::string_view::npos)
					break;
				pos = sep + 1;
			}
			return std::nullopt;
		}

		std::vector<std::filesystem::path> ResolveExecutableDirs(std::string_view executable_path)
		{
			std::vector<std::filesystem::path> dirs;
			if (!executable_path.empty() && HasPathSeparator(executable_path))
			{
				AddExecutableDirsFromPath(dirs, std::filesystem::path(executable_path));
				return dirs;
			}

#if defined(_WIN32)
			{
				std::vector<char> buf(1024);
				for (;;)
				{
					SetLastError(ERROR_SUCCESS);
					const DWORD len =
						GetModuleFileNameA(nullptr, buf.data(), static_cast<DWORD>(buf.size()));
					if (len == 0)
						break;
					if (len < buf.size() - 1 && GetLastError() != ERROR_INSUFFICIENT_BUFFER)
					{
						AddExecutableDirsFromPath(
							dirs, std::filesystem::path(std::string(buf.data(), len))
						);
						break;
					}
					if (buf.size() >= 32768u)
						break;
					buf.resize(buf.size() * 2u);
				}
			}
#elif defined(__APPLE__)
			{
				uint32_t size = 0;
				if (_NSGetExecutablePath(nullptr, &size) == -1 && size > 0 && size <= 32768u)
				{
					std::vector<char> buf(size);
					if (_NSGetExecutablePath(buf.data(), &size) == 0)
						AddExecutableDirsFromPath(dirs, std::filesystem::path(buf.data()));
				}
			}
#endif

			if (!executable_path.empty())
			{
				if (const auto found = FindExecutableOnPath(executable_path))
					AddExecutableDirsFromPath(dirs, *found);
			}
			return dirs;
		}

		void AppendDefaultModuleSearchPaths(
			std::vector<std::string>& search_paths,
			std::string_view          executable_path
		)
		{
			auto append_unique = [&](const std::string& candidate)
			{
				if (candidate.empty())
					return;
				if (std::find(search_paths.begin(), search_paths.end(), candidate)
				    == search_paths.end())
				{
					search_paths.push_back(candidate);
				}
			};
			auto append_existing_dir = [&](const std::filesystem::path& candidate)
			{
				std::error_code ec;
				if (!std::filesystem::is_directory(candidate, ec) || ec)
					return;
				append_unique(candidate.lexically_normal().string());
			};

			// 1. Environment override (appended after explicit -I / --module-path flags).
			if (const char* env_paths = std::getenv("RHENIUM_MODULE_PATH");
			    env_paths != nullptr && env_paths[0] != '\0')
			{
#if defined(_WIN32)
				constexpr char kEnvSep = ';';
#else
				constexpr char kEnvSep = ':';
#endif
				const std::string_view view(env_paths);
				std::size_t            pos = 0;
				while (pos <= view.size())
				{
					const std::size_t      sep = view.find(kEnvSep, pos);
					const std::string_view seg = sep == std::string_view::npos
					                               ? view.substr(pos)
					                               : view.substr(pos, sep - pos);
					if (!seg.empty())
						append_unique(std::string(seg));
					if (sep == std::string_view::npos)
						break;
					pos = sep + 1;
				}
			}

			// 2. Binary-relative installed stdlib interface directories (POSIX & Windows layouts).
			for (const std::filesystem::path& exe_dir: ResolveExecutableDirs(executable_path))
			{
				append_existing_dir(exe_dir / ".." / "share" / "rhenium" / "std" / "ifaces");
				append_existing_dir(exe_dir / ".." / "std" / "ifaces");
			}

			// 3. Compiled-in prefix and standard system prefix fallbacks.
#if defined(RHENIUM_DEFAULT_PREFIX)
			append_existing_dir(
				std::filesystem::path(RHENIUM_DEFAULT_PREFIX) / "share" / "rhenium" / "std"
				/ "ifaces"
			);
#endif
#if !defined(_WIN32)
			append_existing_dir(std::filesystem::path("/usr/local/share/rhenium/std/ifaces"));
			append_existing_dir(std::filesystem::path("/usr/share/rhenium/std/ifaces"));
#endif
		}

		int RunCompilerCLIImpl(
			const std::vector<std::string>& arguments,
			std::istream&                   standard_input,
			std::ostream&                   standard_output,
			std::ostream&                   standard_error,
			bool                            use_diagnostic_color,
			const CliOutputPolicy&          output_policy,
			std::string_view                executable_path
		)
		{
			CompileOptions           options;
			std::vector<std::string> rhn_inputs;
			bool                     print_ir               = false;
			bool                     emit_object            = false;
			bool                     emit_header            = false;
			bool                     emit_interface         = false;
			bool                     emit_certificate       = false;
			bool                     strict_kernel_explicit = false;
			bool                     allow_prover_steps     = false;
			bool                     library_mode           = false;
			bool                     output_given           = false;
			bool                     options_active         = true;
		if (const char* env_cache = std::getenv("RHENIUM_PROOF_CACHE");
		    env_cache && env_cache[0] != '\0')
		{
			const std::string val(env_cache);
			std::error_code   ec;
			const bool        ends_rvc =
				val.size() >= 4 && val.compare(val.size() - 4, 4, ".rvc") == 0;
			if (ends_rvc || std::filesystem::is_regular_file(val, ec))
				options.proof_options.cache_path = val;
			else
				options.proof_options.function_cache_dir = val;
		}

		for (std::size_t index = 0; index < arguments.size(); ++index)
		{
			const std::string& argument = arguments[index];
			if (options_active && argument == "--")
			{
				options_active = false;
				continue;
			}
			if (options_active && (argument == "-h" || argument == "--help"))
			{
				PrintUsage(standard_output);
				return 0;
			}
			if (options_active && (argument == "-V" || argument == "--version"))
			{
				standard_output << "rheniumc 0.1.0\n";
				return 0;
			}
			if (options_active && argument == "-o")
			{
				if (++index == arguments.size())
				{
					standard_error << "rheniumc: -o requires a path\n";
					return 2;
				}
				if (output_given)
				{
					standard_error << "rheniumc: linked output path specified more than once\n";
					return 2;
				}
				options.output_path = arguments[index];
				if (options.output_path.empty())
				{
					standard_error << "rheniumc: -o requires a non-empty path\n";
					return 2;
				}
				output_given = true;
				continue;
			}
			if (options_active
			    && (argument == "--static-library"
			        || argument.compare(0, 17, "--static-library=") == 0
			        || argument == "--shared-library"
			        || argument.compare(0, 17, "--shared-library=") == 0))
			{
				if (library_mode)
				{
					standard_error << "rheniumc: select only one library output mode\n";
					return 2;
				}
				const bool shared = argument.compare(0, 8, "--shared") == 0;
				options.output_kind =
					shared ? LinkedOutputKind::SharedLibrary : LinkedOutputKind::StaticLibrary;
				options.link             = true;
				library_mode             = true;
				const std::size_t equals = argument.find('=');
				if (equals != std::string::npos)
				{
					if (output_given)
					{
						standard_error
							<< "rheniumc: linked output path specified more than once\n";
						return 2;
					}
					options.output_path = argument.substr(equals + 1);
					if (options.output_path.empty())
					{
						standard_error << "rheniumc: library output requires a non-empty path\n";
						return 2;
					}
					output_given = true;
				}
				continue;
			}
			if (options_active && argument == "--check")
			{
				options.check_only = true;
				options.link       = false;
				continue;
			}
			if (options_active && argument == "-O0")
			{
				options.optimize  = false;
				options.opt_level = OptLevel::O0;
				continue;
			}
			if (options_active && argument == "-O1")
			{
				options.optimize  = true;
				options.opt_level = OptLevel::O1;
				continue;
			}
			if (options_active && argument == "-O2")
			{
				options.optimize  = true;
				options.opt_level = OptLevel::O2;
				continue;
			}
			if (options_active && argument == "-O3")
			{
				options.optimize  = true;
				options.opt_level = OptLevel::O3;
				continue;
			}
			if (options_active && argument == "-Os")
			{
				options.optimize  = true;
				options.opt_level = OptLevel::Os;
				continue;
			}
			if (options_active && argument == "-Oz")
			{
				options.optimize  = true;
				options.opt_level = OptLevel::Oz;
				continue;
			}
			if (options_active && argument == "-Ofast")
			{
				standard_error
					<< "rheniumc: `-Ofast` is unsupported because fast-math transformations "
					   "(assuming no NaNs/infinities and reassociating floating-point "
					   "operations) violate Rhenium's IEEE-754 floating-point soundness proofs; "
					   "use `-O3` instead\n";
				return 2;
			}
			if (options_active && (argument == "-g" || argument == "--debug-info"))
			{
				options.debug_info = true;
				continue;
			}
			if (options_active
			    && (argument == "--target" || argument.compare(0, 9, "--target=") == 0))
			{
				if (argument == "--target")
				{
					if (++index == arguments.size())
					{
						standard_error << "rheniumc: --target requires a triple\n";
						return 2;
					}
					options.target_triple = arguments[index];
				}
				else
					options.target_triple = argument.substr(9);
				if (options.target_triple.empty())
				{
					standard_error << "rheniumc: --target requires a triple\n";
					return 2;
				}
				continue;
			}
			if (options_active
			    && (argument == "--mcpu" || argument.compare(0, 7, "--mcpu=") == 0))
			{
				if (argument == "--mcpu")
				{
					if (++index == arguments.size())
					{
						standard_error << "rheniumc: --mcpu requires a CPU name\n";
						return 2;
					}
					options.cpu = arguments[index];
				}
				else
					options.cpu = argument.substr(7);
				if (options.cpu.empty())
				{
					standard_error << "rheniumc: --mcpu requires a CPU name\n";
					return 2;
				}
				continue;
			}
			if (options_active
			    && (argument == "--mattr" || argument.compare(0, 8, "--mattr=") == 0))
			{
				if (argument == "--mattr")
				{
					if (++index == arguments.size())
					{
						standard_error << "rheniumc: --mattr requires a feature string\n";
						return 2;
					}
					options.features = arguments[index];
				}
				else
					options.features = argument.substr(8);
				continue;
			}
			if (options_active
			    && (argument == "--cfg" || argument.compare(0, 6, "--cfg=") == 0
			        || argument == "-D" || (argument.size() > 2 && argument.compare(0, 2, "-D") == 0)))
			{
				std::string spec;
				if (argument == "--cfg" || argument == "-D")
				{
					if (++index == arguments.size())
					{
						standard_error << "rheniumc: " << argument << " requires NAME[=true|false]\n";
						return 2;
					}
					spec = arguments[index];
				}
				else if (argument.compare(0, 6, "--cfg=") == 0)
					spec = argument.substr(6);
				else
					spec = argument.substr(2);
				std::string flag_name = spec;
				bool        flag_val  = true;
				const std::size_t eq  = spec.find('=');
				if (eq != std::string::npos)
				{
					flag_name               = spec.substr(0, eq);
					const std::string rhs   = spec.substr(eq + 1);
					if (rhs == "true" || rhs == "1")
						flag_val = true;
					else if (rhs == "false" || rhs == "0")
						flag_val = false;
					else
					{
						standard_error << "rheniumc: invalid boolean value `" << rhs
									   << "` for compile-time flag `" << flag_name
									   << "` (expected true|false|1|0)\n";
						return 2;
					}
				}
				if (flag_name.empty())
				{
					standard_error << "rheniumc: compile-time flag name cannot be empty\n";
					return 2;
				}
				options.cfg_flags[flag_name] = flag_val;
				continue;
			}
			if (options_active && argument == "--emit-ir")
			{
				print_ir = true;
				continue;
			}
			if (options_active && argument.compare(0, 10, "--emit-ir=") == 0)
			{
				const std::string path = argument.substr(10);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-ir requires a non-empty path\n";
					return 2;
				}
				options.ir_path = path;
				continue;
			}
			if (options_active && argument == "--emit-obj")
			{
				emit_object  = true;
				options.link = false;
				continue;
			}
			if (options_active && argument.compare(0, 11, "--emit-obj=") == 0)
			{
				const std::string path = argument.substr(11);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-obj requires a non-empty path\n";
					return 2;
				}
				options.object_path = path;
				options.link        = false;
				continue;
			}
			if (options_active && argument == "-I")
			{
				if (++index == arguments.size() || arguments[index].empty())
				{
					standard_error << "rheniumc: -I requires a directory path\n";
					return 2;
				}
				options.module_paths.push_back(arguments[index]);
				continue;
			}
			if (options_active && argument.size() > 2 && argument.compare(0, 2, "-I") == 0)
			{
				options.module_paths.push_back(argument.substr(2));
				continue;
			}
			if (options_active
			    && (argument == "--module-path" || argument.compare(0, 14, "--module-path=") == 0))
			{
				std::string dir;
				if (argument == "--module-path")
				{
					if (++index == arguments.size())
					{
						standard_error << "rheniumc: --module-path requires a directory path\n";
						return 2;
					}
					dir = arguments[index];
				}
				else
					dir = argument.substr(14);
				if (dir.empty())
				{
					standard_error << "rheniumc: --module-path requires a directory path\n";
					return 2;
				}
				options.module_paths.push_back(std::move(dir));
				continue;
			}
			if (options_active && argument == "--emit-interface")
			{
				if (emit_interface)
				{
					standard_error << "rheniumc: --emit-interface specified more than once\n";
					return 2;
				}
				emit_interface = true;
				continue;
			}
			if (options_active && argument.compare(0, 17, "--emit-interface=") == 0)
			{
				if (emit_interface)
				{
					standard_error << "rheniumc: --emit-interface specified more than once\n";
					return 2;
				}
				const std::string path = argument.substr(17);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-interface requires a non-empty path\n";
					return 2;
				}
				options.interface_path = path;
				emit_interface         = true;
				continue;
			}
			if (options_active && argument == "--emit-certificate")
			{
				if (emit_certificate)
				{
					standard_error << "rheniumc: --emit-certificate specified more than once\n";
					return 2;
				}
				emit_certificate = true;
				continue;
			}
			if (options_active && argument.compare(0, 19, "--emit-certificate=") == 0)
			{
				if (emit_certificate)
				{
					standard_error << "rheniumc: --emit-certificate specified more than once\n";
					return 2;
				}
				const std::string path = argument.substr(19);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-certificate requires a non-empty path\n";
					return 2;
				}
				options.certificate_path = path;
				emit_certificate         = true;
				continue;
			}
			if (options_active && (argument == "--minimal-tcb" || argument == "--strict-kernel"))
			{
				strict_kernel_explicit = true;
				continue;
			}
			if (options_active && argument == "--allow-prover-steps")
			{
				allow_prover_steps = true;
				continue;
			}
			if (options_active && argument == "--emit-header")
			{
				if (emit_header)
				{
					standard_error << "rheniumc: --emit-header specified more than once\n";
					return 2;
				}
				emit_header = true;
				continue;
			}
			if (options_active && argument.compare(0, 14, "--emit-header=") == 0)
			{
				if (emit_header)
				{
					standard_error << "rheniumc: --emit-header specified more than once\n";
					return 2;
				}
				const std::string path = argument.substr(14);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-header requires a non-empty path\n";
					return 2;
				}
				options.header_path = path;
				emit_header         = true;
				continue;
			}
			if (options_active && argument.compare(0, 14, "--emit-doc-ir=") == 0)
			{
				const std::string path = argument.substr(14);
				if (path.empty())
				{
					standard_error << "rheniumc: --emit-doc-ir requires a non-empty path\n";
					return 2;
				}
				options.doc_ir_path = path;
				continue;
			}
			if (options_active && argument.compare(0, 14, "--diagnostics=") == 0)
			{
				const std::string fmt = argument.substr(14);
				if (fmt != "text" && fmt != "json")
				{
					standard_error << "rheniumc: --diagnostics must be `text` or `json`\n";
					return 2;
				}
				continue;
			}
			if (options_active
			    && (argument == "--explain-proof"
			        || argument.compare(0, 16, "--explain-proof=") == 0))
			{
				if (argument != "--explain-proof")
				{
					const std::string fmt = argument.substr(16);
					if (fmt != "text" && fmt != "json")
					{
						standard_error << "rheniumc: --explain-proof must be `text` or `json`\n";
						return 2;
					}
				}
				options.explain_proof = true;
				continue;
			}
			if (options_active
			    && (argument == "--explain-codegen"
			        || argument.compare(0, 18, "--explain-codegen=") == 0))
			{
				if (argument != "--explain-codegen")
				{
					const std::string fmt = argument.substr(18);
					if (fmt != "text" && fmt != "json")
					{
						standard_error << "rheniumc: --explain-codegen must be `text` or `json`\n";
						return 2;
					}
				}
				options.explain_codegen = true;
				continue;
			}
			if (options_active && argument.compare(0, 13, "--smt-solver=") == 0)
			{
				const std::string solver = argument.substr(13);
				if (solver.empty())
				{
					standard_error << "rheniumc: --smt-solver requires a backend name or path\n";
					return 2;
				}
				options.proof_options.smt.solver           = solver;
				options.translation_validation.smt.solver  = solver;
				continue;
			}
			if (options_active && argument.compare(0, 13, "--smt-rlimit=") == 0)
			{
				const std::string val     = argument.substr(13);
				std::uint64_t     parsed  = 0;
				bool              digits  = !val.empty();
				for (char ch: val)
					if (ch < '0' || ch > '9')
						digits = false;
				const auto res = std::from_chars(val.data(), val.data() + val.size(), parsed, 10);
				if (!digits || res.ec != std::errc{} || res.ptr != val.data() + val.size())
				{
					standard_error << "rheniumc: --smt-rlimit requires a non-negative integer\n";
					return 2;
				}
				options.proof_options.smt.rlimit          = parsed;
				options.translation_validation.smt_rlimit = parsed;
				continue;
			}
			if (options_active && argument.compare(0, 14, "--proof-cache=") == 0)
			{
				options.proof_options.cache_path = argument.substr(14);
				continue;
			}
			if (options_active && argument.compare(0, 18, "--proof-cache-dir=") == 0)
			{
				options.proof_options.function_cache_dir = argument.substr(18);
				continue;
			}
			if (options_active && argument == "--no-abort-alloc")
			{
				options.forbid_abort_alloc = true;
				continue;
			}
			if (options_active && argument == "--checked-exports")
			{
				options.checked_exports = true;
				continue;
			}
			if (options_active && argument.compare(0, 18, "--max-stack-bytes=") == 0)
			{
				const std::string val    = argument.substr(18);
				std::uint64_t     parsed = 0;
				bool              digits = !val.empty();
				for (char ch: val)
					if (ch < '0' || ch > '9')
						digits = false;
				const auto res = std::from_chars(val.data(), val.data() + val.size(), parsed, 10);
				if (!digits || res.ec != std::errc{} || res.ptr != val.data() + val.size()
				    || parsed == 0)
				{
					standard_error
						<< "rheniumc: --max-stack-bytes requires a positive integer byte count\n";
					return 2;
				}
				options.max_stack_bytes = parsed;
				continue;
			}
			if (options_active && argument == "--verify-translation")
			{
				options.verify_translation = true;
				continue;
			}
			if (options_active && argument == "--require-formal-tv")
			{
				options.verify_translation                    = true;
				options.translation_validation.require_formal = true;
				continue;
			}
			if (options_active && argument == "--require-exact-formal-tv")
			{
				options.verify_translation                          = true;
				options.translation_validation.require_formal       = true;
				options.translation_validation.require_exact_formal = true;
				continue;
			}
			if (options_active && argument.compare(0, 24, "--translation-validator=") == 0)
			{
				const std::string mode = argument.substr(24);
				if (mode == "builtin")
				{
					options.verify_translation               = true;
					options.translation_validation.validator = TranslationValidatorKind::Builtin;
				}
				else if (mode == "alive-tv")
				{
					options.verify_translation               = true;
					options.translation_validation.validator = TranslationValidatorKind::AliveTv;
					if (const char* env = std::getenv("RHENIUM_ALIVE_TV"); env && *env)
						options.translation_validation.alive_tv_path = env;
				}
				else
				{
					standard_error << "rheniumc: --translation-validator must be `builtin` or "
					                  "`alive-tv`\n";
					return 2;
				}
				continue;
			}
			if (options_active && argument.size() > 1 && argument.front() == '-')
			{
				standard_error << "rheniumc: unknown option `" << argument << "`\n";
				return 2;
			}
			if (HasNativeLinkExtension(argument))
				options.extra_link_inputs.push_back(argument);
			else
				rhn_inputs.push_back(argument);
		}

		const bool                any_json            = output_policy.json_mode;
		const ExplainOutputFormat explain_proof_fmt   = output_policy.explain_proof_format;
		const ExplainOutputFormat explain_codegen_fmt = output_policy.explain_codegen_format;
		if (output_policy.conflict_json_and_text)
		{
			standard_error
				<< "rheniumc: cannot combine JSON output mode with explicit `=text` output\n";
			return 2;
		}
		if (strict_kernel_explicit && allow_prover_steps)
		{
			standard_error
				<< "rheniumc: --minimal-tcb cannot be combined with --allow-prover-steps\n";
			return 2;
		}
		if (strict_kernel_explicit || (emit_certificate && !allow_prover_steps))
			options.proof_options.strict_kernel = true;

		if (rhn_inputs.empty())
		{
			if (any_json)
				standard_error << "rheniumc: no input files specified\n";
			else
				PrintUsage(standard_error);
			return 2;
		}
		if (options.check_only && options.explain_codegen)
		{
			standard_error
				<< "rheniumc: --check cannot be combined with --explain-codegen\n";
			return 2;
		}
		if (options.check_only
		    && (print_ir || options.ir_path || emit_object || options.object_path || emit_header
		        || emit_interface || library_mode || output_given))
		{
			standard_error << "rheniumc: --check cannot be combined with output options\n";
			return 2;
		}
		if (library_mode && (emit_object || options.object_path))
		{
			standard_error << "rheniumc: a library mode cannot be combined with --emit-obj\n";
			return 2;
		}
		if (!options.link && output_given)
		{
			standard_error << "rheniumc: -o names a linked output; use --emit-obj=PATH\n";
			return 2;
		}
		AppendDefaultModuleSearchPaths(options.module_paths, executable_path);
		if (rhn_inputs.size() > 1)
		{
			if (print_ir || options.ir_path || emit_object || options.object_path || emit_header
			    || emit_interface || emit_certificate || options.certificate_path
			    || options.doc_ir_path)
			{
				standard_error
					<< "rheniumc: single-unit emit options cannot be combined with multiple `.rhn` "
					   "inputs\n";
				return 2;
			}
			for (const std::string& p: rhn_inputs)
				if (p == "-")
				{
					standard_error
						<< "rheniumc: `-` (stdin) cannot be combined with multiple input files\n";
					return 2;
				}
			if (library_mode && !output_given)
			{
				constexpr std::string_view kSharedExt =
#if defined(__APPLE__)
					".dylib";
#else
					".so";
#endif
				options.output_path = LibraryPath(
					rhn_inputs.front(),
					options.output_kind == LinkedOutputKind::StaticLibrary ? ".a" : kSharedExt
				);
			}
			CompileResult      result    = Compiler().CompileFiles(rhn_inputs, options);
			const std::string& diag_file =
				result.diagnostic_file.empty() ? std::string("rheniumc") : result.diagnostic_file;
			const bool has_errors = HasErrors(result.diagnostics);
			const bool proof_json =
				explain_proof_fmt == ExplainOutputFormat::Json && !result.unit_proof_reports.empty();
			const bool codegen_json =
				explain_codegen_fmt == ExplainOutputFormat::Json
				&& !result.unit_codegen_reports.empty();
			auto emit_proof_units_json = [&](std::ostream& out)
			{
				out << '[';
				for (std::size_t ui = 0; ui < result.unit_proof_reports.size(); ++ui)
				{
					if (ui != 0)
						out << ',';
					out << FormatProofExplainJson(result.unit_proof_reports[ui]);
				}
				out << ']';
			};
			auto emit_codegen_units_json = [&](std::ostream& out)
			{
				out << '[';
				for (std::size_t ui = 0; ui < result.unit_codegen_reports.size(); ++ui)
				{
					if (ui != 0)
						out << ',';
					out << FormatCodegenExplainJson(result.unit_codegen_reports[ui]);
				}
				out << ']';
			};
			if (any_json)
			{
				standard_error << "{\"ok\":" << (has_errors ? "false" : "true")
				               << ",\"diagnostics\":";
				AppendDiagnosticsJsonArray(standard_error, result.diagnostics, diag_file);
				if (proof_json)
				{
					standard_error << ",\"explain_proof_units\":";
					emit_proof_units_json(standard_error);
				}
				if (codegen_json)
				{
					standard_error << ",\"explain_codegen_units\":";
					emit_codegen_units_json(standard_error);
				}
				standard_error << "}\n";
			}
			else
			{
				static const std::string kEmptySource;
				for (const Diagnostic& diagnostic: result.diagnostics)
				{
					const std::string& unit_file =
						diagnostic.file.empty() ? diag_file : diagnostic.file;
					const std::string& unit_src =
						unit_file == result.diagnostic_file ? result.diagnostic_source
						                                    : kEmptySource;
					standard_error << FormatDiagnostic(
										  diagnostic,
										  unit_file,
										  unit_src,
										  use_diagnostic_color
									  )
					               << '\n';
				}
				if (explain_proof_fmt == ExplainOutputFormat::Text)
					for (const ProofExplainReport& rep: result.unit_proof_reports)
						standard_error << FormatProofExplainText(rep);
				if (explain_codegen_fmt == ExplainOutputFormat::Text)
					for (const CodegenExplainReport& rep: result.unit_codegen_reports)
						standard_error << FormatCodegenExplainText(rep);
			}
			return has_errors ? 1 : 0;
		}

		const std::string& input_path = rhn_inputs.front();
		if (emit_object && !options.object_path)
			options.object_path = input_path == "-" ? "a.o" : ReplaceExtension(input_path, ".o");
		if (library_mode && !output_given)
		{
			constexpr std::string_view kSharedExt =
#if defined(__APPLE__)
				".dylib";
#elif defined(_WIN32)
				".dll";
#else
				".so";
#endif
			options.output_path = LibraryPath(
				input_path,
				options.output_kind == LinkedOutputKind::StaticLibrary ? ".a" : kSharedExt
			);
		}
		if (emit_header && !options.header_path)
			options.header_path =
				input_path == "-" ? "rhenium.h" : ReplaceExtension(input_path, ".h");
		if (emit_interface && !options.interface_path)
			options.interface_path =
				input_path == "-" ? "module.rhi" : ReplaceExtension(input_path, ".rhi");
		if (emit_certificate && !options.certificate_path)
			options.certificate_path =
				input_path == "-" ? "module.rhcert" : ReplaceExtension(input_path, ".rhcert");

		options.input_name                = input_path == "-" ? "<stdin>" : input_path;
		std::optional<std::string> source = ReadInput(input_path, standard_input);
		if (!source)
		{
			if (any_json)
			{
				const std::vector<Diagnostic> io_diags{Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Driver,
					SourceSpan{},
					"cannot read `" + input_path + "`",
					std::strerror(errno),
				}};
				standard_error << "{\"ok\":false,\"diagnostics\":";
				AppendDiagnosticsJsonArray(standard_error, io_diags, options.input_name);
				standard_error << "}\n";
			}
			else
			{
				standard_error << "rheniumc: cannot read `" << input_path
				               << "`: " << std::strerror(errno) << '\n';
			}
			return 1;
		}

		CompileResult result     = Compiler().Compile(*source, options);
		const bool    has_errors = HasErrors(result.diagnostics);
		const bool    proof_json =
			explain_proof_fmt == ExplainOutputFormat::Json && result.proof_report.has_value();
		const bool codegen_json =
			explain_codegen_fmt == ExplainOutputFormat::Json && result.codegen_report.has_value();
		if (any_json)
		{
			// Emit one consistent, valid RFC 8259 JSON envelope across all JSON modes.
			standard_error << "{\"ok\":" << (has_errors ? "false" : "true")
			               << ",\"diagnostics\":";
			AppendDiagnosticsJsonArray(standard_error, result.diagnostics, options.input_name);
			if (proof_json)
				standard_error << ",\"explain_proof\":"
				               << FormatProofExplainJson(*result.proof_report);
			if (codegen_json)
				standard_error << ",\"explain_codegen\":"
				               << FormatCodegenExplainJson(*result.codegen_report);
			standard_error << "}\n";
		}
		else
		{
			for (const Diagnostic& diagnostic: result.diagnostics)
				standard_error
					<< FormatDiagnostic(diagnostic, options.input_name, *source, use_diagnostic_color)
					<< '\n';
			if (explain_proof_fmt == ExplainOutputFormat::Text && result.proof_report)
				standard_error << FormatProofExplainText(*result.proof_report);
			if (explain_codegen_fmt == ExplainOutputFormat::Text && result.codegen_report)
				standard_error << FormatCodegenExplainText(*result.codegen_report);
		}
		if (print_ir && !has_errors)
			standard_output << result.llvm_ir;
		return has_errors ? 1 : 0;
		}
	}  // namespace

	CliOutputPolicy ResolveCliOutputPolicy(const std::vector<std::string>& arguments)
	{
		bool saw_explicit_json   = false;
		bool saw_explicit_text   = false;
		bool saw_explain_proof   = false;
		bool saw_explain_codegen = false;
		for (std::size_t i = 0; i < arguments.size(); ++i)
		{
			const std::string& arg = arguments[i];
			if (arg == "--")
				break;
			if (FlagTakesSeparateArg(arg))
			{
				++i;
				continue;
			}
			if (arg == "--diagnostics=json")
			{
				saw_explicit_json = true;
			}
			else if (arg == "--diagnostics=text")
			{
				saw_explicit_text = true;
			}
			else if (arg == "--explain-proof")
			{
				saw_explain_proof = true;
			}
			else if (arg == "--explain-proof=json")
			{
				saw_explain_proof = true;
				saw_explicit_json = true;
			}
			else if (arg == "--explain-proof=text")
			{
				saw_explain_proof = true;
				saw_explicit_text = true;
			}
			else if (arg == "--explain-codegen")
			{
				saw_explain_codegen = true;
			}
			else if (arg == "--explain-codegen=json")
			{
				saw_explain_codegen = true;
				saw_explicit_json   = true;
			}
			else if (arg == "--explain-codegen=text")
			{
				saw_explain_codegen = true;
				saw_explicit_text   = true;
			}
		}

		CliOutputPolicy policy;
		policy.json_mode              = saw_explicit_json;
		policy.conflict_json_and_text = saw_explicit_json && saw_explicit_text;
		policy.diagnostics_json       = saw_explicit_json;
		if (saw_explain_proof)
			policy.explain_proof_format =
				policy.json_mode ? ExplainOutputFormat::Json : ExplainOutputFormat::Text;
		if (saw_explain_codegen)
			policy.explain_codegen_format =
				policy.json_mode ? ExplainOutputFormat::Json : ExplainOutputFormat::Text;
		return policy;
	}

	bool HasJsonOutputFlag(const std::vector<std::string>& arguments)
	{
		return ResolveCliOutputPolicy(arguments).json_mode;
	}

	int RunCompilerCLI(
		const std::vector<std::string>& arguments,
		std::istream&                   standard_input,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error,
		bool                            use_diagnostic_color,
		std::string_view                executable_path
	)
	{
		const CliOutputPolicy policy = ResolveCliOutputPolicy(arguments);
		if (!policy.json_mode)
		{
			return RunCompilerCLIImpl(
				arguments,
				standard_input,
				standard_output,
				standard_error,
				use_diagnostic_color,
				policy,
				executable_path
			);
		}
		std::ostringstream local_err;
		const int          rc = RunCompilerCLIImpl(
			arguments,
			standard_input,
			standard_output,
			local_err,
			false,
			policy,
			executable_path
		);
		std::string err_text = local_err.str();
		if (rc == 2 && !err_text.empty() && err_text.front() != '{')
		{
			while (!err_text.empty()
			       && (err_text.back() == '\n' || err_text.back() == '\r'))
				err_text.pop_back();
			if (err_text.rfind("rheniumc: ", 0) == 0)
				err_text.erase(0, 10);
			EmitCliErrorJson(standard_error, err_text);
			return rc;
		}
		standard_error << err_text;
		return rc;
	}
}  // namespace Rhenium
