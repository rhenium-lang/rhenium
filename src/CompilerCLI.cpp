#include "CompilerCLI.h"

#include "Compiler.h"
#include "Source.h"

#include <cerrno>
#include <cstring>
#include <optional>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	namespace
	{
		void PrintUsage(std::ostream& output)
		{
			output << "Usage: rheniumc [OPTIONS] INPUT.rhn\n\n"
				   << "Compile and prove one Rhenium translation unit. INPUT may be `-` for "
					  "stdin.\n\n"
				   << "Options:\n"
				   << "  -h, --help             Show this help\n"
				   << "  -o PATH                Write the linked output to PATH (default: a.out)\n"
				   << "      --check            Parse, type-check, and prove only\n"
				   << "      --emit-ir          Print verified LLVM IR\n"
				   << "      --emit-ir=PATH     Write verified LLVM IR to PATH\n"
				   << "      --emit-obj         Emit an object without linking\n"
				   << "      --emit-obj=PATH    Emit an object to PATH without linking\n"
				   << "      --emit-header      Emit a C/C++ header beside the input\n"
				   << "      --emit-header=PATH Emit a C/C++ header to PATH\n"
				   << "      --static-library   Build a static library (use -o to name it)\n"
				   << "      --shared-library   Build a shared library (use -o to name it)\n"
				   << "      --target TRIPLE    Select an LLVM target triple\n"
				   << "  -O0, -O2               Select code-generation optimization\n";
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
	}  // namespace

	int RunCompilerCLI(
		const std::vector<std::string>& arguments,
		std::istream&                   standard_input,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error,
		bool                            use_diagnostic_color
	)
	{
		CompileOptions options;
		std::string    input_path;
		bool           print_ir       = false;
		bool           emit_object    = false;
		bool           emit_header    = false;
		bool           library_mode   = false;
		bool           output_given   = false;
		bool           options_active = true;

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
				options.optimize = false;
				continue;
			}
			if (options_active && argument == "-O2")
			{
				options.optimize = true;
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
			if (options_active && argument.size() > 1 && argument.front() == '-')
			{
				standard_error << "rheniumc: unknown option `" << argument << "`\n";
				return 2;
			}
			if (!input_path.empty())
			{
				standard_error << "rheniumc: exactly one input file is required\n";
				return 2;
			}
			input_path = argument;
		}

		if (input_path.empty())
		{
			PrintUsage(standard_error);
			return 2;
		}
		if (options.check_only
		    && (print_ir || options.ir_path || emit_object || options.object_path || emit_header
		        || library_mode || output_given))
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
		if (emit_object && !options.object_path)
			options.object_path = input_path == "-" ? "a.o" : ReplaceExtension(input_path, ".o");
		if (library_mode && !output_given)
			options.output_path = LibraryPath(
				input_path,
				options.output_kind == LinkedOutputKind::StaticLibrary ? ".a" : ".so"
			);
		if (emit_header && !options.header_path)
			options.header_path =
				input_path == "-" ? "rhenium.h" : ReplaceExtension(input_path, ".h");

		options.input_name                = input_path == "-" ? "<stdin>" : input_path;
		std::optional<std::string> source = ReadInput(input_path, standard_input);
		if (!source)
		{
			standard_error << "rheniumc: cannot read `" << input_path
						   << "`: " << std::strerror(errno) << '\n';
			return 1;
		}

		CompileResult result = Compiler().Compile(*source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			standard_error
				<< FormatDiagnostic(diagnostic, options.input_name, *source, use_diagnostic_color)
				<< '\n';
		if (print_ir && !HasErrors(result.diagnostics))
			standard_output << result.llvm_ir;
		return HasErrors(result.diagnostics) ? 1 : 0;
	}
}  // namespace Rhenium
