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

namespace Rhenium::Native
{
	namespace
	{
		void PrintUsage(std::ostream& output)
		{
			output
				<< "Usage: rheniumc [OPTIONS] INPUT.rhn\n\n"
				<< "Compile and prove one Rhenium translation unit. INPUT may be `-` for "
				   "stdin.\n\n"
				<< "Options:\n"
				<< "  -h, --help           Show this help\n"
				<< "  -o PATH              Write the linked executable to PATH (default: a.out)\n"
				<< "      --check          Parse, type-check, and prove without code generation\n"
				<< "      --emit-ir        Print verified LLVM IR\n"
				<< "      --emit-ir=PATH   Write verified LLVM IR to PATH\n"
				<< "      --emit-obj       Emit an object without linking\n"
				<< "      --emit-obj=PATH  Emit an object to PATH without linking\n"
				<< "      --target TRIPLE  Select an LLVM target triple\n"
				<< "  -O0, -O2             Select code-generation optimization\n";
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
				options.output_path = arguments[index];
				if (options.output_path.empty())
				{
					standard_error << "rheniumc: -o requires a non-empty path\n";
					return 2;
				}
				output_given = true;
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
		    && (print_ir || options.ir_path || emit_object || options.object_path || output_given))
		{
			standard_error << "rheniumc: --check cannot be combined with output options\n";
			return 2;
		}
		if (!options.link && output_given)
		{
			standard_error << "rheniumc: -o names a linked executable; use --emit-obj=PATH\n";
			return 2;
		}
		if (emit_object && !options.object_path)
			options.object_path = input_path == "-" ? "a.o" : ReplaceExtension(input_path, ".o");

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
}  // namespace Rhenium::Native
