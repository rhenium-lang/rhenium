#include "Compiler.h"
#include "Source.h"

#include <unistd.h>

#include <cstdlib>
#include <fstream>
#include <iostream>
#include <optional>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium::Native;

	void Usage(std::ostream& output)
	{
		output << "usage: rheniumc [options] input.rhn\n"
				  "  -o PATH              output executable (default: a.out)\n"
				  "  --emit-ir[=PATH]     print IR or write it to PATH\n"
				  "  --emit-obj[=PATH]    emit an object without linking\n"
				  "  --check              parse, type-check, and prove only\n"
				  "  --target TRIPLE      select an LLVM target triple\n"
				  "  -O0 | -O2           select native codegen optimization\n";
	}

	std::optional<std::string> ReadInput(const std::string& path)
	{
		if (path == "-")
		{
			return std::string(
				std::istreambuf_iterator<char>(std::cin),
				std::istreambuf_iterator<char>()
			);
		}
		std::ifstream input(path, std::ios::binary);
		if (!input)
			return std::nullopt;
		return std::string(std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>());
	}

	std::string ReplaceExtension(std::string path, const std::string& extension)
	{
		const std::size_t slash = path.find_last_of('/');
		const std::size_t dot   = path.find_last_of('.');
		if (dot != std::string::npos && (slash == std::string::npos || dot > slash))
			path.resize(dot);
		return path + extension;
	}

	bool UseDiagnosticColor()
	{
		if (std::getenv("NO_COLOR") != nullptr)
			return false;
		const char* term = std::getenv("TERM");
		return isatty(STDERR_FILENO) != 0 && (!term || std::string(term) != "dumb");
	}
}  // namespace

int main(int argc, char** argv)
{
	using namespace Rhenium::Native;
	CompileOptions options;
	std::string    input_path;
	bool           print_ir    = false;
	bool           emit_object = false;
	for (int index = 1; index < argc; ++index)
	{
		const std::string argument = argv[index];
		if (argument == "-h" || argument == "--help")
		{
			Usage(std::cout);
			return 0;
		}
		if (argument == "-o")
		{
			if (++index >= argc)
			{
				std::cerr << "rheniumc: -o requires a path\n";
				return 2;
			}
			options.output_path = argv[index];
			continue;
		}
		if (argument == "--check")
		{
			options.check_only = true;
			options.link       = false;
			continue;
		}
		if (argument == "-O0")
		{
			options.optimize = false;
			continue;
		}
		if (argument == "-O2")
		{
			options.optimize = true;
			continue;
		}
		if (argument == "--target")
		{
			if (++index >= argc)
			{
				std::cerr << "rheniumc: --target requires a triple\n";
				return 2;
			}
			options.target_triple = argv[index];
			continue;
		}
		if (argument == "--emit-ir")
		{
			print_ir = true;
			continue;
		}
		if (argument.rfind("--emit-ir=", 0) == 0)
		{
			options.ir_path = argument.substr(10);
			continue;
		}
		if (argument == "--emit-obj")
		{
			emit_object  = true;
			options.link = false;
			continue;
		}
		if (argument.rfind("--emit-obj=", 0) == 0)
		{
			options.object_path = argument.substr(11);
			options.link        = false;
			continue;
		}
		if (!argument.empty() && argument[0] == '-' && argument != "-")
		{
			std::cerr << "rheniumc: unknown option `" << argument << "`\n";
			return 2;
		}
		if (!input_path.empty())
		{
			std::cerr << "rheniumc: only one input file is currently supported\n";
			return 2;
		}
		input_path = argument;
	}

	if (input_path.empty())
	{
		Usage(std::cerr);
		return 2;
	}
	if (emit_object && !options.object_path)
		options.object_path = input_path == "-" ? "a.o" : ReplaceExtension(input_path, ".o");
	options.input_name                = input_path;
	std::optional<std::string> source = ReadInput(input_path);
	if (!source)
	{
		std::cerr << "rheniumc: cannot read `" << input_path << "`\n";
		return 1;
	}

	CompileResult result = Compiler().Compile(*source, options);
	for (const Diagnostic& diagnostic: result.diagnostics)
		std::cerr << FormatDiagnostic(diagnostic, input_path, *source, UseDiagnosticColor())
				  << '\n';
	if (print_ir && !HasErrors(result.diagnostics))
		std::cout << result.llvm_ir;
	return HasErrors(result.diagnostics) ? 1 : 0;
}
