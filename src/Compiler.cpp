#include "Compiler.h"

#include "Lexer.h"
#include "Parser.h"
#include "Semantics.h"

#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <utility>
#include <vector>

extern char** environ;

namespace Rhenium::Native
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
			if (!output)
			{
				DriverError(diagnostics, "failed while writing output file `" + path + "`");
				return false;
			}
			return true;
		}

		std::string TemporaryObject(std::vector<Diagnostic>& diagnostics)
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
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
		}

		std::string LinkerDriver()
		{
			const char* configured = std::getenv("RHENIUM_CC");
			if (configured && *configured)
				return configured;
			if (access("/usr/bin/clang", X_OK) == 0)
				return "/usr/bin/clang";
			return "clang";
		}
	}  // namespace

	CompileResult Compiler::Compile(const std::string& source, const CompileOptions& options) const
	{
		CompileResult result;
		TokenBuffer   tokens = Lexer(source).Lex();
		Append(result.diagnostics, tokens.diagnostics);
		if (HasErrors(result.diagnostics))
			return result;

		ParseResult parsed = Parser(tokens).ParseModule();
		Append(result.diagnostics, parsed.diagnostics);
		if (HasErrors(result.diagnostics) || !parsed.module)
			return result;

		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		if (!HasErrors(semantics.diagnostics))
			Prover().Prove(*parsed.module, semantics, true);
		Append(result.diagnostics, semantics.diagnostics);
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
		codegen_options.target_triple = options.target_triple;
		codegen_options.optimize      = options.optimize;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, codegen_options, object_path);
		result.llvm_ir        = std::move(generated.llvm_ir);
		result.object_emitted = generated.object_emitted;
		Append(result.diagnostics, std::move(generated.diagnostics));
		if (!HasErrors(result.diagnostics) && options.ir_path)
			WriteText(*options.ir_path, result.llvm_ir, result.diagnostics);

		if (!HasErrors(result.diagnostics) && options.link && object_path && result.object_emitted)
			result.executable_linked = Link(
				*object_path,
				options.output_path,
				generated.target_triple,
				result.diagnostics
			);

		if (temporary_object && object_path)
			std::remove(object_path->c_str());
		return result;
	}

	bool Compiler::Link(
		const std::string&       object_path,
		const std::string&       output_path,
		const std::string&       target_triple,
		std::vector<Diagnostic>& diagnostics
	) const
	{
		const std::string        driver = LinkerDriver();
		std::vector<std::string> arguments_storage;
		arguments_storage.push_back(driver);
		if (!target_triple.empty())
			arguments_storage.push_back("--target=" + target_triple);
		arguments_storage.push_back(object_path);
		arguments_storage.push_back("-o");
		arguments_storage.push_back(output_path);
		std::vector<char*> arguments;
		arguments.reserve(arguments_storage.size() + 1);
		for (std::string& argument: arguments_storage)
			arguments.push_back(argument.data());
		arguments.push_back(nullptr);

		pid_t     process = 0;
		const int spawn_status =
			posix_spawnp(&process, driver.c_str(), nullptr, nullptr, arguments.data(), environ);
		if (spawn_status != 0)
		{
			DriverError(
				diagnostics,
				"failed to start native linker driver `" + driver + "`",
				std::strerror(spawn_status)
			);
			return false;
		}
		int status = 0;
		if (waitpid(process, &status, 0) < 0)
		{
			DriverError(
				diagnostics,
				"failed while waiting for native linker",
				std::strerror(errno)
			);
			return false;
		}
		if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
		{
			DriverError(
				diagnostics,
				"native linker failed",
				WIFEXITED(status) ? "exit status " + std::to_string(WEXITSTATUS(status))
								  : "terminated by a signal"
			);
			return false;
		}
		return true;
	}
}  // namespace Rhenium::Native
