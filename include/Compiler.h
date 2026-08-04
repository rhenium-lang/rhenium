#pragma once

#include "LLVMCodeGenerator.h"
#include "Source.h"

#include <optional>
#include <string>
#include <vector>

namespace Rhenium::Native
{
	struct CompileOptions
	{
		std::string                input_name  = "<memory>";
		std::string                output_path = "a.out";
		std::optional<std::string> ir_path;
		std::optional<std::string> object_path;
		std::string                target_triple;
		bool                       check_only    = false;
		// Native emission is always proof-gated. This flag remains for source and
		// command-line compatibility while the transitional driver is retired.
		bool                       strict_proofs = true;
		bool                       optimize      = true;
		bool                       link          = true;
	};

	struct CompileResult
	{
		std::string             llvm_ir;
		std::vector<Diagnostic> diagnostics;
		bool                    object_emitted    = false;
		bool                    executable_linked = false;
	};

	class Compiler
	{
	public:
		CompileResult Compile(const std::string& source, const CompileOptions& options) const;

	private:
		bool Link(
			const std::string&       object_path,
			const std::string&       output_path,
			const std::string&       target_triple,
			std::vector<Diagnostic>& diagnostics
		) const;
	};
}  // namespace Rhenium::Native
