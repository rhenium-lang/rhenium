#pragma once

#include "LLVMCodeGenerator.h"
#include "Source.h"

#include <optional>
#include <string>
#include <vector>

namespace Rhenium
{
	enum class LinkedOutputKind
	{
		Executable,
		StaticLibrary,
		SharedLibrary,
	};

	struct CompileOptions
	{
		std::string                input_name  = "<memory>";
		std::string                output_path = "a.out";
		std::optional<std::string> ir_path;
		std::optional<std::string> object_path;
		std::optional<std::string> header_path;
		std::string                target_triple;
		LinkedOutputKind           output_kind = LinkedOutputKind::Executable;
		bool                       check_only  = false;
		bool                       optimize    = true;
		bool                       link        = true;
	};

	struct CompileResult
	{
		std::string             llvm_ir;
		std::string             foreign_header;
		std::vector<Diagnostic> diagnostics;
		bool                    object_emitted        = false;
		bool                    header_emitted        = false;
		bool                    linked_output_emitted = false;
		bool                    executable_linked     = false;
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
			bool                     shared,
			std::vector<Diagnostic>& diagnostics
		) const;
		bool Archive(
			const std::string&       object_path,
			const std::string&       output_path,
			std::vector<Diagnostic>& diagnostics
		) const;
	};
}  // namespace Rhenium
