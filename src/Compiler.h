#pragma once

#include "LLVMCodeGenerator.h"
#include "Source.h"
#include "VerificationProver.h"

#include <optional>
#include <string>
#include <unordered_map>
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
#if defined(_WIN32)
		std::string                output_path = "a.exe";
#else
		std::string                output_path = "a.out";
#endif
		std::optional<std::string> ir_path;
		std::optional<std::string> object_path;
		std::optional<std::string> header_path;
		std::optional<std::string> interface_path;
		std::optional<std::string> certificate_path;
		std::optional<std::string> doc_ir_path;
		std::vector<std::string>   module_paths;
		std::vector<std::string>   extra_link_inputs;
		std::string                target_triple;
		std::string                cpu = "generic";
		std::string                features;
		std::unordered_map<std::string, bool> cfg_flags;
		LinkedOutputKind           output_kind = LinkedOutputKind::Executable;
		ProofOptions                 proof_options;
		std::optional<std::uint64_t> max_stack_bytes;
		bool                         forbid_abort_alloc = false;
		bool                         check_only = false;
		bool                         optimize   = true;
		std::optional<OptLevel>      opt_level;
		bool                         debug_info         = false;
		bool                         checked_exports    = false;
		bool                         verify_translation = false;
		TranslationValidationOptions translation_validation;
		bool                         link            = true;
		bool                         explain_proof   = false;
		bool                         explain_codegen = false;

		OptLevel EffectiveOptLevel() const
		{
			if (opt_level.has_value())
				return *opt_level;
			return optimize ? OptLevel::O2 : OptLevel::O0;
		}
	};

	struct CompileResult
	{
		std::string                                llvm_ir;
		std::string                                foreign_header;
		std::vector<Diagnostic>                    diagnostics;
		std::string                                diagnostic_file;
		std::string                                diagnostic_source;
		std::vector<std::string>                   resolved_link_objects;
		std::vector<std::string>                   resolved_link_libraries;
		std::uint64_t                              interface_hash        = 0;
		bool                                       object_emitted        = false;
		bool                                       header_emitted        = false;
		bool                                       interface_emitted     = false;
		bool                                       certificate_emitted   = false;
		bool                                       doc_ir_emitted        = false;
		bool                                       linked_output_emitted = false;
		bool                                       executable_linked     = false;
		std::optional<TranslationValidationResult> translation_validation;
		std::optional<ProofExplainReport>          proof_report;
		std::optional<CodegenExplainReport>        codegen_report;
		std::vector<ProofExplainReport>            unit_proof_reports;
		std::vector<CodegenExplainReport>          unit_codegen_reports;
	};

	class Compiler
	{
	public:
		CompileResult Compile(const std::string& source, const CompileOptions& options) const;
		CompileResult CompileFiles(
			const std::vector<std::string>& input_paths,
			const CompileOptions&           options
		) const;

	private:
		bool Link(
			const std::vector<std::string>& object_paths,
			const std::vector<std::string>& link_libraries,
			const std::string&              output_path,
			const std::string&              target_triple,
			bool                            shared,
			std::vector<Diagnostic>&        diagnostics
		) const;
		bool Archive(
			const std::vector<std::string>& object_paths,
			const std::string&              output_path,
			std::vector<Diagnostic>&        diagnostics
		) const;
	};
}  // namespace Rhenium
