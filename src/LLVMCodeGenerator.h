#pragma once

#include "AST.h"
#include "Semantics.h"
#include "Source.h"
#include "TranslationValidator.h"

#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	enum class OptLevel
	{
		O0,
		O1,
		O2,
		O3,
		Os,
		Oz,
	};

	const char* OptLevelFlagName(OptLevel level);

	struct FunctionCodegenExplain
	{
		std::string              name;
		bool                     is_internal        = false;
		std::size_t              nuw_ops            = 0;
		std::size_t              nsw_ops            = 0;
		std::size_t              noalias_params     = 0;
		std::size_t              range_metadata     = 0;
		std::size_t              udiv_exact_ops     = 0;
		std::size_t              sdiv_exact_ops     = 0;
		std::size_t              ct_select_barriers = 0;
		std::size_t              trap_calls         = 0;
		std::vector<std::string> external_calls;
	};

	struct CodegenExplainReport
	{
		std::string                                module_name;
		OptLevel                                   opt_level = OptLevel::O2;
		std::string                                target_triple;
		std::string                                target_abi;
		std::string                                cpu;
		std::string                                features;
		std::vector<FunctionCodegenExplain>        functions;
		std::vector<std::string>                   ir_external_declarations;
		std::vector<std::string>                   memory_intrinsics;
		std::optional<std::vector<std::string>>    object_undefined_symbols;
		std::size_t                                total_nuw_ops            = 0;
		std::size_t                                total_nsw_ops            = 0;
		std::size_t                                total_noalias_params     = 0;
		std::size_t                                total_range_metadata     = 0;
		std::size_t                                total_udiv_exact_ops     = 0;
		std::size_t                                total_sdiv_exact_ops     = 0;
		std::size_t                                total_ct_select_barriers = 0;
		std::size_t                                total_trap_calls         = 0;
	};

	CodegenExplainReport AnalyzeLLVMIRForExplain(
		std::string_view llvm_ir,
		std::string      module_name,
		OptLevel         opt_level,
		std::string      target_triple,
		std::string      cpu,
		std::string      features,
		std::string      target_abi = {}
	);
	// Read-only ELF64 `SHT_SYMTAB` undefined-symbol reader for object-level explain output.
	// Returns `std::nullopt` if `object_path` is not a readable ELF64 relocatable object
	// (e.g. Mach-O or COFF).
	std::optional<std::vector<std::string>> ReadElf64UndefinedSymbols(
		const std::string& object_path
	);
	std::string FormatCodegenExplainText(const CodegenExplainReport& report);
	std::string FormatCodegenExplainJson(const CodegenExplainReport& report);

	struct LLVMCodegenOptions
	{
		std::string                  module_name = "rhenium.module";
		std::string                  source_path;
		std::string                  target_triple;
		std::string                  cpu = "generic";
		std::string                  features;
		bool                         optimize = true;
		std::optional<OptLevel>      opt_level;
		bool                         debug_info           = false;
		bool                         checked_exports      = false;
		bool                         has_max_stack_budget = false;
		bool                         verify_translation   = false;
		TranslationValidationOptions translation_validation;
		bool                         explain_codegen = false;

		OptLevel EffectiveOptLevel() const
		{
			if (opt_level.has_value())
				return *opt_level;
			return optimize ? OptLevel::O2 : OptLevel::O0;
		}
	};

	struct LLVMCodegenResult
	{
		std::string                                llvm_ir;
		std::string                                target_triple;
		std::string                                target_abi;
		std::string                                object_format;
		std::string                                resolved_cpu;
		std::string                                resolved_features;
		bool                                       object_emitted = false;
		std::optional<std::vector<std::string>>    object_undefined_symbols;
		std::optional<TranslationValidationResult> translation_validation;
		std::vector<Diagnostic>                    diagnostics;
	};

	struct TargetProbeResult
	{
		bool        llvm_available     = false;
		bool        target_supported   = false;
		std::string normalized_triple;
		std::string resolved_cpu;
		std::string resolved_features;
		unsigned    pointer_size_bytes = 0;
		std::string object_format;
		std::string target_abi;
		std::string error;
	};

	struct CanonicalTargetTriple
	{
		bool        valid              = false;
		bool        narrow_pointer_env = false;
		bool        unsupported_format = false;
		bool        has_uppercase      = false;
		bool        has_delimiter      = false;
		std::string arch;
		std::string os;
		std::string abi;
		std::string format;
		std::string abi_tag;
	};

	// Single authoritative target-triple parser shared by `Compiler` and `LLVMCodeGenerator`.
	// Enforces lowercase canonical spelling, positive 64-bit architecture and object-format
	// (`elf`/`coff`/`macho`) allowlists, and exact OS/vendor separation without substring drift.
	CanonicalTargetTriple ParseCanonicalTargetTriple(
		std::string_view raw_triple,
		bool             allow_abi_tag = false
	);

	// Pure, LLVM-free early validation of user-supplied target triple, CPU, and feature flags.
	// Rejects 32-bit/unrecognized x86-64 or RV64 CPUs and fatal subtarget mode toggles before
	// proving or LLVM initialization so check-only builds and library callers never abort.
	bool ValidateTargetCpuAndFeaturesEarly(
		std::string_view         triple,
		std::string_view         cpu,
		std::string_view         features,
		bool                     emit_feature_warnings,
		std::vector<Diagnostic>& diagnostics
	);

	// Validates target-specific type/layout restrictions (such as `float128` on
	// `wasm64-unknown-emscripten`) before interface, certificate, or codegen emission.
	bool ValidateSemanticModelForTarget(
		const SemanticModel&     semantics,
		std::string_view         triple,
		std::vector<Diagnostic>& diagnostics
	);

	// Cached, read-only LLVM target probe normalizing the triple, checking pointer width,
	// and extracting the authoritative object format and ABI (e.g. RV64 ELF `e_flags`,
	// COFF `win64`, Mach-O `aapcs64-darwin`) directly from LLVM without writing to disk.
	TargetProbeResult ProbeTargetConfig(
		std::string_view triple,
		std::string_view cpu      = "generic",
		std::string_view features = ""
	);

	// Used ONLY by the standalone `rheniumc` executable in JSON CLI mode so an LLVM fatal
	// error emits a structured RFC 8259 JSON diagnostic on `output_fd` instead of exiting
	// silently while fd 2 is redirected to a pipe.
	void TryInstallLLVMFatalJsonErrorHandler(int output_fd);
	void ResetLLVMFatalJsonErrorHandler();

	class LLVMCodeGenerator
	{
	public:
		LLVMCodegenResult Generate(
			const Module&                     module,
			const SemanticModel&              semantics,
			const LLVMCodegenOptions&         options,
			const std::optional<std::string>& object_path = std::nullopt
		);
	};
}  // namespace Rhenium
