#pragma once

#include "SmtSolver.h"
#include "Source.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace Rhenium
{
	enum class TranslationValidatorKind
	{
		Builtin,
		AliveTv,
	};

	struct TranslationValidationOptions
	{
		TranslationValidatorKind validator             = TranslationValidatorKind::Builtin;
		SmtOptions               smt;
		std::uint64_t            smt_rlimit            = 250000;
		std::size_t              concrete_samples      = 96;
		std::size_t              interpreter_max_steps = 25000;
		std::uint64_t            seed                  = 0x54565F54554E47ULL;
		std::string              alive_tv_path         = "alive-tv";
		bool                     require_formal        = false;
		bool                     require_exact_formal  = false;
	};

	enum class FunctionValidationMethod
	{
		StructuralOnly,
		FormalSmt,
		ConcreteDifferential,
		ExternalAliveTv,
	};

	struct FunctionValidationReport
	{
		std::string              name;
		FunctionValidationMethod method = FunctionValidationMethod::StructuralOnly;
		bool                     passed = true;
		std::string              detail;
	};

	struct TranslationValidationResult
	{
		bool                                  ok = true;
		std::size_t                           functions_checked       = 0;
		std::size_t                           formally_verified       = 0;
		std::size_t                           differentially_verified = 0;
		std::size_t                           structurally_verified   = 0;
		std::vector<FunctionValidationReport> reports;
		std::vector<Diagnostic>               diagnostics;
	};

	/// Validates that `target_ir` (e.g. post-`-O2`) refines `source_ir` (pre-`-O2`)
	/// under Alive2-style poison/UB semantics, concrete exact-width execution, and
	/// module-wide structural safety invariants.
	TranslationValidationResult ValidateLLVMTranslation(
		const std::string&                  source_ir,
		const std::string&                  target_ir,
		const TranslationValidationOptions& options = {}
	);
}  // namespace Rhenium
