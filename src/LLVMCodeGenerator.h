#pragma once

#include "AST.h"
#include "Semantics.h"
#include "Source.h"
#include "TranslationValidator.h"

#include <optional>
#include <string>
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

	struct LLVMCodegenOptions
	{
		std::string                  module_name = "rhenium.module";
		std::string                  source_path;
		std::string                  target_triple;
		std::string                  cpu = "generic";
		std::string                  features;
		bool                         optimize = true;
		std::optional<OptLevel>      opt_level;
		bool                         debug_info         = false;
		bool                         checked_exports    = false;
		bool                         verify_translation = false;
		TranslationValidationOptions translation_validation;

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
		bool                                       object_emitted = false;
		std::optional<TranslationValidationResult> translation_validation;
		std::vector<Diagnostic>                    diagnostics;
	};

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
