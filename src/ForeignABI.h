#pragma once

#include "AST.h"
#include "Semantics.h"

#include <string>
#include <string_view>

namespace Rhenium
{
	bool IsForeignIdentifier(std::string_view name);

	std::string ForeignStructName(
		const std::string&   struct_key,
		const SemanticModel* semantics      = nullptr,
		std::string_view     context_module = {}
	);

	bool IsForeignABIType(
		const Type&          type,
		bool                 allow_void,
		bool                 allow_slice,
		ExportLinkage        linkage,
		std::string&         reason,
		const SemanticModel* semantics      = nullptr,
		bool                 behind_pointer = false
	);

	std::string ForeignSymbolName(
		std::string_view      module_name,
		const FunctionSymbol& function,
		std::string_view      target_triple = {},
		const SemanticModel*  semantics     = nullptr
	);

	std::string GenerateForeignHeader(
		const Module&        module,
		const SemanticModel& semantics,
		bool                 checked_exports = false
	);
}  // namespace Rhenium
