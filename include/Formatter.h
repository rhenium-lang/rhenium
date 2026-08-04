#pragma once

#include "AST.h"
#include "Token.h"

#include <string>

namespace Rhenium::Native
{
	class Formatter
	{
	public:
		std::string Format(
			const TokenBuffer& tokens,
			const Module&      module,
			unsigned           line_length = 120
		) const;
	};
}  // namespace Rhenium::Native
