#pragma once

#include "AST.h"

#include <string>
#include <string_view>

namespace Rhenium
{
	class Formatter
	{
	public:
		std::string Format(
			std::string_view source,
			const Module&    module,
			unsigned         line_length = 120
		) const;
	};
}  // namespace Rhenium
