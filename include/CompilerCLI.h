#pragma once

#include <iosfwd>
#include <string>
#include <vector>

namespace Rhenium::Native
{
	int RunCompilerCLI(
		const std::vector<std::string>& arguments,
		std::istream&                   standard_input,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error,
		bool                            use_diagnostic_color = false
	);
}  // namespace Rhenium::Native
