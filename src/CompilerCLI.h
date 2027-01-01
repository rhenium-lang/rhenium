#pragma once

#include <iosfwd>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	enum class ExplainOutputFormat
	{
		None,
		Text,
		Json,
	};

	struct CliOutputPolicy
	{
		bool                json_mode              = false;
		bool                conflict_json_and_text = false;
		bool                diagnostics_json       = false;
		ExplainOutputFormat explain_proof_format   = ExplainOutputFormat::None;
		ExplainOutputFormat explain_codegen_format = ExplainOutputFormat::None;
	};

	CliOutputPolicy ResolveCliOutputPolicy(const std::vector<std::string>& arguments);
	bool            HasJsonOutputFlag(const std::vector<std::string>& arguments);

	int RunCompilerCLI(
		const std::vector<std::string>& arguments,
		std::istream&                   standard_input,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error,
		bool                            use_diagnostic_color = false,
		std::string_view                executable_path      = {}
	);
}  // namespace Rhenium
