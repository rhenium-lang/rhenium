#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium::Native
{
	struct ParsedIntegerLiteral
	{
		bool          valid = false;
		std::uint64_t value = 0;
		std::string   suffix;
		std::string   error;
	};

	struct DecodedByteLiteral
	{
		bool                      valid = false;
		std::vector<std::uint8_t> bytes;
		std::string               error;
	};

	ParsedIntegerLiteral ParseIntegerLiteral(std::string_view spelling);
	DecodedByteLiteral   DecodeByteLiteral(std::string_view spelling);
}  // namespace Rhenium::Native
