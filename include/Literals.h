#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	struct ParsedIntegerLiteral
	{
		bool          valid          = false;
		std::uint64_t value          = 0;
		std::size_t   numeric_length = 0;
		std::string   suffix;
		std::string   error;
	};

	struct ParsedFloatLiteral
	{
		bool          valid          = false;
		std::uint32_t bit_width      = 0;
		std::size_t   numeric_length = 0;
		std::string   error;
	};

	struct DecodedByteLiteral
	{
		bool                      valid = false;
		std::vector<std::uint8_t> bytes;
		std::string               error;
	};

	ParsedIntegerLiteral ParseIntegerLiteral(std::string_view spelling);
	ParsedFloatLiteral   ParseFloatLiteral(std::string_view spelling);
	DecodedByteLiteral   DecodeByteLiteral(std::string_view spelling);
}  // namespace Rhenium
