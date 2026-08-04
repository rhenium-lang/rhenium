#include "Literals.h"

#include <algorithm>
#include <cctype>
#include <limits>

namespace Rhenium::Native
{
	namespace
	{
		int DigitValue(char character)
		{
			if (character >= '0' && character <= '9')
				return character - '0';
			if (character >= 'a' && character <= 'f')
				return character - 'a' + 10;
			if (character >= 'A' && character <= 'F')
				return character - 'A' + 10;
			return -1;
		}

		bool ValidIntegerSuffix(std::string_view suffix)
		{
			if (suffix.empty() || suffix == "usize" || suffix == "isize")
				return true;
			if (suffix.size() < 2 || (suffix.front() != 'u' && suffix.front() != 'i'))
				return false;
			return std::all_of(
				suffix.begin() + 1,
				suffix.end(),
				[](char character)
				{ return std::isdigit(static_cast<unsigned char>(character)) != 0; }
			);
		}
	}  // namespace

	ParsedIntegerLiteral ParseIntegerLiteral(std::string_view spelling)
	{
		ParsedIntegerLiteral result;
		if (spelling.empty())
		{
			result.error = "integer literal is empty";
			return result;
		}

		unsigned    base   = 10;
		std::size_t cursor = 0;
		if (spelling.size() >= 2 && spelling[0] == '0'
		    && (spelling[1] == 'x' || spelling[1] == 'X'))
		{
			base   = 16;
			cursor = 2;
		}
		else if (spelling.size() >= 2 && spelling[0] == '0'
		         && (spelling[1] == 'b' || spelling[1] == 'B'))
		{
			base   = 2;
			cursor = 2;
		}

		bool          saw_digit          = false;
		bool          previous_separator = false;
		std::uint64_t value              = 0;
		for (; cursor < spelling.size(); ++cursor)
		{
			const char character = spelling[cursor];
			if (character == '_')
			{
				if (!saw_digit || previous_separator)
				{
					result.error = "digit separators must appear between digits";
					return result;
				}
				previous_separator = true;
				continue;
			}
			const int digit = DigitValue(character);
			if (digit < 0 || static_cast<unsigned>(digit) >= base)
				break;
			if (previous_separator)
				previous_separator = false;
			saw_digit = true;
			if (value
			    > (std::numeric_limits<std::uint64_t>::max() - static_cast<std::uint64_t>(digit))
			          / base)
			{
				result.error = "integer literal exceeds the compiler's 64-bit constant range";
				return result;
			}
			value = value * base + static_cast<unsigned>(digit);
		}
		if (!saw_digit)
		{
			result.error = "integer literal has no digits";
			return result;
		}
		if (previous_separator)
		{
			result.error = "digit separators must appear between digits";
			return result;
		}

		result.suffix = std::string(spelling.substr(cursor));
		if (!ValidIntegerSuffix(result.suffix))
		{
			result.error = "invalid integer suffix `" + result.suffix + "`";
			return result;
		}
		result.value = value;
		result.valid = true;
		return result;
	}

	DecodedByteLiteral DecodeByteLiteral(std::string_view spelling)
	{
		DecodedByteLiteral result;
		std::size_t        quote = !spelling.empty() && spelling.front() == 'b' ? 1 : 0;
		if (quote >= spelling.size() || (spelling[quote] != '\'' && spelling[quote] != '"')
		    || spelling.size() < quote + 2 || spelling.back() != spelling[quote])
		{
			result.error = "malformed quoted literal";
			return result;
		}

		const std::size_t end = spelling.size() - 1;
		for (std::size_t cursor = quote + 1; cursor < end;)
		{
			unsigned char value = static_cast<unsigned char>(spelling[cursor++]);
			if (value != '\\')
			{
				result.bytes.push_back(value);
				continue;
			}
			if (cursor == end)
			{
				result.error = "incomplete escape sequence";
				return result;
			}
			const char escape = spelling[cursor++];
			switch (escape)
			{
				case '0': value = 0; break;
				case 'n': value = '\n'; break;
				case 'r': value = '\r'; break;
				case 't': value = '\t'; break;
				case '\\': value = '\\'; break;
				case '\'': value = '\''; break;
				case '"': value = '"'; break;
				case 'x':
					{
						if (cursor + 1 >= end)
						{
							result.error = "`\\x` escape requires exactly two hexadecimal digits";
							return result;
						}
						const int high = DigitValue(spelling[cursor]);
						const int low  = DigitValue(spelling[cursor + 1]);
						if (high < 0 || high >= 16 || low < 0 || low >= 16)
						{
							result.error = "`\\x` escape contains a non-hexadecimal digit";
							return result;
						}
						value   = static_cast<unsigned char>((high << 4) | low);
						cursor += 2;
						break;
					}
				default:
					result.error = std::string("unknown escape sequence `\\") + escape + '`';
					return result;
			}
			result.bytes.push_back(value);
		}
		result.valid = true;
		return result;
	}
}  // namespace Rhenium::Native
