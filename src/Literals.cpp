#include "Literals.h"

#include <algorithm>
#include <cctype>
#include <limits>

namespace Rhenium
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

		result.numeric_length = cursor;
		result.suffix         = std::string(spelling.substr(cursor));
		if (!ValidIntegerSuffix(result.suffix))
		{
			result.error = "invalid integer suffix `" + result.suffix + "`";
			return result;
		}
		result.value = value;
		result.valid = true;
		return result;
	}

	ParsedFloatLiteral ParseFloatLiteral(std::string_view spelling)
	{
		ParsedFloatLiteral result;
		if (spelling.empty())
		{
			result.error = "floating-point literal is empty";
			return result;
		}

		std::size_t cursor = 0;
		auto        digits = [&](bool required) -> bool
		{
			bool saw_digit          = false;
			bool previous_separator = false;
			while (cursor < spelling.size())
			{
				const char character = spelling[cursor];
				if (std::isdigit(static_cast<unsigned char>(character)) != 0)
				{
					saw_digit          = true;
					previous_separator = false;
					++cursor;
					continue;
				}
				if (character != '_')
					break;
				if (!saw_digit || previous_separator)
				{
					result.error = "digit separators must appear between digits";
					return false;
				}
				previous_separator = true;
				++cursor;
			}
			if (previous_separator)
			{
				result.error = "digit separators must appear between digits";
				return false;
			}
			if (required && !saw_digit)
			{
				result.error = "floating-point literal requires decimal digits";
				return false;
			}
			return true;
		};

		const bool leading_dot = spelling.front() == '.';
		if (!leading_dot && !digits(true))
			return result;
		bool saw_dot = false;
		if (cursor < spelling.size() && spelling[cursor] == '.')
		{
			saw_dot = true;
			++cursor;
			if (!digits(leading_dot))
				return result;
		}
		bool saw_exponent = false;
		if (cursor < spelling.size() && (spelling[cursor] == 'e' || spelling[cursor] == 'E'))
		{
			saw_exponent = true;
			++cursor;
			if (cursor < spelling.size() && (spelling[cursor] == '+' || spelling[cursor] == '-'))
				++cursor;
			if (!digits(true))
				return result;
		}
		if (!saw_dot && !saw_exponent)
		{
			result.error = "floating-point literal requires a decimal point or exponent";
			return result;
		}

		result.numeric_length         = cursor;
		const std::string_view suffix = spelling.substr(cursor);
		if (suffix.empty())
			result.bit_width = 0;
		else if (suffix == "float16")
			result.bit_width = 16;
		else if (suffix == "float32")
			result.bit_width = 32;
		else if (suffix == "float64")
			result.bit_width = 64;
		else if (suffix == "float128")
			result.bit_width = 128;
		else
		{
			result.error = "invalid floating-point suffix `" + std::string(suffix) + "`";
			return result;
		}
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
					{
						const unsigned char lead = static_cast<unsigned char>(escape);
						if (lead >= 0x20u && lead < 0x7fu)
						{
							result.error = std::string("unknown escape sequence `\\") + escape + '`';
						}
						else
						{
							// Check if `spelling[cursor - 1 ..]` starts a valid UTF-8 scalar so we
							// never split a multi-byte sequence into invalid UTF-8 diagnostics.
							const std::size_t start = cursor - 1;
							std::size_t       len   = 0;
							if ((lead & 0xE0u) == 0xC0u && lead >= 0xC2u)
								len = 2;
							else if ((lead & 0xF0u) == 0xE0u)
								len = 3;
							else if ((lead & 0xF8u) == 0xF0u && lead <= 0xF4u)
								len = 4;
							bool valid_utf8 = len >= 2 && start + len <= end;
							if (valid_utf8)
							{
								for (std::size_t k = 1; k < len; ++k)
									if ((static_cast<unsigned char>(spelling[start + k]) & 0xC0u)
									    != 0x80u)
										valid_utf8 = false;
								if (valid_utf8 && len == 3)
								{
									const unsigned char c1 =
										static_cast<unsigned char>(spelling[start + 1]);
									if ((lead == 0xE0u && c1 < 0xA0u)
									    || (lead == 0xEDu && c1 >= 0xA0u))
										valid_utf8 = false;
								}
								else if (valid_utf8 && len == 4)
								{
									const unsigned char c1 =
										static_cast<unsigned char>(spelling[start + 1]);
									if ((lead == 0xF0u && c1 < 0x90u)
									    || (lead == 0xF4u && c1 >= 0x90u))
										valid_utf8 = false;
								}
							}
							if (valid_utf8)
							{
								result.error = "unknown escape sequence `\\"
								             + std::string(spelling.substr(start, len)) + "`";
							}
							else
							{
								constexpr char kHex[] = "0123456789abcdef";
								result.error          = "unknown escape sequence `\\x";
								result.error.push_back(kHex[lead >> 4]);
								result.error.push_back(kHex[lead & 0x0fu]);
								result.error.push_back('`');
							}
						}
						return result;
					}
			}
			result.bytes.push_back(value);
		}
		result.valid = true;
		return result;
	}
}  // namespace Rhenium
