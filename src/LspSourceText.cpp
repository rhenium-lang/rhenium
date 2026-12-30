#include "LspSourceText.h"

// UTF-8/UTF-16 LSP position mapping with strict decoding, code-point boundary clamping, and CRLF bounds.

#include <algorithm>
#include <cstdint>

namespace Rhenium::LspSource
{
	std::vector<std::size_t> ComputeLineStarts(std::string_view text)
	{
		std::vector<std::size_t> starts{0};
		for (std::size_t index = 0; index < text.size(); ++index)
		{
			if (text[index] == '\n')
				starts.push_back(index + 1);
			else if (text[index] == '\r'
			         && (index + 1 >= text.size() || text[index + 1] != '\n'))
				starts.push_back(index + 1);
		}
		return starts;
	}

	struct DecodedCodePoint
	{
		std::uint32_t value = 0xfffd;
		std::size_t   bytes = 1;
	};

	static DecodedCodePoint DecodeUtf8(std::string_view text, std::size_t offset)
	{
		if (offset >= text.size())
			return {0, 0};
		const auto first = static_cast<unsigned char>(text[offset]);
		if (first < 0x80)
			return {first, 1};
		std::size_t   bytes      = 0;
		std::uint32_t code_point = 0;
		if ((first & 0xe0) == 0xc0)
		{
			bytes      = 2;
			code_point = first & 0x1f;
		}
		else if ((first & 0xf0) == 0xe0)
		{
			bytes      = 3;
			code_point = first & 0x0f;
		}
		else if ((first & 0xf8) == 0xf0)
		{
			bytes      = 4;
			code_point = first & 0x07;
		}
		else
			return {};
		if (bytes > text.size() - offset)
			return {};
		for (std::size_t index = 1; index < bytes; ++index)
		{
			const auto continuation = static_cast<unsigned char>(text[offset + index]);
			if ((continuation & 0xc0) != 0x80)
				return {};
			code_point = (code_point << 6) | (continuation & 0x3f);
		}
		if ((bytes == 2 && code_point < 0x80)
		    || (bytes == 3 && code_point < 0x800)
		    || (bytes == 4 && code_point < 0x10000)
		    || (code_point >= 0xd800 && code_point <= 0xdfff)
		    || code_point > 0x10ffff)
			return {};
		return {code_point, bytes};
	}

	static std::size_t LineEnd(
		std::string_view text,
		const std::vector<std::size_t>& line_starts,
		std::size_t line
	)
	{
		std::size_t end = line + 1 < line_starts.size() ? line_starts[line + 1] - 1 : text.size();
		while (end > line_starts[line] && (text[end - 1] == '\r' || text[end - 1] == '\n'))
			--end;
		return end;
	}

	std::pair<int, int> PositionFromOffset(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		std::size_t                     offset
	)
	{
		if (line_starts.empty())
			return {0, 0};
		offset             = std::min(offset, text.size());
		auto line_iterator = std::upper_bound(line_starts.begin(), line_starts.end(), offset);
		const std::size_t line =
			line_iterator == line_starts.begin()
				? 0
				: static_cast<std::size_t>(line_iterator - line_starts.begin() - 1);
		offset = std::min(offset, LineEnd(text, line_starts, line));
		std::size_t cursor       = line_starts[line];
		int         utf16_column = 0;
		while (cursor < offset)
		{
			const DecodedCodePoint decoded = DecodeUtf8(text, cursor);
			if (decoded.bytes == 0 || cursor + decoded.bytes > offset)
			{
				break;
			}
			utf16_column += decoded.value > 0xffff ? 2 : 1;
			cursor       += decoded.bytes;
		}
		return {static_cast<int>(line), utf16_column};
	}

	std::size_t OffsetFromPosition(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		int                             line,
		int                             utf16_column
	)
	{
		if (line_starts.empty())
			return 0;
		line         = std::max(0, line);
		utf16_column = std::max(0, utf16_column);
		if (line >= static_cast<int>(line_starts.size()))
			return text.size();
		std::size_t       cursor         = line_starts[static_cast<std::size_t>(line)];
		const std::size_t end = LineEnd(text, line_starts, static_cast<std::size_t>(line));
		int               consumed_units = 0;
		while (cursor < end && consumed_units < utf16_column)
		{
			const DecodedCodePoint decoded = DecodeUtf8(text, cursor);
			const int              units   = decoded.value > 0xffff ? 2 : 1;
			if (consumed_units + units > utf16_column)
				break;
			consumed_units += units;
			cursor         += std::max<std::size_t>(decoded.bytes, 1);
		}
		return cursor;
	}

} // namespace Rhenium::LspSource
