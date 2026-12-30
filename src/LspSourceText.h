#pragma once

#include <cstddef>
#include <string_view>
#include <utility>
#include <vector>

namespace Rhenium::LspSource
{
	// The line index belongs to exactly this source revision. No per-byte records.
	std::vector<std::size_t> ComputeLineStarts(std::string_view text);

	// Protocol positions are zero-based UTF-16 code units; parser offsets are
	// UTF-8 bytes. Clamp to line content (excluding CRLF/LF), never split a valid
	// code point. Invalid UTF-8 advances one byte/replacement unit at a time.
	std::pair<int, int> PositionFromOffset(
		std::string_view text,
		const std::vector<std::size_t>& line_starts,
		std::size_t offset
	);
	std::size_t OffsetFromPosition(
		std::string_view text,
		const std::vector<std::size_t>& line_starts,
		int line,
		int utf16_column
	);
}
