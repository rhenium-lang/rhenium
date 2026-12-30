#include "LspSourceText.h"

#include <gtest/gtest.h>

#include <limits>
#include <string>

namespace
{
	TEST(RheniumLspSourceText, RoundTripsCodePointBoundaries)
	{
		const std::string text = "Aé中😀Z\nend";
		const auto lines = Rhenium::LspSource::ComputeLineStarts(text);
		const size_t offsets[] = {0, 1, 3, 6, 10, 11, 12, 15};
		const std::pair<int, int> positions[] = {
			{0, 0}, {0, 1}, {0, 2}, {0, 3}, {0, 5}, {0, 6}, {1, 0}, {1, 3},
		};
		for (size_t i = 0; i < sizeof(offsets) / sizeof(offsets[0]); ++i)
		{
			EXPECT_EQ(Rhenium::LspSource::PositionFromOffset(text, lines, offsets[i]), positions[i]);
			EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, positions[i].first,
				positions[i].second), offsets[i]);
		}
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, 0, 4), 6u);
		for (size_t byte = 7; byte < 10; ++byte)
			EXPECT_EQ(Rhenium::LspSource::PositionFromOffset(text, lines, byte), positions[3]);
	}

	TEST(RheniumLspSourceText, ClampsCrLfAndDocumentBoundaries)
	{
		const std::string text = "a\r\n\r\n😀";
		const auto lines = Rhenium::LspSource::ComputeLineStarts(text);
		EXPECT_EQ(lines, (std::vector<size_t>{0, 3, 5}));
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, 0, 100), 1u);
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, 1, 100), 3u);
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, -1, -1), 0u);
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, 100, 0), text.size());
		EXPECT_EQ(Rhenium::LspSource::PositionFromOffset(text, lines, 2), (std::pair<int, int>{0, 1}));
		EXPECT_EQ(Rhenium::LspSource::PositionFromOffset(text, lines, std::numeric_limits<size_t>::max()),
			(std::pair<int, int>{2, 2}));
		const auto empty = Rhenium::LspSource::ComputeLineStarts("");
		EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition("", empty, 0, 100), 0u);
		EXPECT_EQ(Rhenium::LspSource::PositionFromOffset("", empty, 100), (std::pair<int, int>{0, 0}));
	}

	TEST(RheniumLspSourceText, InvalidUtf8MakesBoundedProgress)
	{
		const std::string cases[] = {
			"\xc0\xaf", "\xe0\x80\x80", "\xed\xa0\x80", "\xf4\x90\x80\x80",
			"\xf0\x9f", "\xff", "\x80", "\xe2x",
		};
		for (const auto& text : cases)
		{
			const auto lines = Rhenium::LspSource::ComputeLineStarts(text);
			for (size_t offset = 0; offset <= text.size(); ++offset)
			{
				EXPECT_EQ(Rhenium::LspSource::PositionFromOffset(text, lines, offset),
					(std::pair<int, int>{0, static_cast<int>(offset)}));
				EXPECT_EQ(Rhenium::LspSource::OffsetFromPosition(text, lines, 0, offset), offset);
			}
		}
	}
}
