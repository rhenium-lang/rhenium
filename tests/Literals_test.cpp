#include "Literals.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <limits>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium;

	TEST(RheniumLiterals, ParsesDecimalHexBinarySeparatorsAndSuffixes)
	{
		for (const auto& sample: std::vector<std::pair<std::string, std::uint64_t>>{
				 {          "09",      9},
				 {       "1_000",   1000},
				 {      "0xffu8",    255},
				 {"0XCA_FEusize", 0xcafe},
				 {   "0b10_10u6",     10},
				 {       "42i17",     42},
        })
		{
			const ParsedIntegerLiteral parsed = ParseIntegerLiteral(sample.first);
			EXPECT_TRUE(parsed.valid) << sample.first << ": " << parsed.error;
			EXPECT_EQ(parsed.value, sample.second) << sample.first;
		}
		EXPECT_EQ(ParseIntegerLiteral("0xffu8").suffix, "u8");
		EXPECT_EQ(ParseIntegerLiteral("0xffu8").numeric_length, 4u);
		EXPECT_EQ(ParseIntegerLiteral("7isize").suffix, "isize");
		EXPECT_EQ(ParseIntegerLiteral("7isize").numeric_length, 1u);
	}

	TEST(RheniumLiterals, AcceptsTheLargestRepresentableCompilerConstant)
	{
		const ParsedIntegerLiteral parsed = ParseIntegerLiteral("18446744073709551615u64");
		ASSERT_TRUE(parsed.valid) << parsed.error;
		EXPECT_EQ(parsed.value, std::numeric_limits<std::uint64_t>::max());
	}

	TEST(RheniumLiterals, KeepsIntegerPrecisionAboveTheBinary64Mantissa)
	{
		for (const char* spelling: {
				 "9007199254740993", "9_007_199_254_740_993u64", "0x20000000000001u64",
			 })
		{
			const ParsedIntegerLiteral parsed = ParseIntegerLiteral(spelling);
			ASSERT_TRUE(parsed.valid) << parsed.error;
			EXPECT_EQ(parsed.value, UINT64_C(9007199254740993));
		}
	}

	TEST(RheniumLiterals, RejectsOverflowInvalidDigitsSuffixesAndSeparators)
	{
		for (const char* spelling: {
				 "18446744073709551616u64",
				 "0x",
				 "0b102",
				 "12wat",
				 "1__2",
				 "1_",
				 "0x_ff",
				 "7u",
			 })
		{
			const ParsedIntegerLiteral parsed = ParseIntegerLiteral(spelling);
			EXPECT_FALSE(parsed.valid) << spelling;
			EXPECT_FALSE(parsed.error.empty()) << spelling;
		}
	}

	TEST(RheniumLiterals, ParsesDecimalFloatingPointWidthsWithoutRoundingInTheFrontend)
	{
		struct Sample
		{
			const char*   spelling;
			std::uint32_t width;
			std::size_t   numeric_length;
		};
		for (const Sample& sample: {
				 Sample{          "1.25",   0, 4},
				 Sample{     ".5float16",  16, 2},
				 Sample{"1_0.2_5float32",  32, 7},
				 Sample{"6.02e23float64",  64, 7},
				 Sample{  "1e-9float128", 128, 4},
        })
		{
			const ParsedFloatLiteral parsed = ParseFloatLiteral(sample.spelling);
			EXPECT_TRUE(parsed.valid) << sample.spelling << ": " << parsed.error;
			EXPECT_EQ(parsed.bit_width, sample.width) << sample.spelling;
			EXPECT_EQ(parsed.numeric_length, sample.numeric_length) << sample.spelling;
		}
	}

	TEST(RheniumLiterals, RejectsMalformedFloatsAmbiguousFloat8AndAbbreviatedSuffixes)
	{
		for (const char* spelling: {
				 "1e",
				 "1e+",
				 "1._0",
				 ".float32",
				 "1.0f32",
				 "1.0float8",
				 "1.0_float64",
				 "1e_2",
			 })
		{
			const ParsedFloatLiteral parsed = ParseFloatLiteral(spelling);
			EXPECT_FALSE(parsed.valid) << spelling;
			EXPECT_FALSE(parsed.error.empty()) << spelling;
		}
	}

	TEST(RheniumLiterals, DecodesEveryDefinedByteEscapeOnce)
	{
		const DecodedByteLiteral decoded = DecodeByteLiteral(R"rhn(b"A\0\n\r\t\\\'\"\x7f")rhn");
		ASSERT_TRUE(decoded.valid) << decoded.error;
		EXPECT_EQ(
			decoded.bytes,
			(std::vector<std::uint8_t>{'A', 0, '\n', '\r', '\t', '\\', '\'', '"', 0x7f})
		);
	}

	TEST(RheniumLiterals, PreservesUtf8AsExplicitBytes)
	{
		const DecodedByteLiteral decoded = DecodeByteLiteral("b\"é\"");
		ASSERT_TRUE(decoded.valid) << decoded.error;
		EXPECT_EQ(decoded.bytes, (std::vector<std::uint8_t>{0xc3, 0xa9}));
	}

	TEST(RheniumLiterals, RejectsMalformedAndUnknownEscapes)
	{
		for (const char* spelling: {
				 "b\"\\q\"",
				 "b\"\\x0\"",
				 "b\"\\xgg\"",
				 "b\"unterminated",
			 })
		{
			const DecodedByteLiteral decoded = DecodeByteLiteral(spelling);
			EXPECT_FALSE(decoded.valid) << spelling;
			EXPECT_FALSE(decoded.error.empty()) << spelling;
		}
	}
}  // namespace
