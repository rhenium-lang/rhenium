#include "Json.h"
#include "rhenium_json.h"
#include "rhenium_json_constants.h"

#include <gtest/gtest.h>

#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <string>
#include <string_view>
#include <vector>

namespace
{
	using namespace Rhenium;

	// Helper invoking the raw C ABI with guarded canary buffers around mutable outputs.
	struct GuardedParseOutcome
	{
		std::uint32_t             rc = 0;
		JsonParseInfo             info{};
		std::vector<JsonToken>    tokens;
		std::vector<std::uint8_t> pool;
	};

	GuardedParseOutcome RawParse(
		std::string_view input,
		std::size_t      tok_cap,
		std::size_t      pool_cap,
		std::uint32_t    max_depth = 64
	)
	{
		GuardedParseOutcome out;
		constexpr std::size_t kGuard = 4;

		std::vector<JsonToken> raw_toks(tok_cap + 2 * kGuard);
		const JsonToken        canary_tok{0xDEADBEEFu, 0xCAFEBABEu, 0x1122334455667788ull, 0x99AABBCCDDEEFF00ull};
		for (auto& t: raw_toks)
			t = canary_tok;

		std::vector<std::uint8_t> raw_pool(pool_cap + 2 * kGuard, 0xA5u);

		std::uint8_t        empty_in = 0;
		const std::uint8_t* in_ptr =
			input.empty() ? &empty_in : reinterpret_cast<const std::uint8_t*>(input.data());

		// Pre-fill info with non-zero garbage to verify complete initialization on entry.
		std::memset(&out.info, 0xCC, sizeof(out.info));
		out.rc = rhn_json_parse(
			in_ptr,
			input.size(),
			raw_toks.data() + kGuard,
			tok_cap,
			raw_pool.data() + kGuard,
			pool_cap,
			max_depth,
			&out.info
		);

		// Verify canaries were never overwritten.
		for (std::size_t i = 0; i < kGuard; ++i)
		{
			EXPECT_EQ(std::memcmp(&raw_toks[i], &canary_tok, sizeof(JsonToken)), 0);
			EXPECT_EQ(std::memcmp(&raw_toks[kGuard + tok_cap + i], &canary_tok, sizeof(JsonToken)), 0);
			EXPECT_EQ(raw_pool[i], 0xA5u);
			EXPECT_EQ(raw_pool[kGuard + pool_cap + i], 0xA5u);
		}
		EXPECT_EQ(out.info.reserved, 0u);

		if (out.rc == RHN_JSON_OK)
		{
			out.tokens.assign(raw_toks.begin() + kGuard, raw_toks.begin() + kGuard + out.info.token_count);
			out.pool.assign(raw_pool.begin() + kGuard, raw_pool.begin() + kGuard + out.info.string_bytes);
		}
		return out;
	}

	TEST(RheniumJsonAbi, StructLayoutAndOutInfoInitializationOnEarlyError)
	{
		// Layout invariants are also verified at compile time in rhenium_json_constants.h.
		EXPECT_EQ(sizeof(JsonToken), 24u);
		EXPECT_EQ(sizeof(JsonParseInfo), 32u);
		EXPECT_EQ(sizeof(JsonWriteInfo), 32u);

		// Early error initializes all out_info fields including reserved = 0.
		const auto empty = RawParse("", 0, 0);
		EXPECT_EQ(empty.rc, RHN_JSON_ERR_UNEXPECTED_EOF);
		EXPECT_EQ(empty.info.token_count, 0u);
		EXPECT_EQ(empty.info.string_bytes, 0u);
		EXPECT_EQ(empty.info.error_offset, 0u);
		EXPECT_EQ(empty.info.max_depth_seen, 0u);
		EXPECT_EQ(empty.info.reserved, 0u);

		// Serializer early error initializes all out_info fields including reserved = 0.
		JsonToken     empty_tok{};
		std::uint8_t  empty_byte = 0;
		JsonWriteInfo winfo{};
		std::memset(&winfo, 0xEE, sizeof(winfo));
		const std::uint32_t wrc =
			rhn_json_serialize(&empty_tok, 0, &empty_byte, 0, &empty_byte, 0, 0, &empty_byte, 0, &winfo);
		EXPECT_EQ(wrc, RHN_JSON_ERR_MALFORMED_TAPE);
		EXPECT_EQ(winfo.bytes_needed, 0u);
		EXPECT_EQ(winfo.bytes_written, 0u);
		EXPECT_EQ(winfo.error_index, 0u);
		EXPECT_EQ(winfo.error_byte, 0u);
		EXPECT_EQ(winfo.reserved, 0u);
	}

	TEST(RheniumJsonRfc8259, ValidPrimitivesContainersAndWhitespaceStrictness)
	{
		EXPECT_TRUE(JsonValue::Parse("null").IsNull());
		EXPECT_EQ(JsonValue::Parse("true").AsBool(), true);
		EXPECT_EQ(JsonValue::Parse("false").AsBool(), false);
		EXPECT_EQ(JsonValue::Parse(" \t\r\n 42 \r\n\t ").AsInt64(), 42);
		EXPECT_EQ(JsonValue::Parse("[]"), JsonValue::Array());
		EXPECT_EQ(JsonValue::Parse("{}"), JsonValue::Object());

		// Strict RFC 8259 whitespace: reject \v, \f, UTF-8 BOM, and trailing raw NUL.
		EXPECT_FALSE(JsonValue::TryParse("\v1").has_value());
		EXPECT_FALSE(JsonValue::TryParse("\f1").has_value());
		EXPECT_FALSE(JsonValue::TryParse("\xEF\xBB\xBF" "1").has_value());
		EXPECT_FALSE(JsonValue::TryParse(std::string_view("1\0", 2)).has_value());
		EXPECT_FALSE(JsonValue::TryParse("").has_value());
		EXPECT_FALSE(JsonValue::TryParse("   \t\r\n ").has_value());

		// Trailing, leading, double commas, missing colons, non-string keys, trailing garbage.
		for (const std::string_view bad: {
				 std::string_view("[1,]"),
				 std::string_view("[,1]"),
				 std::string_view("[1,,2]"),
				 std::string_view("{\"a\":1,}"),
				 std::string_view("{,\"a\":1}"),
				 std::string_view("{\"a\" 1}"),
				 std::string_view("{1:2}"),
				 std::string_view("[1}"),
				 std::string_view("{\"a\":1]"),
				 std::string_view("[1,2"),
				 std::string_view("{\"a\":1"),
				 std::string_view("true false"),
				 std::string_view("truefalse"),
				 std::string_view("tru"),
				 std::string_view("fals"),
				 std::string_view("nul"),
				 std::string_view("123 456"),
			 })
		{
			SCOPED_TRACE(std::string(bad));
			EXPECT_FALSE(JsonValue::TryParse(bad).has_value());
		}
	}

	TEST(RheniumJsonRfc8259, ExactNumbersIntegersBoundariesAndFloats)
	{
		// Exact integer boundaries.
		EXPECT_EQ(JsonValue::Parse("0").AsInt64(), 0);
		EXPECT_EQ(JsonValue::Parse("-0").AsInt64(), 0);
		EXPECT_TRUE(JsonValue::Parse("-0").IsInt64());

		const JsonValue i64_min = JsonValue::Parse("-9223372036854775808");
		EXPECT_TRUE(i64_min.IsInt64());
		EXPECT_FALSE(i64_min.IsUInt64());
		EXPECT_EQ(i64_min.AsInt64(), std::numeric_limits<std::int64_t>::min());
		EXPECT_EQ(i64_min.Dump(), "-9223372036854775808");

		const JsonValue i64_max = JsonValue::Parse("9223372036854775807");
		EXPECT_TRUE(i64_max.IsInt64());
		EXPECT_TRUE(i64_max.IsUInt64());
		EXPECT_EQ(i64_max.AsInt64(), std::numeric_limits<std::int64_t>::max());
		EXPECT_EQ(i64_max.Dump(), "9223372036854775807");

		const JsonValue u64_lo = JsonValue::Parse("9223372036854775808");
		EXPECT_FALSE(u64_lo.IsInt64());
		EXPECT_TRUE(u64_lo.IsUInt64());
		EXPECT_EQ(u64_lo.AsUInt64(), 9223372036854775808ull);
		EXPECT_THROW((void)u64_lo.AsInt64(), JsonError);
		EXPECT_EQ(u64_lo.Dump(), "9223372036854775808");

		const JsonValue u64_max = JsonValue::Parse("18446744073709551615");
		EXPECT_FALSE(u64_max.IsInt64());
		EXPECT_TRUE(u64_max.IsUInt64());
		EXPECT_EQ(u64_max.AsUInt64(), std::numeric_limits<std::uint64_t>::max());
		EXPECT_EQ(u64_max.Dump(), "18446744073709551615");

		// Oversized integers fall back to double (valid RFC 8259 syntax).
		const JsonValue big_pos = JsonValue::Parse("18446744073709551616");
		EXPECT_TRUE(big_pos.IsFloat());
		EXPECT_GT(big_pos.AsDouble(), 1e19);

		const JsonValue big_neg = JsonValue::Parse("-9223372036854775809");
		EXPECT_TRUE(big_neg.IsFloat());
		EXPECT_LT(big_neg.AsDouble(), -9e18);

		// Floating point & negative zero.
		const JsonValue neg_zero = JsonValue::Parse("-0.0");
		EXPECT_TRUE(neg_zero.IsFloat());
		EXPECT_EQ(neg_zero.AsDouble(), 0.0);
		EXPECT_TRUE(std::signbit(neg_zero.AsDouble()));
		EXPECT_EQ(neg_zero.Dump(), "-0.0");

		const JsonValue tiny = JsonValue::Parse("1e-308");
		EXPECT_TRUE(tiny.IsFloat());
		EXPECT_GT(tiny.AsDouble(), 0.0);

		const JsonValue pi = JsonValue::Parse("3.141592653589793");
		EXPECT_TRUE(pi.IsFloat());
		EXPECT_DOUBLE_EQ(pi.AsDouble(), 3.141592653589793);
		EXPECT_DOUBLE_EQ(JsonValue::Parse(pi.Dump()).AsDouble(), 3.141592653589793);

		// NaN / Inf constructed in C++ serialize as JSON null.
		EXPECT_EQ(JsonValue(std::numeric_limits<double>::quiet_NaN()).Dump(), "null");
		EXPECT_EQ(JsonValue(std::numeric_limits<double>::infinity()).Dump(), "null");
		EXPECT_EQ(JsonValue(-std::numeric_limits<double>::infinity()).Dump(), "null");

		// Overflow & invalid RFC 8259 numbers rejected.
		EXPECT_FALSE(JsonValue::TryParse("1e500").has_value());
		EXPECT_FALSE(JsonValue::TryParse("-1e500").has_value());
		for (const std::string_view bad: {
				 std::string_view("00"),
				 std::string_view("01"),
				 std::string_view("-01"),
				 std::string_view("+1"),
				 std::string_view("-"),
				 std::string_view("1."),
				 std::string_view(".5"),
				 std::string_view("1e"),
				 std::string_view("1e+"),
				 std::string_view("1e-"),
				 std::string_view("NaN"),
				 std::string_view("Infinity"),
				 std::string_view("-Infinity"),
				 std::string_view("0x10"),
			 })
		{
			SCOPED_TRACE(std::string(bad));
			EXPECT_FALSE(JsonValue::TryParse(bad).has_value());
		}
	}

	TEST(RheniumJsonUnicode, EscapesSurrogatesEmbeddedNulAndMaximalSubpartFFFD)
	{
		// All 8 simple escapes including \/
		const JsonValue simple = JsonValue::Parse(R"("\"\\\/\b\f\n\r\t")");
		EXPECT_EQ(simple.AsString(), "\"\\/\b\f\n\r\t");
		EXPECT_EQ(simple.Dump(), R"("\"\\/\b\f\n\r\t")");

		// Embedded NUL via \u0000 round-trips cleanly.
		const JsonValue nul = JsonValue::Parse(R"("a\u0000b")");
		EXPECT_EQ(nul.AsString(), std::string("a\0b", 3));
		EXPECT_EQ(nul.Dump(), R"("a\u0000b")");
		EXPECT_EQ(JsonValue::Parse(nul.Dump()).AsString(), std::string("a\0b", 3));

		// Raw DEL (0x7F) accepted verbatim; raw control chars 0x00..0x1F rejected.
		EXPECT_EQ(JsonValue::Parse("\"\x7F\"").AsString(), std::string("\x7F", 1));
		for (int c = 0; c < 0x20; ++c)
		{
			std::string s = "\"";
			s.push_back(static_cast<char>(c));
			s.push_back('"');
			JsonParseResult diag;
			EXPECT_FALSE(JsonValue::TryParse(s, &diag).has_value());
			EXPECT_EQ(diag.error_code, RHN_JSON_ERR_UNESCAPED_CONTROL);
		}

		// Valid UTF-16 surrogate pairs decode identically to raw UTF-8.
		EXPECT_EQ(JsonValue::Parse(R"("\uD83D\uDE00")").AsString(), "😀");
		EXPECT_EQ(JsonValue::Parse(R"("\uD800\uDC00")").AsString(), "\xF0\x90\x80\x80");
		EXPECT_EQ(JsonValue::Parse(R"("\uDBFF\uDFFF")").AsString(), "\xF4\x8F\xBF\xBF");
		EXPECT_EQ(JsonValue::Parse(R"("\u00E9\u4E2D")").AsString(), "é中");

		// Invalid escapes and invalid surrogates rejected.
		for (const std::string_view bad_esc: {
				 std::string_view(R"("\a")"),
				 std::string_view(R"("\x41")"),
				 std::string_view(R"("\u123")"),
				 std::string_view(R"("\u123G")"),
				 std::string_view(R"("\uD83D\uGGGG")"),
			 })
		{
			JsonParseResult diag;
			EXPECT_FALSE(JsonValue::TryParse(bad_esc, &diag).has_value()) << bad_esc;
			EXPECT_EQ(diag.error_code, RHN_JSON_ERR_INVALID_ESCAPE) << bad_esc;
		}
		for (const std::string_view bad_sur: {
				 std::string_view(R"("\uD800")"),
				 std::string_view(R"("\uD800a")"),
				 std::string_view(R"("\uD800\n")"),
				 std::string_view(R"("\uD800\u0041")"),
				 std::string_view(R"("\uDC00")"),
				 std::string_view(R"("\uDC00\uD800")"),
			 })
		{
			JsonParseResult diag;
			EXPECT_FALSE(JsonValue::TryParse(bad_sur, &diag).has_value()) << bad_sur;
			EXPECT_EQ(diag.error_code, RHN_JSON_ERR_INVALID_SURROGATE) << bad_sur;
		}

		// Invalid UTF-8 bytes in input rejected on parse.
		for (const std::string& bad_utf8: {
				 std::string("\"\x80\""),
				 std::string("\"\xC0\xAF\""),
				 std::string("\"\xED\xA0\x80\""),
				 std::string("\"\xF4\x90\x80\x80\""),
				 std::string("\"\xE1\x80\""),
			 })
		{
			JsonParseResult diag;
			EXPECT_FALSE(JsonValue::TryParse(bad_utf8, &diag).has_value());
			EXPECT_EQ(diag.error_code, RHN_JSON_ERR_INVALID_UTF8);
		}

		// Strict vs Unicode 16.0 Chapter 3 D93b maximal-subpart U+FFFD replacement on serialize.
		const std::string fffd = "\xEF\xBF\xBD";
		struct Utf8Case
		{
			std::string raw;
			std::string expected;
			std::size_t err_byte;
		};
		const std::vector<Utf8Case> cases = {
			{std::string("\x80"), "\"" + fffd + "\"", 0},
			{std::string("\xC0\xAF"), "\"" + fffd + fffd + "\"", 0},
			{std::string("\xE1\x80"), "\"" + fffd + "\"", 0},
			{std::string("\xE1\x80" "A"), "\"" + fffd + "A\"", 0},
			{std::string("\xED\xA0\x80"), "\"" + fffd + fffd + fffd + "\"", 0},
			{std::string("\xF0\x90\x80"), "\"" + fffd + "\"", 0},
			{std::string("\xF0\x90\x80" "A"), "\"" + fffd + "A\"", 0},
			{std::string("ok\xFF!"), "\"ok" + fffd + "!\"", 2},
		};
		for (const auto& tc: cases)
		{
			const JsonValue v(tc.raw);
			EXPECT_THROW((void)v.Dump(JsonUtf8Mode::Strict), JsonError);
			EXPECT_EQ(v.DumpReplaceInvalidUtf8(), tc.expected);

			// Verify exact error_index and error_byte from C ABI.
			JsonToken     tok{RHN_JSON_TOK_STRING, RHN_JSON_SRC_POOL, 0, tc.raw.size()};
			std::uint8_t  empty_in = 0;
			std::uint8_t  out_buf[64];
			JsonWriteInfo winfo{};
			const std::uint32_t rc = rhn_json_serialize(
				&tok,
				1,
				&empty_in,
				0,
				reinterpret_cast<const std::uint8_t*>(tc.raw.data()),
				tc.raw.size(),
				RHN_JSON_WRITE_STRICT_UTF8,
				out_buf,
				sizeof(out_buf),
				&winfo
			);
			EXPECT_EQ(rc, RHN_JSON_ERR_INVALID_UTF8);
			EXPECT_EQ(winfo.error_index, 0u);
			EXPECT_EQ(winfo.error_byte, static_cast<std::uint32_t>(tc.err_byte));
		}
	}

	TEST(RheniumJsonDepth, ExactDepth64AcceptedAndDepth65Rejected)
	{
		// 64 nested empty arrays -> accepted (max_depth_seen == 64).
		const std::string arr64 = std::string(64, '[') + std::string(64, ']');
		const auto        r64   = RawParse(arr64, 256, 64);
		EXPECT_EQ(r64.rc, RHN_JSON_OK);
		EXPECT_EQ(r64.info.max_depth_seen, 64u);
		EXPECT_EQ(JsonValue::Parse(arr64).Dump(), arr64);

		// 65 nested empty arrays -> rejected with DEPTH_LIMIT.
		const std::string arr65 = std::string(65, '[') + std::string(65, ']');
		JsonParseResult   diag;
		EXPECT_FALSE(JsonValue::TryParse(arr65, &diag).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_DEPTH_LIMIT);
		EXPECT_EQ(diag.error_offset, 64u);

		// 64 nested objects -> accepted; 65 -> rejected.
		std::string obj64;
		for (int i = 0; i < 63; ++i)
			obj64 += "{\"a\":";
		obj64 += "{}";
		obj64.append(63, '}');
		EXPECT_TRUE(JsonValue::TryParse(obj64).has_value());
		EXPECT_EQ(JsonValue::Parse(obj64).Dump(), obj64);

		std::string obj65 = "{\"x\":" + obj64 + "}";
		EXPECT_FALSE(JsonValue::TryParse(obj65, &diag).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_DEPTH_LIMIT);

		// Custom tighter max_depth limit honored.
		JsonParseLimits lim;
		lim.max_depth = 3;
		EXPECT_TRUE(JsonValue::TryParse("[[[]]]", nullptr, lim).has_value());
		EXPECT_FALSE(JsonValue::TryParse("[[[[]]]]", &diag, lim).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_DEPTH_LIMIT);
	}

	TEST(RheniumJsonTape, DualBufferProvenanceRoundTripAndMalformedTapeRejection)
	{
		// Parsed tape mixes SRC_INPUT ("x", 1.25) and SRC_POOL ("\u0061bc") and must re-serialize
		// directly through rhn_json_serialize without loss!
		const std::string input = R"(["x","\u0061bc",1.25,-42,18446744073709551615,true,false,null,{"\u006b":"v"}])";
		const auto        parsed = RawParse(input, 64, 64);
		ASSERT_EQ(parsed.rc, RHN_JSON_OK);

		// Verify mixed provenance actually occurred.
		bool saw_input_str = false;
		bool saw_pool_str  = false;
		for (const auto& t: parsed.tokens)
		{
			if (t.tag == RHN_JSON_TOK_STRING && t.flags == RHN_JSON_SRC_INPUT)
				saw_input_str = true;
			if (t.tag == RHN_JSON_TOK_STRING && t.flags == RHN_JSON_SRC_POOL)
				saw_pool_str = true;
		}
		EXPECT_TRUE(saw_input_str);
		EXPECT_TRUE(saw_pool_str);

		std::uint8_t  out_buf[256];
		JsonWriteInfo winfo{};
		const std::uint32_t wrc = rhn_json_serialize(
			parsed.tokens.data(),
			parsed.tokens.size(),
			reinterpret_cast<const std::uint8_t*>(input.data()),
			input.size(),
			parsed.pool.data(),
			parsed.pool.size(),
			RHN_JSON_WRITE_STRICT_UTF8,
			out_buf,
			sizeof(out_buf),
			&winfo
		);
		ASSERT_EQ(wrc, RHN_JSON_OK);
		const std::string rendered(reinterpret_cast<const char*>(out_buf), winfo.bytes_written);
		EXPECT_EQ(rendered, R"(["x","abc",1.25,-42,18446744073709551615,true,false,null,{"k":"v"}])");

		// Malformed tape cases must ALL fail with MALFORMED_TAPE / DEPTH_LIMIT.
		auto try_ser = [](const std::vector<JsonToken>& toks,
		                  std::string_view              in_str  = "",
		                  std::string_view              pool    = "",
		                  std::uint32_t                 flags   = 0) -> std::uint32_t
		{
			std::uint8_t  e1 = 0, e2 = 0, out[128];
			JsonWriteInfo wi{};
			return rhn_json_serialize(
				toks.data(),
				toks.size(),
				in_str.empty() ? &e1 : reinterpret_cast<const std::uint8_t*>(in_str.data()),
				in_str.size(),
				pool.empty() ? &e2 : reinterpret_cast<const std::uint8_t*>(pool.data()),
				pool.size(),
				flags,
				out,
				sizeof(out),
				&wi
			);
		};

		// Unknown serializer flag bits.
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_NULL, 0, 0, 0}}, "", "", 2), RHN_JSON_ERR_MALFORMED_TAPE);
		// Unknown tag.
		EXPECT_EQ(try_ser({{99, 0, 0, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		// Non-zero canonical fields.
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_NULL, 1, 0, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_NULL, 0, 1, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_BOOL, 0, 2, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_UINT, 0, 42, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_INT, 0, 0, 1}}), RHN_JSON_ERR_MALFORMED_TAPE);
		// Bad provenance flag.
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_STRING, 2, 0, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		// Out-of-bounds span.
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_STRING, RHN_JSON_SRC_POOL, 0, 5}}, "", "abc"), RHN_JSON_ERR_MALFORMED_TAPE);
		// Trailing root tokens.
		EXPECT_EQ(try_ser({{RHN_JSON_TOK_NULL, 0, 0, 0}, {RHN_JSON_TOK_NULL, 0, 0, 0}}), RHN_JSON_ERR_MALFORMED_TAPE);
		// KEY inside array.
		EXPECT_EQ(
			try_ser({
				{RHN_JSON_TOK_ARRAY_BEGIN, 0, 1, 2},
				{RHN_JSON_TOK_KEY, RHN_JSON_SRC_POOL, 0, 1},
				{RHN_JSON_TOK_ARRAY_END, 0, 0, 0},
			}, "", "a"),
			RHN_JSON_ERR_MALFORMED_TAPE
		);
		// Missing value after KEY.
		EXPECT_EQ(
			try_ser({
				{RHN_JSON_TOK_OBJECT_BEGIN, 0, 1, 2},
				{RHN_JSON_TOK_KEY, RHN_JSON_SRC_POOL, 0, 1},
				{RHN_JSON_TOK_OBJECT_END, 0, 0, 0},
			}, "", "a"),
			RHN_JSON_ERR_MALFORMED_TAPE
		);
		// Wrong BEGIN.a count / wrong BEGIN.b / wrong END.a.
		EXPECT_EQ(
			try_ser({
				{RHN_JSON_TOK_ARRAY_BEGIN, 0, 2, 2},
				{RHN_JSON_TOK_NULL, 0, 0, 0},
				{RHN_JSON_TOK_ARRAY_END, 0, 0, 0},
			}),
			RHN_JSON_ERR_MALFORMED_TAPE
		);
		EXPECT_EQ(
			try_ser({
				{RHN_JSON_TOK_ARRAY_BEGIN, 0, 0, 2},
				{RHN_JSON_TOK_ARRAY_END, 0, 0, 0},
			}),
			RHN_JSON_ERR_MALFORMED_TAPE
		);
		// Float injection attempts MUST be rejected!
		for (const std::string_view evil: {
				 std::string_view("1, \"x\":2"),
				 std::string_view("1\0", 2),
				 std::string_view("NaN"),
				 std::string_view("01"),
				 std::string_view(" 1.0 "),
			 })
		{
			EXPECT_EQ(
				try_ser({{RHN_JSON_TOK_FLOAT, RHN_JSON_SRC_POOL, 0, evil.size()}}, "", evil),
				RHN_JSON_ERR_MALFORMED_TAPE
			);
		}
	}

	TEST(RheniumJsonRetry, ExactSizingEquivalenceDuplicateKeysAndLimits)
	{
		const std::string sample =
			R"({"id":1,"\u0069d":null,"arr":[1,"hello\nworld","\uD83D\uDE00",{"z":true,"a":false}]})";

		// 0-capacity measurement pass returns exact required sizes.
		const auto meas = RawParse(sample, 0, 0);
		ASSERT_EQ(meas.rc, RHN_JSON_ERR_BUF_TOO_SMALL);
		ASSERT_GT(meas.info.token_count, 0u);
		ASSERT_GT(meas.info.string_bytes, 0u);

		// 1-short token buffer and 1-short pool buffer both return BUF_TOO_SMALL with identical sizes.
		const auto short_tok = RawParse(sample, meas.info.token_count - 1, meas.info.string_bytes);
		EXPECT_EQ(short_tok.rc, RHN_JSON_ERR_BUF_TOO_SMALL);
		EXPECT_EQ(short_tok.info.token_count, meas.info.token_count);
		EXPECT_EQ(short_tok.info.string_bytes, meas.info.string_bytes);

		const auto short_pool = RawParse(sample, meas.info.token_count, meas.info.string_bytes - 1);
		EXPECT_EQ(short_pool.rc, RHN_JSON_ERR_BUF_TOO_SMALL);
		EXPECT_EQ(short_pool.info.token_count, meas.info.token_count);
		EXPECT_EQ(short_pool.info.string_bytes, meas.info.string_bytes);

		// Exact capacity succeeds.
		const auto exact = RawParse(sample, meas.info.token_count, meas.info.string_bytes);
		ASSERT_EQ(exact.rc, RHN_JSON_OK);

		// Syntax error AFTER buffer shortage still reports syntax error (never BUF_TOO_SMALL).
		const auto err_after_short = RawParse(R"(["a\nb","c\nd",INVALID])", 1, 1);
		EXPECT_EQ(err_after_short.rc, RHN_JSON_ERR_UNEXPECTED_TOKEN);

		// Duplicate escaped key keeps last value (`null`) and canonicalizes key order.
		const JsonValue parsed = JsonValue::Parse(sample);
		EXPECT_TRUE(parsed["id"].IsNull());
		EXPECT_EQ(
			parsed.Dump(),
			R"({"arr":[1,"hello\nworld","😀",{"a":false,"z":true}],"id":null})"
		);

		// Serializer 0-cap and 1-short-cap return exact bytes_needed.
		std::uint8_t  sentinel = 0;
		JsonWriteInfo wi0{};
		const std::uint32_t w0 = rhn_json_serialize(
			exact.tokens.data(),
			exact.tokens.size(),
			reinterpret_cast<const std::uint8_t*>(sample.data()),
			sample.size(),
			exact.pool.data(),
			exact.pool.size(),
			0,
			&sentinel,
			0,
			&wi0
		);
		ASSERT_EQ(w0, RHN_JSON_ERR_BUF_TOO_SMALL);
		ASSERT_GT(wi0.bytes_needed, 0u);
		std::vector<std::uint8_t> exact_out(wi0.bytes_needed);
		JsonWriteInfo             wi1{};
		const std::uint32_t       w1 = rhn_json_serialize(
            exact.tokens.data(),
            exact.tokens.size(),
            reinterpret_cast<const std::uint8_t*>(sample.data()),
            sample.size(),
            exact.pool.data(),
            exact.pool.size(),
            0,
            exact_out.data(),
            exact_out.size() - 1,
            &wi1
        );
		EXPECT_EQ(w1, RHN_JSON_ERR_BUF_TOO_SMALL);
		EXPECT_EQ(wi1.bytes_needed, wi0.bytes_needed);

		// Memory-amplification caps enforced cleanly in TryParse.
		JsonParseLimits tight;
		tight.max_tokens = 5;
		JsonParseResult diag;
		EXPECT_FALSE(JsonValue::TryParse("[1,2,3,4,5,6]", &diag, tight).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_LIMIT_EXCEEDED);

		JsonParseLimits obj_only;
		obj_only.require_object_root = true;
		EXPECT_FALSE(JsonValue::TryParse("[1,2,3]", &diag, obj_only).has_value());
		EXPECT_TRUE(JsonValue::TryParse("{\"ok\":true}", &diag, obj_only).has_value());

		// Plain unescaped strings must also count against `max_dom_bytes`.
		JsonParseLimits tight_dom;
		tight_dom.max_dom_bytes = 128;
		const std::string plain_256 = "\"" + std::string(256, 'a') + "\"";
		EXPECT_FALSE(JsonValue::TryParse(plain_256, &diag, tight_dom).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_LIMIT_EXCEEDED);

		// Diagnostic offset for malformed `\u` escape must not shift with trailing whitespace.
		JsonParseResult d_plain;
		JsonParseResult d_trail;
		EXPECT_FALSE(JsonValue::TryParse(R"("\u12")", &d_plain).has_value());
		EXPECT_FALSE(JsonValue::TryParse(R"("\u12"   )", &d_trail).has_value());
		EXPECT_EQ(d_plain.error_code, RHN_JSON_ERR_INVALID_ESCAPE);
		EXPECT_EQ(d_trail.error_code, RHN_JSON_ERR_INVALID_ESCAPE);
		EXPECT_EQ(d_plain.error_offset, 1u);
		EXPECT_EQ(d_trail.error_offset, 1u);

		// Narrowing `Get<float>()` rejects overflow & nonzero underflow; self-move & child-into-parent
		// copy/move assignments are aliasing-safe.
		EXPECT_THROW((void)JsonValue(1e100).Get<float>(), JsonError);
		EXPECT_THROW((void)JsonValue(1e-100).Get<float>(), JsonError);
		EXPECT_FLOAT_EQ(JsonValue(0.0).Get<float>(), 0.0f);
		EXPECT_FLOAT_EQ(JsonValue(1.5).Get<float>(), 1.5f);
		JsonValue  self = JsonValue::Array({1, 2, 3});
		JsonValue* alias = &self;
		self = std::move(*alias);
		EXPECT_EQ(self.Dump(), "[1,2,3]");

		JsonValue parent_mv = JsonValue::Array({JsonValue::Array({7, 8})});
		parent_mv = std::move(parent_mv[0]);
		EXPECT_EQ(parent_mv.Dump(), "[7,8]");

		JsonValue parent_cp = JsonValue::Array({JsonValue::Object({{"k", "v"}})});
		parent_cp = parent_cp[0];
		EXPECT_EQ(parent_cp.Dump(), R"({"k":"v"})");

		// Simultaneous tape + IndexedMember + canonical Member budget cap enforced.
		std::string obj200 = "{";
		for (int i = 0; i < 200; ++i)
		{
			if (i > 0)
				obj200.push_back(',');
			obj200 += "\"k" + std::to_string(i) + "\":1";
		}
		obj200.push_back('}');
		JsonParseLimits cap26k;
		cap26k.max_dom_bytes = 26000;
		EXPECT_FALSE(JsonValue::TryParse(obj200, &diag, cap26k).has_value());
		EXPECT_EQ(diag.error_code, RHN_JSON_ERR_LIMIT_EXCEEDED);
	}

	TEST(RheniumJsonFuzz, DeterministicRoundTripAndMutationFuzz)
	{
		std::uint64_t rng = 0x9E3779B97F4A7C15ull;
		auto next = [&]() -> std::uint64_t
		{
			rng ^= rng >> 12;
			rng ^= rng << 25;
			rng ^= rng >> 27;
			return rng * 0x2545F4914F6CDD1Dull;
		};

		auto gen_val = [&](auto& self, int depth) -> JsonValue
		{
			const int kind = static_cast<int>(next() % (depth >= 4 ? 6 : 8));
			switch (kind)
			{
				case 0: return JsonValue(nullptr);
				case 1: return JsonValue((next() & 1u) != 0);
				case 2: return JsonValue(static_cast<std::int64_t>(next()));
				case 3: return JsonValue(next());
				case 4:
				{
					const double d = static_cast<double>(static_cast<std::int32_t>(next())) / 13.0;
					return JsonValue(d);
				}
				case 5:
				{
					const std::size_t len = static_cast<std::size_t>(next() % 16);
					std::string       s;
					s.reserve(len);
					for (std::size_t i = 0; i < len; ++i)
					{
						const int c = static_cast<int>(next() % 10);
						if (c == 0)
							s.push_back('\0');
						else if (c == 1)
							s.push_back('"');
						else if (c == 2)
							s.push_back('\\');
						else if (c == 3)
							s.push_back('\n');
						else if (c == 4)
							s += "😀";
						else if (c == 5)
							s += "é";
						else
							s.push_back(static_cast<char>('a' + (next() % 26)));
					}
					return JsonValue(std::move(s));
				}
				case 6:
				{
					std::vector<JsonValue> arr;
					const std::size_t      n = static_cast<std::size_t>(next() % 5);
					for (std::size_t i = 0; i < n; ++i)
						arr.push_back(self(self, depth + 1));
					return JsonValue::Array(std::move(arr));
				}
				default:
				{
					std::vector<JsonValue::Member> mems;
					const std::size_t              n = static_cast<std::size_t>(next() % 5);
					for (std::size_t i = 0; i < n; ++i)
						mems.push_back(
							{"k" + std::to_string(next() % 8), self(self, depth + 1)}
						);
					return JsonValue::Object(std::move(mems));
				}
			}
		};

		for (int iter = 0; iter < 200; ++iter)
		{
			const JsonValue   orig   = gen_val(gen_val, 0);
			const std::string dumped = orig.Dump();
			const JsonValue   back   = JsonValue::Parse(dumped);
			EXPECT_EQ(back.Dump(), dumped) << "iter=" << iter;

			// Mutate dumped bytes and confirm parser never crashes/UBs.
			std::string mutated = dumped;
			if (!mutated.empty())
			{
				const std::size_t idx = static_cast<std::size_t>(next() % mutated.size());
				mutated[idx]          = static_cast<char>(next() & 0xFFu);
				(void)JsonValue::TryParse(mutated);
				mutated.resize(idx);
				(void)JsonValue::TryParse(mutated);
			}
		}
	}
}  // namespace
