#include "std_core_test_bridge.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <cstring>
#include <limits>
#include <string>
#include <vector>

namespace
{
	const uint8_t* AsBytes(const std::string& s)
	{
		return reinterpret_cast<const uint8_t*>(s.data());
	}

	TEST(StdCoreSpan, SpansAndSliceOps)
	{
		EXPECT_TRUE(t_span_valid(0, 0, 0));
		EXPECT_TRUE(t_span_valid(2, 5, 5));
		EXPECT_FALSE(t_span_valid(6, 5, 10));
		EXPECT_FALSE(t_span_valid(0, 11, 10));
		EXPECT_EQ(t_span_len(3, 10), 7u);
		EXPECT_EQ(t_span_len(4, 4), 0u);

		const std::string a = "hello";
		const std::string b = "hello";
		const std::string c = "hellp";
		const std::string d = "hell";
		EXPECT_TRUE(t_slice_eq(AsBytes(a), a.size(), AsBytes(b), b.size()));
		EXPECT_FALSE(t_slice_eq(AsBytes(a), a.size(), AsBytes(c), c.size()));
		EXPECT_FALSE(t_slice_eq(AsBytes(a), a.size(), AsBytes(d), d.size()));
		EXPECT_TRUE(t_slice_eq(nullptr, 0, nullptr, 0));

		EXPECT_EQ(t_slice_cmp(AsBytes(a), a.size(), AsBytes(b), b.size()), 0);
		EXPECT_EQ(t_slice_cmp(AsBytes(a), a.size(), AsBytes(c), c.size()), -1);
		EXPECT_EQ(t_slice_cmp(AsBytes(c), c.size(), AsBytes(a), a.size()), 1);
		EXPECT_EQ(t_slice_cmp(AsBytes(d), d.size(), AsBytes(a), a.size()), -1);
		EXPECT_EQ(t_slice_cmp(AsBytes(a), a.size(), AsBytes(d), d.size()), 1);

		// Unsigned byte ordering: 0x80 > 0x7F.
		const uint8_t lo[] = {0x7F};
		const uint8_t hi[] = {0x80};
		EXPECT_EQ(t_slice_cmp(lo, 1, hi, 1), -1);
		EXPECT_EQ(t_slice_cmp(hi, 1, lo, 1), 1);

		uint8_t dst[4] = {0xFF, 0xFF, 0xFF, 0xFF};
		EXPECT_EQ(t_slice_copy(dst, 4, AsBytes(a), a.size()), 4u);
		EXPECT_EQ(std::memcmp(dst, "hell", 4), 0);

		uint8_t dst2[8] = {};
		t_slice_fill(dst2, 8, 0x5A);
		for (uint8_t v : dst2)
			EXPECT_EQ(v, 0x5A);
		EXPECT_EQ(t_slice_copy(dst2, 8, AsBytes(d), d.size()), 4u);
		EXPECT_EQ(std::memcmp(dst2, "hell", 4), 0);
		EXPECT_EQ(dst2[4], 0x5A);

		EXPECT_TRUE(t_slice_starts_with(AsBytes(a), a.size(), AsBytes(d), d.size()));
		EXPECT_FALSE(t_slice_starts_with(AsBytes(d), d.size(), AsBytes(a), a.size()));
		EXPECT_TRUE(t_slice_starts_with(AsBytes(a), a.size(), nullptr, 0));

		const std::string suf = "llo";
		EXPECT_TRUE(t_slice_ends_with(AsBytes(a), a.size(), AsBytes(suf), suf.size()));
		EXPECT_FALSE(t_slice_ends_with(AsBytes(d), d.size(), AsBytes(suf), suf.size()));
		EXPECT_TRUE(t_slice_ends_with(AsBytes(a), a.size(), nullptr, 0));

		const std::string lines = "a/b/c\ndef";
		EXPECT_EQ(t_slice_find_byte(AsBytes(lines), lines.size(), 0, '/'), 1u);
		EXPECT_EQ(t_slice_find_byte(AsBytes(lines), lines.size(), 2, '/'), 3u);
		EXPECT_EQ(t_slice_find_byte(AsBytes(lines), lines.size(), 4, '/'), lines.size());
		EXPECT_EQ(t_slice_rfind_byte(AsBytes(lines), lines.size(), '/'), 3u);
		EXPECT_EQ(t_slice_rfind_byte(AsBytes(lines), lines.size(), 'a'), 0u);
		EXPECT_EQ(t_slice_rfind_byte(AsBytes(lines), lines.size(), 'z'), lines.size());
		EXPECT_EQ(t_slice_find_eol(AsBytes(lines), lines.size(), 0), 5u);
		EXPECT_EQ(t_slice_find_eol(AsBytes(lines), lines.size(), 6), lines.size());
	}

	TEST(StdCoreSpan, ConstantTimeEq)
	{
		const uint8_t tag1[16] = {
			0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
			0x88, 0x99, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF,
		};
		uint8_t tag2[16];
		std::memcpy(tag2, tag1, 16);

		EXPECT_TRUE(t_ct_eq(tag1, 16, tag2, 16));
		EXPECT_TRUE(t_ct_eq(nullptr, 0, nullptr, 0));
		EXPECT_FALSE(t_ct_eq(tag1, 16, tag2, 15));

		for (size_t i = 0; i < 16; ++i)
		{
			tag2[i] ^= 0x01;
			EXPECT_FALSE(t_ct_eq(tag1, 16, tag2, 16)) << "flipped byte " << i;
			tag2[i] ^= 0x01;
		}
		EXPECT_TRUE(t_ct_eq(tag1, 16, tag2, 16));
	}

	TEST(StdCoreBuf, EndianRoundTripAndAtomicStickyOverflow)
	{
		uint8_t           storage[64] = {};
		const std::string tag         = "RHN!";
		size_t            written     = 0;
		EXPECT_TRUE(t_buf_roundtrip(
			storage,
			sizeof(storage),
			0xAB,
			0x1234,
			0x5678,
			0x9ABCDEF0u,
			0x13579BDFu,
			0x0123456789ABCDEFULL,
			0xFEDCBA9876543210ULL,
			AsBytes(tag),
			tag.size(),
			&written
		));
		EXPECT_EQ(written, 1u + 2u + 2u + 4u + 4u + 8u + 8u + 4u);
		// Verify exact little-endian and big-endian wire bytes:
		EXPECT_EQ(storage[0], 0xAB);
		EXPECT_EQ(storage[1], 0x34);
		EXPECT_EQ(storage[2], 0x12);
		EXPECT_EQ(storage[3], 0x56);
		EXPECT_EQ(storage[4], 0x78);

		// Atomic sticky overflow: 3-byte dst gets 0xAA, fails 4-byte write (must NOT touch dst[1..2]),
		// then sticky-rejects a subsequent 1-byte write!
		uint8_t tiny[3]  = {0x55, 0x66, 0x77};
		size_t  pos      = 99;
		bool    overflow = false;
		EXPECT_TRUE(t_buf_atomic_sticky_overflow(tiny, 3, &pos, &overflow));
		EXPECT_TRUE(overflow);
		EXPECT_EQ(pos, 1u);
		EXPECT_EQ(tiny[0], 0xAA);
		EXPECT_EQ(tiny[1], 0x66);
		EXPECT_EQ(tiny[2], 0x77);
	}

	TEST(StdCoreFmt, FormatAndParseBoundaries)
	{
		auto fmt_u64 = [](uint64_t v, size_t cap) -> std::pair<bool, std::string>
		{
			std::vector<uint8_t> buf(cap, 0xEE);
			size_t               n  = 0;
			bool                 ok = t_fmt_u64_dec(v, buf.data(), buf.size(), &n);
			return {ok, std::string(reinterpret_cast<char*>(buf.data()), n)};
		};
		auto fmt_i64 = [](int64_t v, size_t cap) -> std::pair<bool, std::string>
		{
			std::vector<uint8_t> buf(cap, 0xEE);
			size_t               n  = 0;
			bool                 ok = t_fmt_i64_dec(v, buf.data(), buf.size(), &n);
			return {ok, std::string(reinterpret_cast<char*>(buf.data()), n)};
		};

		EXPECT_EQ(fmt_u64(0, 32), (std::pair<bool, std::string>{true, "0"}));
		EXPECT_EQ(
			fmt_u64(std::numeric_limits<uint64_t>::max(), 20),
			(std::pair<bool, std::string>{true, "18446744073709551615"})
		);
		// Exact 1-byte short overflow must be atomic (n == 0).
		EXPECT_EQ(
			fmt_u64(std::numeric_limits<uint64_t>::max(), 19),
			(std::pair<bool, std::string>{false, ""})
		);

		EXPECT_EQ(fmt_i64(0, 32), (std::pair<bool, std::string>{true, "0"}));
		EXPECT_EQ(fmt_i64(-1, 32), (std::pair<bool, std::string>{true, "-1"}));
		EXPECT_EQ(
			fmt_i64(std::numeric_limits<int64_t>::max(), 19),
			(std::pair<bool, std::string>{true, "9223372036854775807"})
		);
		EXPECT_EQ(
			fmt_i64(std::numeric_limits<int64_t>::min(), 20),
			(std::pair<bool, std::string>{true, "-9223372036854775808"})
		);
		EXPECT_EQ(
			fmt_i64(std::numeric_limits<int64_t>::min(), 19),
			(std::pair<bool, std::string>{false, ""})
		);

		uint8_t hex_buf[32] = {};
		size_t  hlen        = 0;
		EXPECT_TRUE(t_fmt_u64_hex(0x0deadbeefULL, false, hex_buf, sizeof(hex_buf), &hlen));
		EXPECT_EQ(std::string(reinterpret_cast<char*>(hex_buf), hlen), "deadbeef");
		EXPECT_TRUE(t_fmt_u64_hex(0x0deadbeefULL, true, hex_buf, sizeof(hex_buf), &hlen));
		EXPECT_EQ(std::string(reinterpret_cast<char*>(hex_buf), hlen), "DEADBEEF");
		EXPECT_TRUE(t_fmt_u64_hex_padded(0x2A, 4, false, hex_buf, sizeof(hex_buf), &hlen));
		EXPECT_EQ(std::string(reinterpret_cast<char*>(hex_buf), hlen), "002a");
		EXPECT_TRUE(t_fmt_u64_hex_padded(0x12345, 2, true, hex_buf, sizeof(hex_buf), &hlen));
		EXPECT_EQ(std::string(reinterpret_cast<char*>(hex_buf), hlen), "12345");
		// Padded overflow must leave dst untouched!
		std::memset(hex_buf, 0xCC, 4);
		EXPECT_FALSE(t_fmt_u64_hex_padded(0x2A, 5, false, hex_buf, 4, &hlen));
		EXPECT_EQ(hlen, 0u);
		EXPECT_EQ(hex_buf[0], 0xCC);

		// Strict parsers
		uint64_t uval = 0;
		EXPECT_EQ(t_parse_u64(nullptr, 0, &uval), 1);  // empty
		const std::string umax_s = "18446744073709551615";
		EXPECT_EQ(t_parse_u64(AsBytes(umax_s), umax_s.size(), &uval), 0);
		EXPECT_EQ(uval, std::numeric_limits<uint64_t>::max());
		const std::string uov_s = "18446744073709551616";
		EXPECT_EQ(t_parse_u64(AsBytes(uov_s), uov_s.size(), &uval), 3);  // overflow
		const std::string bad_sign = "+1";
		EXPECT_EQ(t_parse_u64(AsBytes(bad_sign), bad_sign.size(), &uval), 2);  // invalid_char

		int64_t ival = 0;
		EXPECT_EQ(t_parse_i64(nullptr, 0, &ival), 1);  // empty
		const std::string neg_zero = "-0";
		EXPECT_EQ(t_parse_i64(AsBytes(neg_zero), neg_zero.size(), &ival), 0);
		EXPECT_EQ(ival, 0);
		const std::string imin_s = "-9223372036854775808";
		EXPECT_EQ(t_parse_i64(AsBytes(imin_s), imin_s.size(), &ival), 0);
		EXPECT_EQ(ival, std::numeric_limits<int64_t>::min());
		const std::string imin_ov = "-9223372036854775809";
		EXPECT_EQ(t_parse_i64(AsBytes(imin_ov), imin_ov.size(), &ival), 3);
		const std::string imax_s = "9223372036854775807";
		EXPECT_EQ(t_parse_i64(AsBytes(imax_s), imax_s.size(), &ival), 0);
		EXPECT_EQ(ival, std::numeric_limits<int64_t>::max());
		const std::string imax_ov = "9223372036854775808";
		EXPECT_EQ(t_parse_i64(AsBytes(imax_ov), imax_ov.size(), &ival), 3);
		const std::string bare_minus = "-";
		EXPECT_EQ(t_parse_i64(AsBytes(bare_minus), bare_minus.size(), &ival), 2);
		EXPECT_EQ(t_parse_i64(AsBytes(bad_sign), bad_sign.size(), &ival), 2);

		const std::string hex_max = "FfFfFfFfFfFfFfFf";
		EXPECT_EQ(t_parse_u64_hex(AsBytes(hex_max), hex_max.size(), &uval), 0);
		EXPECT_EQ(uval, std::numeric_limits<uint64_t>::max());
		const std::string hex_ov = "10000000000000000";
		EXPECT_EQ(t_parse_u64_hex(AsBytes(hex_ov), hex_ov.size(), &uval), 3);
		const std::string hex_pfx = "0x10";
		EXPECT_EQ(t_parse_u64_hex(AsBytes(hex_pfx), hex_pfx.size(), &uval), 2);
		EXPECT_EQ(t_parse_u64_hex(nullptr, 0, &uval), 1);
	}

	TEST(StdCoreAscii, ExhaustiveByteClassificationAndTrim)
	{
		for (int i = 0; i < 256; ++i)
		{
			const uint8_t  c        = static_cast<uint8_t>(i);
			const uint32_t f        = t_ascii_flags(c);
			const bool     exp_dig  = (c >= '0' && c <= '9');
			const bool     exp_hex  = exp_dig || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
			const bool     exp_up   = (c >= 'A' && c <= 'Z');
			const bool     exp_lo   = (c >= 'a' && c <= 'z');
			const bool     exp_al   = exp_up || exp_lo;
			const bool     exp_aln  = exp_al || exp_dig;
			const bool     exp_sp   = (c == ' ' || (c >= 9 && c <= 13));
			const bool     exp_hsp  = (c == ' ' || c == '\t');
			EXPECT_EQ((f & 1u) != 0, exp_dig) << "byte " << i;
			EXPECT_EQ((f & 2u) != 0, exp_hex) << "byte " << i;
			EXPECT_EQ((f & 4u) != 0, exp_al) << "byte " << i;
			EXPECT_EQ((f & 8u) != 0, exp_up) << "byte " << i;
			EXPECT_EQ((f & 16u) != 0, exp_lo) << "byte " << i;
			EXPECT_EQ((f & 32u) != 0, exp_aln) << "byte " << i;
			EXPECT_EQ((f & 64u) != 0, exp_sp) << "byte " << i;
			EXPECT_EQ((f & 128u) != 0, exp_hsp) << "byte " << i;
			EXPECT_EQ(t_ascii_to_lower(c), exp_up ? static_cast<uint8_t>(c + 32) : c);
			EXPECT_EQ(t_ascii_to_upper(c), exp_lo ? static_cast<uint8_t>(c - 32) : c);
		}

		const std::string s1 = "Rhenium-0.2";
		const std::string s2 = "rHeNiUm-0.2";
		const std::string s3 = "Rhenium-0.3";
		EXPECT_TRUE(t_ascii_eq_ignore_case(AsBytes(s1), s1.size(), AsBytes(s2), s2.size()));
		EXPECT_FALSE(t_ascii_eq_ignore_case(AsBytes(s1), s1.size(), AsBytes(s3), s3.size()));

		const std::string ws = " \t\n\v\f\rabc\r\n\t ";
		size_t            lo = 0, hi = 0;
		t_ascii_trim_range(AsBytes(ws), ws.size(), 0, ws.size(), &lo, &hi);
		EXPECT_EQ(ws.substr(lo, hi - lo), "abc");

		const std::string only_ws = " \t\r\n";
		t_ascii_trim_range(AsBytes(only_ws), only_ws.size(), 0, only_ws.size(), &lo, &hi);
		EXPECT_EQ(lo, hi);
	}

	TEST(StdCoreUtf8, ExhaustiveRfc3629ScalarValuesAndRejects)
	{
		// Exhaustively verify all 1,112,064 valid Unicode scalar values + all 2,048 surrogates
		// + out-of-range values up to 0x11FFFF.
		uint8_t buf[4] = {};
		for (uint32_t cp = 0; cp <= 0x11FFFFu; ++cp)
		{
			size_t len = 0;
			if (cp < 0x80u)
			{
				buf[0] = static_cast<uint8_t>(cp);
				len    = 1;
			}
			else if (cp < 0x800u)
			{
				buf[0] = static_cast<uint8_t>(0xC0u | (cp >> 6));
				buf[1] = static_cast<uint8_t>(0x80u | (cp & 0x3Fu));
				len    = 2;
			}
			else if (cp < 0x10000u)
			{
				buf[0] = static_cast<uint8_t>(0xE0u | (cp >> 12));
				buf[1] = static_cast<uint8_t>(0x80u | ((cp >> 6) & 0x3Fu));
				buf[2] = static_cast<uint8_t>(0x80u | (cp & 0x3Fu));
				len    = 3;
			}
			else
			{
				buf[0] = static_cast<uint8_t>(0xF0u | (cp >> 18));
				buf[1] = static_cast<uint8_t>(0x80u | ((cp >> 12) & 0x3Fu));
				buf[2] = static_cast<uint8_t>(0x80u | ((cp >> 6) & 0x3Fu));
				buf[3] = static_cast<uint8_t>(0x80u | (cp & 0x3Fu));
				len    = 4;
			}
			const bool valid = cp <= 0x10FFFFu && (cp < 0xD800u || cp > 0xDFFFu);
			ASSERT_EQ(t_utf8_validate(buf, len), valid) << "cp=0x" << std::hex << cp;
			uint32_t decoded = 999;
			size_t   next    = 999;
			ASSERT_EQ(t_utf8_next(buf, len, 0, &decoded, &next), valid);
			if (valid)
			{
				ASSERT_EQ(decoded, cp);
				ASSERT_EQ(next, len);
				if (len > 1)
				{
					ASSERT_FALSE(t_utf8_validate(buf, len - 1));
				}
			}
			else
			{
				ASSERT_EQ(decoded, 0u);
				ASSERT_EQ(next, 0u);
			}
		}

		// Overlong encodings, stray continuations, and invalid lead bytes.
		const std::vector<std::vector<uint8_t>> bad_cases = {
			{0x80},
			{0xBF},
			{0xC0, 0x80},
			{0xC1, 0xBF},
			{0xE0, 0x80, 0x80},
			{0xE0, 0x9F, 0xBF},
			{0xED, 0xA0, 0x80},
			{0xED, 0xBF, 0xBF},
			{0xF0, 0x80, 0x80, 0x80},
			{0xF0, 0x8F, 0xBF, 0xBF},
			{0xF4, 0x90, 0x80, 0x80},
			{0xF5, 0x80, 0x80, 0x80},
			{0xFE},
			{0xFF},
		};
		for (const auto& seq : bad_cases)
			EXPECT_FALSE(t_utf8_validate(seq.data(), seq.size()));

		EXPECT_TRUE(t_utf8_validate(nullptr, 0));
		uint32_t cp   = 123;
		size_t   next = 123;
		EXPECT_FALSE(t_utf8_next(nullptr, 0, 0, &cp, &next));
		EXPECT_EQ(cp, 0u);
		EXPECT_EQ(next, 0u);
	}

	TEST(StdCoreMath, BoundsAlignCheckedAndSaturating)
	{
		EXPECT_EQ(t_min_u32(3, 9), 3u);
		EXPECT_EQ(t_max_u32(3, 9), 9u);
		EXPECT_EQ(t_clamp_u32(1, 3, 9), 3u);
		EXPECT_EQ(t_clamp_u32(12, 3, 9), 9u);
		EXPECT_EQ(t_clamp_u32(5, 3, 9), 5u);

		EXPECT_EQ(t_min_i64(std::numeric_limits<int64_t>::min(), 0), std::numeric_limits<int64_t>::min());
		EXPECT_EQ(t_max_i64(std::numeric_limits<int64_t>::min(), 0), 0);
		EXPECT_EQ(t_clamp_i64(-100, -10, 10), -10);
		EXPECT_EQ(t_clamp_i64(100, -10, 10), 10);

		size_t aligned = 99;
		EXPECT_FALSE(t_align_up_usize(10, 0, &aligned));
		EXPECT_EQ(aligned, 0u);
		EXPECT_FALSE(t_align_up_usize(10, 3, &aligned));
		EXPECT_EQ(aligned, 0u);
		EXPECT_FALSE(t_align_up_usize(10, 6, &aligned));
		EXPECT_TRUE(t_align_up_usize(0, 16, &aligned));
		EXPECT_EQ(aligned, 0u);
		EXPECT_TRUE(t_align_up_usize(1, 16, &aligned));
		EXPECT_EQ(aligned, 16u);
		EXPECT_TRUE(t_align_up_usize(16, 16, &aligned));
		EXPECT_EQ(aligned, 16u);
		EXPECT_FALSE(t_align_up_usize(std::numeric_limits<size_t>::max(), 16, &aligned));
		EXPECT_EQ(aligned, 0u);

		uint64_t uout = 0;
		EXPECT_TRUE(t_checked_add_u64(10, 20, &uout));
		EXPECT_EQ(uout, 30u);
		EXPECT_FALSE(t_checked_add_u64(std::numeric_limits<uint64_t>::max(), 1, &uout));
		EXPECT_EQ(uout, 0u);
		EXPECT_FALSE(t_checked_sub_u64(5, 6, &uout));
		EXPECT_EQ(uout, 0u);
		EXPECT_TRUE(t_checked_mul_u64(0, std::numeric_limits<uint64_t>::max(), &uout));
		EXPECT_EQ(uout, 0u);
		EXPECT_FALSE(t_checked_mul_u64(std::numeric_limits<uint64_t>::max(), 2, &uout));
		EXPECT_EQ(uout, 0u);

		size_t szout = 0;
		EXPECT_FALSE(t_checked_mul_usize(std::numeric_limits<size_t>::max(), 2, &szout));
		EXPECT_EQ(szout, 0u);
		EXPECT_TRUE(t_checked_mul_usize(1024, 4096, &szout));
		EXPECT_EQ(szout, 4194304u);

		int64_t iout = 0;
		EXPECT_FALSE(t_checked_add_i64(std::numeric_limits<int64_t>::max(), 1, &iout));
		EXPECT_FALSE(t_checked_add_i64(std::numeric_limits<int64_t>::min(), -1, &iout));
		EXPECT_TRUE(t_checked_add_i64(std::numeric_limits<int64_t>::min(), 1, &iout));
		EXPECT_EQ(iout, std::numeric_limits<int64_t>::min() + 1);
		EXPECT_FALSE(t_checked_sub_i64(std::numeric_limits<int64_t>::min(), 1, &iout));
		EXPECT_FALSE(t_checked_sub_i64(std::numeric_limits<int64_t>::max(), -1, &iout));
		EXPECT_FALSE(t_checked_mul_i64(std::numeric_limits<int64_t>::min(), -1, &iout));
		EXPECT_TRUE(t_checked_mul_i64(std::numeric_limits<int64_t>::min(), 1, &iout));
		EXPECT_EQ(iout, std::numeric_limits<int64_t>::min());
		EXPECT_TRUE(t_checked_mul_i64(-1000000000LL, 1000000000LL, &iout));
		EXPECT_EQ(iout, -1000000000000000000LL);
		EXPECT_FALSE(t_checked_mul_i64(10000000000LL, 10000000000LL, &iout));

		EXPECT_EQ(t_saturating_add_u64(std::numeric_limits<uint64_t>::max() - 5, 10), std::numeric_limits<uint64_t>::max());
		EXPECT_EQ(t_saturating_sub_u64(5, 10), 0u);
		EXPECT_EQ(t_saturating_add_usize(std::numeric_limits<size_t>::max() - 1, 5), std::numeric_limits<size_t>::max());
		EXPECT_EQ(t_saturating_sub_usize(3, 9), 0u);
	}
}  // namespace
