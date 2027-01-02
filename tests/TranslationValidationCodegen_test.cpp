#include "Compiler.h"
#include "CompilerCLI.h"
#include "TranslationValidator.h"

#include <gtest/gtest.h>

#include <sys/wait.h>
#include <unistd.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using namespace Rhenium;

	class TempDir
	{
	public:
		TempDir()
		{
			std::string tpl = "/tmp/rhenium-tv-XXXXXX";
			char*       dir = mkdtemp(tpl.data());
			EXPECT_NE(dir, nullptr);
			if (dir)
				m_path = dir;
		}
		~TempDir()
		{
			if (!m_path.empty())
			{
				std::error_code ec;
				fs::remove_all(m_path, ec);
			}
		}
		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	std::string ReadFile(const fs::path& p)
	{
		std::ifstream ifs(p, std::ios::binary);
		std::ostringstream oss;
		oss << ifs.rdbuf();
		return oss.str();
	}

	int RunCmd(const std::string& cmd)
	{
		const int status = std::system(cmd.c_str());
		if (status == -1 || !WIFEXITED(status))
			return -1;
		return WEXITSTATUS(status);
	}

	TEST(RheniumTranslationValidationCodegen, EndToEndO2ValidatesRealRheniumFunctions)
	{
		const std::string source = R"rhn(module tv.e2e;

export c i64 guarded_div(i64 a, i64 b)
requires b != 0
requires a != i64.min || b != -1
{
    return a / b;
}

export c i32 clamped_add(i32 a, i32 b)
requires a >= -1000 && a <= 1000
requires b >= -1000 && b <= 1000
{
    const i32 s = a + b;
    if (s > 500) { return 500; }
    if (s < -500) { return -500; }
    return s;
}

export c u32 wrap_mix(u32 a, u32 b) {
    wrapping {
        return (a + b) ^ (a >> 3);
    }
}

export c u32 sum_to(u32 n)
requires n <= 100
{
    u32 acc = 0;
    for (u32 i = 0; i < n; i++)
    invariant i <= n
    invariant acc <= i * 100
    {
        acc += i;
    }
    return acc;
}

export c i32 fallible_buf(usize n)
requires n <= 128
{
    u8[n] buf else {
        return -1;
    };
    if (n > 0) {
        buf[0] = 42;
        return i32(buf[0]);
    }
    return 0;
}
)rhn";

		CompileOptions opts;
		opts.input_name         = "tv_e2e.rhn";
		opts.optimize           = true;
		opts.link               = false;
		opts.verify_translation = true;

		const CompileResult res = Compiler().Compile(source, opts);
		for (const Diagnostic& d: res.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error) << d.message << " | " << d.detail;
		ASSERT_TRUE(res.translation_validation.has_value());
		EXPECT_TRUE(res.translation_validation->ok);
		EXPECT_EQ(res.translation_validation->functions_checked, 5u);
		EXPECT_GE(res.translation_validation->formally_verified, 3u);
		EXPECT_GE(res.translation_validation->differentially_verified, 1u);
		EXPECT_GE(res.translation_validation->structurally_verified, 1u);
	}

	TEST(RheniumTranslationValidationCodegen, CliVerifyTranslationFlagCompilesAndRunsExecutable)
	{
		TempDir        temp;
		const fs::path src = temp.Path() / "cli_tv.rhn";
		const fs::path bin = temp.Path() / "cli_tv";
		{
			std::ofstream ofs(src);
			ofs << R"rhn(module tv.cli;

export c i32 clamp_sum(i32 a, i32 b)
requires a >= -100 && a <= 100
requires b >= -100 && b <= 100
{
    const i32 s = a + b;
    if (s > 50) { return 50; }
    if (s < -50) { return -50; }
    return s;
}

i32 main() {
    if (clamp_sum(40, 40) != 50) { return 1; }
    if (clamp_sum(-40, -40) != -50) { return 2; }
    if (clamp_sum(12, -5) != 7) { return 3; }
    return 0;
}
)rhn";
		}

		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"-O2", "--verify-translation", "-o", bin.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_EQ(RunCmd(bin.string()), 0);
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{
						"-O2",
						"--translation-validator=builtin",
						"-o",
						bin.string(),
						src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI({"--translation-validator=bogus", src.string()}, in, out, err),
				2
			);
		}
	}

	TEST(RheniumTranslationValidationCodegen, ValidatesRepositoryExamplesEndToEndAtO2)
	{
		const std::vector<std::string> examples = {
			"examples/gcd.rhn",
			"examples/parse_decimal.rhn",
			"examples/crc32.rhn",
			"examples/utf8_validate.rhn",
			"examples/base64_codec.rhn",
			"examples/gregorian_to_julian_day.rhn",
		};

		for (const std::string& rel: examples)
		{
			SCOPED_TRACE(rel);
			const fs::path p = rel;
			ASSERT_TRUE(fs::exists(p)) << "missing staged example resource: " << rel;
			CompileOptions opts;
			opts.input_name         = rel;
			opts.optimize           = true;
			opts.link               = false;
			opts.verify_translation = true;

			const CompileResult res = Compiler().Compile(ReadFile(p), opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< rel << ": " << d.message << " | " << d.detail;
			ASSERT_TRUE(res.translation_validation.has_value());
			EXPECT_TRUE(res.translation_validation->ok);
			EXPECT_GT(res.translation_validation->functions_checked, 0u);
		}
	}

	TEST(RheniumTranslationValidationCodegen, ValidatesBranchHintsNounrollColdNoinlineTargetHasAndSimdMismatch32)
	{
		const std::string src = R"rhn(
module tv.accel;

cold u32 slow_err(u32 x)
requires x <= 1000
{
    return x + 1;
}

noinline u32 cmp32_loop(const u8[] a, const u8[] b)
requires a.len >= 32
requires b.len >= 32
requires a.len <= 10000
requires b.len <= 10000
ensures result <= 32
{
    usize i = 0;
    nounroll while (i + 32 <= a.len && i + 32 <= b.len)
    invariant i <= a.len
    invariant i <= b.len
    {
        const u32 m = simd_mismatch_u8x32(a, i, b, i);
        if (likely(m < 32)) {
            return m;
        }
        i += 32;
    }
    return 0;
}

target_feature("avx2") u32 avx2_add(u32 x)
requires x <= 1000
{
    return x + 2;
}

pub u32 scalar_branch_hint_formal(u32 x)
requires x <= 1000
{
    if (likely(x < 500)) {
        return x + 1;
    }
    return x + 2;
}

pub export c u32 dispatch_all(const u8[] a, const u8[] b, u32 x)
requires a.len >= 32
requires b.len >= 32
requires a.len <= 10000
requires b.len <= 10000
requires x <= 1000
{
    if (unlikely(x > 900 || x == 0)) {
        return slow_err(x);
    }
    if (target_has("avx2")) {
        return avx2_add(x) + cmp32_loop(a, b);
    }
    return scalar_branch_hint_formal(x) + cmp32_loop(a, b);
}

pub export c usize tail_cursor_tv(noalias const u8[] src, noalias u8[] dst)
requires dst.len >= src.len
{
    const u8[] sp = src;
    u8[] dp = dst;
    usize done = 0;
    while (likely(sp.len >= 16 && dp.len >= 16))
    invariant done <= src.len
    decreases src.len - done
    {
        dp[0] = sp[0];
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
        if (src.len - done >= 1) {
            done = done + 1;
        } else {
            break;
        }
    }
    return sp.len <= src.len ? src.len - sp.len : src.len;
}
)rhn";

		for (const char* cpu: {"x86-64", "x86-64-v3"})
		{
			SCOPED_TRACE(cpu);
			CompileOptions opts;
			opts.input_name                 = "tv_accel.rhn";
			opts.optimize                   = true;
			opts.opt_level                  = OptLevel::O3;
			opts.link                       = false;
			opts.target_triple              = "x86_64-unknown-linux-gnu";
			opts.cpu                        = cpu;
			opts.verify_translation         = true;
			opts.proof_options.strict_kernel = true;

			const CompileResult res = Compiler().Compile(src, opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< cpu << ": " << d.message << " | " << d.detail;
			ASSERT_TRUE(res.translation_validation.has_value());
			EXPECT_TRUE(res.translation_validation->ok);
			EXPECT_GE(res.translation_validation->functions_checked, 2u);
		}

		// Also verify `--require-formal-tv` on pure scalar function with `!prof` branch weights
		// and `target_has` dead-arm elision.
		{
			const std::string formal_src = R"rhn(
module tv.formal_hints;

pub u32 formal_hinted(u32 x)
requires x <= 1000
{
    if (likely(x < 500)) {
        return target_has("avx2") ? (x + 1) : (x + 2);
    }
    return x + 3;
}
)rhn";
			for (const char* cpu: {"x86-64", "x86-64-v3"})
			{
				CompileOptions opts;
				opts.input_name                           = "tv_formal_hints.rhn";
				opts.optimize                             = true;
				opts.opt_level                            = OptLevel::O3;
				opts.link                                 = false;
				opts.target_triple                        = "x86_64-unknown-linux-gnu";
				opts.cpu                                  = cpu;
				opts.verify_translation                   = true;
				opts.translation_validation.require_formal = true;

				const CompileResult res = Compiler().Compile(formal_src, opts);
				for (const Diagnostic& d: res.diagnostics)
					EXPECT_NE(d.severity, DiagnosticSeverity::Error)
						<< cpu << ": " << d.message << " | " << d.detail;
				ASSERT_TRUE(res.translation_validation.has_value());
				EXPECT_TRUE(res.translation_validation->ok);
				EXPECT_EQ(res.translation_validation->structurally_verified, 0u);
			}
		}
	}

	TEST(RheniumTranslationValidationCodegen, ValidatesWave2BzhiNoAliasPreserveMostAndIndexCursorEndToEnd)
	{
		const std::string src = R"rhn(
module tv.wave2;

cold noinline u32 cold_fallback(u32 x)
requires x <= 1000
{
    return x + 19;
}

inline void copy_window(u8[] dst, usize out0, usize dist, usize n)
requires dst.len <= 1048576
requires out0 <= dst.len
requires dist >= 1 && dist <= out0
requires n <= 32 && out0 + n <= dst.len
modifies dst
{
    const usize src0 = out0 - dist;
    usize k = 0;
    nounroll while (k < n)
    invariant k <= n
    decreases n - k
    {
        dst[out0 + k] = dst[src0 + k];
        k += 1;
    }
}

pub export c u32 wave2_pipeline(
    noalias const u32[] src,
    noalias u32[] dst32,
    noalias u8[] dst,
    u32 x,
    u32 n_bits,
    out u64 pair_out
)
requires src.len >= 4 && dst32.len >= 4
requires dst.len >= 128 && dst.len <= 1048576
requires x <= 500
modifies dst32, dst, pair_out
{
    u32 acc = 0;
    if (unlikely(x == 499u32)) {
        acc = cold_fallback(x);
    }
    const usize o = 0;
    const u64 p = u64(src[o]) | (u64(src[o + 1]) << 32u64);
    dst32[o] = u32(p & 0xffffffffu64);
    dst32[o + 1] = u32(p >> 32u64);
    pair_out = p;

    const u32 masked = bzhi32(x, n_bits) + bzhi32(x, n_bits & 15u32);
    const u64 masked64 = bzhi64(u64(x), u64(n_bits));

    dst[0] = 7u8;
    dst[1] = 8u8;
    usize cur = 2;
    usize lim = dst.len - 40;
    if (lim > 512) {
        lim = 512;
    }
    while (cur <= lim)
    invariant cur >= 2 && cur <= dst.len
    decreases dst.len - cur
    {
        dst[cur] = dst[cur - 1];
        const usize op = cur + 1;
        copy_window(dst, op, 1, 4);
        cur = op + 4;
    }
    wrapping {
        return acc + masked + u32(masked64) + u32(cur);
    }
}
)rhn";
		struct TvTarget
		{
			const char* triple;
			const char* cpu;
		};
		for (const TvTarget target: {
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64"},
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64-v3"},
				 TvTarget{"aarch64-unknown-linux-gnu", "generic"},
			 })
		{
			SCOPED_TRACE(std::string(target.triple) + "/" + target.cpu);
			CompileOptions opts;
			opts.input_name                  = "tv_wave2.rhn";
			opts.optimize                    = true;
			opts.opt_level                   = OptLevel::O3;
			opts.link                        = false;
			opts.target_triple               = target.triple;
			opts.cpu                         = target.cpu;
			opts.verify_translation          = true;
			opts.proof_options.strict_kernel = true;

			const CompileResult res = Compiler().Compile(src, opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< target.triple << "/" << target.cpu << ": " << d.message << " | "
					<< d.detail;
			ASSERT_TRUE(res.translation_validation.has_value());
			EXPECT_TRUE(res.translation_validation->ok);
			EXPECT_GE(res.translation_validation->functions_checked, 1u);
			bool saw_pipeline = false;
			for (const FunctionValidationReport& rep: res.translation_validation->reports)
			{
				if (rep.name == "@wave2_pipeline")
				{
					saw_pipeline = true;
					EXPECT_TRUE(rep.passed);
				}
			}
			EXPECT_TRUE(saw_pipeline)
				<< target.triple << "/" << target.cpu << ": @wave2_pipeline missing from TV report";
		}

		// Formal SMT translation validation of scalar `bzhi32` across x86-64, x86-64-v3
		// (BMI2 `@llvm.x86.bmi.bzhi.32`), and aarch64 (portable fallback), plus formal
		// BMI2 `bzhi64` on x86-64-v3 and differential validation of portable `bzhi64` on
		// x86-64 / aarch64.
		const std::string formal_bzhi32_src = R"rhn(
module tv.wave2_formal32;

pub u32 formal_bzhi32(u32 x, u32 idx)
{
    return bzhi32(x, idx);
}
)rhn";
		for (const TvTarget target: {
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64"},
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64-v3"},
				 TvTarget{"aarch64-unknown-linux-gnu", "generic"},
			 })
		{
			SCOPED_TRACE(std::string(target.triple) + "/" + target.cpu);
			CompileOptions opts;
			opts.input_name                            = "tv_wave2_formal32.rhn";
			opts.optimize                              = true;
			opts.opt_level                             = OptLevel::O3;
			opts.link                                  = false;
			opts.target_triple                         = target.triple;
			opts.cpu                                   = target.cpu;
			opts.verify_translation                    = true;
			opts.translation_validation.require_formal = true;

			const CompileResult res = Compiler().Compile(formal_bzhi32_src, opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< target.triple << "/" << target.cpu << ": " << d.message << " | "
					<< d.detail;
			ASSERT_TRUE(res.translation_validation.has_value());
			EXPECT_TRUE(res.translation_validation->ok);
			EXPECT_EQ(res.translation_validation->formally_verified, 1u);
			EXPECT_EQ(res.translation_validation->structurally_verified, 0u);
		}

		const std::string formal_bzhi64_src = R"rhn(
module tv.wave2_formal64;

pub u64 formal_bzhi64(u32 x, u32 idx, u64 y, u64 idx64)
{
    return u64(bzhi32(x, idx)) ^ bzhi64(y, idx64);
}
)rhn";
		for (const TvTarget target: {
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64"},
				 TvTarget{"x86_64-unknown-linux-gnu", "x86-64-v3"},
				 TvTarget{"aarch64-unknown-linux-gnu", "generic"},
			 })
		{
			SCOPED_TRACE(std::string(target.triple) + "/" + target.cpu);
			const bool     is_bmi2 = (std::string(target.cpu) == "x86-64-v3");
			CompileOptions opts;
			opts.input_name                            = "tv_wave2_formal64.rhn";
			opts.optimize                              = true;
			opts.opt_level                             = OptLevel::O3;
			opts.link                                  = false;
			opts.target_triple                         = target.triple;
			opts.cpu                                   = target.cpu;
			opts.verify_translation                    = true;
			opts.translation_validation.require_formal = is_bmi2;

			const CompileResult res = Compiler().Compile(formal_bzhi64_src, opts);
			for (const Diagnostic& d: res.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error)
					<< target.triple << "/" << target.cpu << ": " << d.message << " | "
					<< d.detail;
			ASSERT_TRUE(res.translation_validation.has_value());
			EXPECT_TRUE(res.translation_validation->ok);
			if (is_bmi2)
				EXPECT_EQ(res.translation_validation->formally_verified, 1u);
			else
				EXPECT_EQ(
					res.translation_validation->formally_verified
						+ res.translation_validation->differentially_verified,
					1u
				);
			EXPECT_EQ(res.translation_validation->structurally_verified, 0u);
		}
	}
}  // namespace
