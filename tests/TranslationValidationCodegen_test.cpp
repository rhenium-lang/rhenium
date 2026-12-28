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
			"examples/fibonacci.rhn",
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
}  // namespace
