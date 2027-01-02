#include "CompilerCLI.h"
#include "ProofKernel.h"

#include <gtest/gtest.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using Rhenium::KernelVerifyOptions;
	using Rhenium::KernelVerifyResult;
	using Rhenium::ReadProofCertificateFile;
	using Rhenium::RunCompilerCLI;
	using Rhenium::VerifyStandaloneCertificate;

	class TempDirectory
	{
	public:
		TempDirectory()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'c', 'l', 'i', '-',
			                          'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}

		~TempDirectory()
		{
			std::error_code error;
			fs::remove_all(m_path, error);
		}

		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	void WriteFile(const fs::path& path, const std::string& text)
	{
		std::ofstream output(path, std::ios::binary);
		ASSERT_TRUE(output);
		output << text;
		ASSERT_TRUE(output.good());
	}

	int RunCommand(const std::vector<std::string>& command)
	{
		if (command.empty())
			return -1;
		const pid_t child = fork();
		if (child == 0)
		{
			std::vector<char*> arguments;
			arguments.reserve(command.size() + 1);
			for (const std::string& argument: command)
				arguments.push_back(const_cast<char*>(argument.c_str()));
			arguments.push_back(nullptr);
			execvp(arguments[0], arguments.data());
			_exit(127);
		}
		if (child < 0)
			return -1;
		int status = 0;
		if (waitpid(child, &status, 0) < 0 || !WIFEXITED(status))
			return -1;
		return WEXITSTATUS(status);
	}

	std::string NativeCompiler(bool cxx)
	{
#if defined(RHENIUM_SYSTEM_BIN_DIR)
		const std::string pinned = std::string(RHENIUM_SYSTEM_BIN_DIR)
		                         + (cxx ? "/clang++" : "/clang");
		if (access(pinned.c_str(), X_OK) == 0)
			return pinned;
#endif
		if (const char* env = std::getenv(cxx ? "RHENIUM_CXX" : "RHENIUM_CC");
		    env != nullptr && env[0] != '\0' && access(env, X_OK) == 0)
			return env;
		if (cxx)
		{
			if (const char* cc = std::getenv("RHENIUM_CC"); cc != nullptr && cc[0] != '\0')
			{
				const std::string cc_str(cc);
				if (cc_str.size() >= 5 && cc_str.compare(cc_str.size() - 5, 5, "clang") == 0)
				{
					const std::string sibling = cc_str + "++";
					if (access(sibling.c_str(), X_OK) == 0)
						return sibling;
				}
			}
			if (access("/usr/bin/clang++", X_OK) == 0)
				return "/usr/bin/clang++";
		}
		const char* const system = cxx ? "/usr/bin/g++" : "/usr/bin/cc";
		return access(system, X_OK) == 0 ? system : cxx ? "c++" : "cc";
	}

	TEST(CompilerCLI, HelpAndInvocationErrorsHaveDistinctExitStatus)
	{
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--help"}, input, output, error), 0);
		EXPECT_NE(output.str().find("--emit-ir"), std::string::npos);
		EXPECT_NE(output.str().find("--static-library"), std::string::npos);
		EXPECT_NE(output.str().find("--emit-header"), std::string::npos);
		EXPECT_NE(output.str().find("--version"), std::string::npos);

		output.str("");
		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--version"}, input, output, error), 0);
		EXPECT_EQ(output.str(), "rheniumc 0.1.0\n");
		EXPECT_TRUE(error.str().empty());

		output.str("");
		error.str("");
		EXPECT_EQ(RunCompilerCLI({"-V"}, input, output, error), 0);
		EXPECT_EQ(output.str(), "rheniumc 0.1.0\n");
		EXPECT_TRUE(error.str().empty());

		output.str("");
		EXPECT_EQ(RunCompilerCLI({}, input, output, error), 2);
		EXPECT_NE(error.str().find("Usage:"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--unknown", "input.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("unknown option"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--emit-ir", "a.rhn", "b.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("single-unit emit options"), std::string::npos);
	}

	TEST(CompilerCLI, RejectsContradictoryOutputModesBeforeReadingInput)
	{
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--check", "--emit-ir", "missing.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("cannot be combined"), std::string::npos);

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--emit-obj", "-o", "bad", "missing.rhn"}, input, output, error),
			2
		);
		EXPECT_NE(error.str().find("use --emit-obj=PATH"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--target=", "missing.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("requires a triple"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"-o", "", "missing.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("non-empty path"), std::string::npos);

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--static-library", "--shared-library", "missing.rhn"},
				input,
				output,
				error
			),
			2
		);
		EXPECT_NE(error.str().find("only one library"), std::string::npos);

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--static-library", "--emit-obj", "missing.rhn"}, input, output, error),
			2
		);
		EXPECT_NE(error.str().find("cannot be combined with --emit-obj"), std::string::npos);

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--emit-header", "missing.rhn"}, input, output, error),
			2
		);
		EXPECT_NE(error.str().find("cannot be combined"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"missing.rhn"}, input, output, error), 1);
		EXPECT_NE(error.str().find("cannot read"), std::string::npos);
	}

	TEST(CompilerCLI, CheckModeAcceptsStdinWithoutProducingArtifacts)
	{
		std::istringstream input("i32 main() { return 0i32; }\n");
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--check", "-"}, input, output, error), 0);
		EXPECT_TRUE(output.str().empty());
		EXPECT_TRUE(error.str().empty());
	}

	TEST(CompilerCLI, FailedProofUsesTheSharedSourceDiagnosticRenderer)
	{
		std::istringstream input(R"rhn(u8 unchecked(const u8[] input, usize index) {
    return input[index];
}
)rhn");
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--check", "-"}, input, output, error), 1);
		EXPECT_NE(error.str().find("<stdin>:2:12: error[proof]:"), std::string::npos);
		EXPECT_NE(error.str().find("input[index]"), std::string::npos);
		EXPECT_NE(error.str().find("^"), std::string::npos);
		EXPECT_TRUE(output.str().empty());
	}

	TEST(CompilerCLI, EmitsIrAndLinksTheRequestedExecutable)
	{
		TempDirectory  temp;
		const fs::path source     = temp.Path() / "main.rhn";
		const fs::path executable = temp.Path() / "program";
		WriteFile(source, "i32 main() { return 0i32; }\n");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(
			RunCompilerCLI(
				{"--emit-ir", "-o", executable.string(), source.string()},
				input,
				output,
				error
			),
			0
		);
		EXPECT_TRUE(fs::exists(executable));
		EXPECT_NE(output.str().find("@main()"), std::string::npos);
		EXPECT_TRUE(error.str().empty());
	}

	TEST(CompilerCLI, DerivesAnObjectPathFromTheInputName)
	{
		TempDirectory  temp;
		const fs::path source = temp.Path() / "value.source.rhn";
		const fs::path object = temp.Path() / "value.source.o";
		WriteFile(source, "i32 value() { return 7i32; }\n");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--emit-obj", source.string()}, input, output, error), 0);
		EXPECT_TRUE(fs::exists(object));
		EXPECT_TRUE(output.str().empty());
		EXPECT_TRUE(error.str().empty());
	}

	TEST(CompilerCLI, DerivesStaticLibraryAndHeaderPathsFromTheInputName)
	{
		TempDirectory  temp;
		const fs::path source  = temp.Path() / "value.source.rhn";
		const fs::path header  = temp.Path() / "value.source.h";
		const fs::path library = temp.Path() / "libvalue.source.a";
		WriteFile(source, "export c u32 value() { return 7u32; }\n");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(
			RunCompilerCLI(
				{"--static-library", "--emit-header", source.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_TRUE(fs::exists(header));
		EXPECT_TRUE(fs::exists(library));
	}

	TEST(CompilerCLI, BuildsAStaticLibraryUsedByRealCAndCxxCallers)
	{
		TempDirectory      temp;
		const fs::path     source  = "examples/foreign_exports.rhn";
		const fs::path     header  = temp.Path() / "foreign.h";
		const fs::path     library = temp.Path() / "libforeign.a";
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"--static-library",
					"--emit-header=" + header.string(),
					"-o",
					library.string(),
					source.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(header));
		ASSERT_TRUE(fs::exists(library));

		const fs::path c_source  = temp.Path() / "consumer.c";
		const fs::path c_program = temp.Path() / "consumer-c";
		WriteFile(c_source, R"c(
#include "foreign.h"

int main(void) {
    const uint8_t bytes[] = {42};
    return c_add(20, 22) == 42 && first(bytes, 1) == 42 && c_echo(1) == 1 ? 0 : 1;
}
)c");
		ASSERT_EQ(
			RunCommand({
				NativeCompiler(false),
				"-std=c11",
				"-Wall",
				"-Wextra",
				"-Werror",
				"-I" + temp.Path().string(),
				c_source.string(),
				library.string(),
				"-o",
				c_program.string(),
			}),
			0
		);
		EXPECT_EQ(RunCommand({c_program.string()}), 0);

		const fs::path cxx_source  = temp.Path() / "consumer.cpp";
		const fs::path cxx_program = temp.Path() / "consumer-cxx";
		WriteFile(cxx_source, R"cpp(
#include "foreign.h"

int main() {
    using interop::math::Mode;
    return c_add(1, 2) == 3 && c_echo(1) == 1 && interop::math::add(40, 2) == 42
            && interop::math::echo(Mode::on) == Mode::on
        ? 0
        : 1;
}
)cpp");
		ASSERT_EQ(
			RunCommand({
				NativeCompiler(true),
				"-std=c++20",
				"-Wall",
				"-Wextra",
				"-Werror",
				"-I" + temp.Path().string(),
				cxx_source.string(),
				library.string(),
				"-o",
				cxx_program.string(),
			}),
			0
		);
		EXPECT_EQ(RunCommand({cxx_program.string()}), 0);
	}

	TEST(CompilerCLI, BuildsASharedLibraryUsedByARealCCaller)
	{
		TempDirectory  temp;
		const fs::path source  = temp.Path() / "answer.rhn";
		const fs::path header  = temp.Path() / "answer.h";
#if defined(__APPLE__)
		const fs::path library = temp.Path() / "libanswer.dylib";
#else
		const fs::path library = temp.Path() / "libanswer.so";
#endif
		WriteFile(source, "export c u32 answer() { return 42u32; }\n");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"--shared-library=" + library.string(),
					"--emit-header=" + header.string(),
					source.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();

		const fs::path c_source = temp.Path() / "shared-consumer.c";
		const fs::path program  = temp.Path() / "shared-consumer";
		WriteFile(c_source, R"c(
#include "answer.h"
int main(void) { return answer() == 42 ? 0 : 1; }
)c");
		ASSERT_EQ(
			RunCommand({
				NativeCompiler(false),
				"-std=c11",
				"-Werror",
				"-I" + temp.Path().string(),
				c_source.string(),
				"-L" + temp.Path().string(),
				"-lanswer",
				"-Wl,-rpath," + temp.Path().string(),
				"-o",
				program.string(),
			}),
			0
		);
		EXPECT_EQ(RunCommand({program.string()}), 0);
	}

	TEST(CompilerCLI, CompilesSeparateModulesWithInterfacesAndLinksExecutable)
	{
		TempDirectory  temp;
		const fs::path ifaces_dir = temp.Path() / "ifaces";
		fs::create_directories(ifaces_dir);
		const fs::path mod_src = temp.Path() / "bounds.rhn";
		const fs::path mod_obj = temp.Path() / "bounds.o";
		const fs::path mod_rhi = ifaces_dir / "math.bounds.rhi";
		const fs::path app_src = temp.Path() / "app.rhn";
		const fs::path app_bin = temp.Path() / "app";

		WriteFile(mod_src, R"rhn(
module math.bounds;

pub enum Status: u8 { ok = 0, clamped = 1, };

pub struct Span {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
};

pub union MaybeSpan {
    void none;
    Span some;
};

pub const u32 k_limit = 100;
pub const Span k_unit = { .lo = 1, .hi = 10 };
pub const u8[4] k_magic = { 1, 2, 3, 4 };

u32 private_floor(u32 x, u32 lo)
ensures result >= lo
{
    return x < lo ? lo : x;
}

pub spec u32 span_len(u32 lo, u32 hi)
requires lo <= hi
{
    return hi - lo;
}

pub lemma span_len_bound(u32 lo, u32 hi)
requires lo <= hi
ensures span_len(lo, hi) <= hi
{}

pub u32 clamp(u32 value, Span s)
requires s.hi <= k_limit
ensures result >= s.lo
ensures result <= s.hi
{
    const u32 floored = private_floor(value, s.lo);
    if (floored > s.hi) {
        return s.hi;
    }
    return floored;
}

pub MaybeSpan make_span(u32 lo, u32 hi) {
    if (lo <= hi) {
        return MaybeSpan.some(Span { .lo = lo, .hi = hi });
    }
    return .none;
}
)rhn");

		WriteFile(app_src, R"rhn(
module demo.app;

import math.bounds;

i32 main() {
    const bounds.Span s = bounds.k_unit;
    bounds.span_len_bound(s.lo, s.hi);
    assert bounds.span_len(s.lo, s.hi) <= s.hi;
    const u32 c1 = bounds.clamp(50, s);
    const u32 c2 = bounds.clamp(0, s);
    const u8 m = bounds.k_magic[3];
    const bounds.MaybeSpan opt = bounds.make_span(2, 8);
    u32 extra = 0;
    match opt {
        .none => { return 1i32; }
        .some(sp) => {
            if (sp.hi <= bounds.k_limit) {
                extra = bounds.clamp(5, sp);
            }
        }
    }
    if (c1 == 10 && c2 == 1 && m == 4 && extra == 5 && bounds.Status.ok != bounds.Status.clamped) {
        return 0i32;
    }
    return 1i32;
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--emit-obj=" + mod_obj.string(),
					"--emit-interface=" + mod_rhi.string(),
					mod_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(mod_obj));
		ASSERT_TRUE(fs::exists(mod_rhi));

		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"-I",
					ifaces_dir.string(),
					"-o",
					app_bin.string(),
					app_src.string(),
					mod_obj.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(app_bin));
		EXPECT_EQ(RunCommand({app_bin.string()}), 0);

		// End-to-end stale `.rhi` check: build `mid` against `math.bounds`, then change
		// `math.bounds`'s public contract without rebuilding `mid.rhi`; compiling a consumer
		// importing both must fail with a stale-interface error.
		const fs::path mid_src = temp.Path() / "mid.rhn";
		const fs::path mid_obj = temp.Path() / "mid.o";
		const fs::path mid_rhi = ifaces_dir / "math.mid.rhi";
		WriteFile(mid_src, R"rhn(
module math.mid;
import math.bounds;

pub u32 mid_clamp(u32 v)
ensures result <= 10
{
    return bounds.clamp(v, bounds.k_unit);
}
)rhn");
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-I",
					ifaces_dir.string(),
					"--emit-obj=" + mid_obj.string(),
					"--emit-interface=" + mid_rhi.string(),
					mid_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();

		// Rebuild `math.bounds.rhi` with a changed public contract (`k_limit = 200`).
		WriteFile(mod_src, R"rhn(
module math.bounds;
pub const u32 k_limit = 200;
)rhn");
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"--emit-obj=" + mod_obj.string(),
					"--emit-interface=" + mod_rhi.string(),
					mod_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();

		const fs::path stale_consumer = temp.Path() / "stale_consumer.rhn";
		WriteFile(stale_consumer, R"rhn(
module demo.stale;
import math.mid;

i32 main() {
    const u32 v = mid.mid_clamp(5);
    return v <= 10 ? 0i32 : 1i32;
}
)rhn");
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--check", "-I", ifaces_dir.string(), stale_consumer.string()},
				input,
				output,
				error
			),
			1
		);
		EXPECT_NE(error.str().find("stale module interface"), std::string::npos);
	}

	TEST(CompilerCLI, CompilesAndLinksMultiFileProgramsOutOfOrderAndRejectsCycles)
	{
		TempDirectory  temp;
		const fs::path base_src = temp.Path() / "base.rhn";
		const fs::path mid_src  = temp.Path() / "mid.rhn";
		const fs::path app_src  = temp.Path() / "app.rhn";
		const fs::path app_bin  = temp.Path() / "multi_app";

		WriteFile(base_src, R"rhn(
module core.base;

pub u32 add_one(u32 x)
requires x < 1000
ensures result == x + 1
{
    return x + 1;
}
)rhn");

		WriteFile(mid_src, R"rhn(
module core.mid;

import core.base;

pub u32 add_two(u32 x)
requires x < 999
ensures result == x + 2
{
    const u32 a = base.add_one(x);
    return base.add_one(a);
}
)rhn");

		WriteFile(app_src, R"rhn(
module core.app;

import core.mid as m;

i32 main() {
    const u32 v = m.add_two(40);
    assert v == 42;
    return v == 42 ? 0i32 : 1i32;
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		// Pass files in reverse dependency order to verify topological sorting.
		ASSERT_EQ(
			RunCompilerCLI(
				{"--check", app_src.string(), mid_src.string(), base_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"-o", app_bin.string(), app_src.string(), mid_src.string(), base_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(app_bin));
		EXPECT_EQ(RunCommand({app_bin.string()}), 0);

		// Verify circular import detection across multi-file inputs.
		const fs::path cyc_a = temp.Path() / "cyc_a.rhn";
		const fs::path cyc_b = temp.Path() / "cyc_b.rhn";
		WriteFile(cyc_a, "module cyc.a;\nimport cyc.b;\npub u32 fa() { return 1; }\n");
		WriteFile(cyc_b, "module cyc.b;\nimport cyc.a;\npub u32 fb() { return 2; }\n");
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", cyc_a.string(), cyc_b.string()}, input, output, error),
			1
		);
		EXPECT_NE(error.str().find("circular module import"), std::string::npos);
	}

	TEST(CompilerCLI, EmitsStructuredJsonDiagnosticsWithCounterexamplesAndUsesProofCache)
	{
		// 1. Failing proof with `--diagnostics=json` emits structured counterexample & suggestion.
		{
			std::istringstream input(R"rhn(u8 bad(const u8[] input, usize index) {
    return input[index];
}
)rhn");
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--diagnostics=json", "-"}, input, output, error),
				1
			);
			const std::string j = error.str();
			EXPECT_NE(j.find("\"ok\":false"), std::string::npos) << j;
			EXPECT_NE(j.find("\"phase\":\"proof\""), std::string::npos) << j;
			EXPECT_NE(j.find("\"obligation\":\"index_in_bounds\""), std::string::npos) << j;
			EXPECT_NE(j.find("\"counterexample\":{"), std::string::npos) << j;
			EXPECT_NE(j.find("\"input.len\":\"0\""), std::string::npos) << j;
			EXPECT_NE(j.find("\"index\":\"0\""), std::string::npos) << j;
			EXPECT_NE(j.find("\"suggestion\":"), std::string::npos) << j;
		}

		// 2. Passing `--check --diagnostics=json` emits `{"ok":true,"diagnostics":[]}`.
		{
			std::istringstream input("i32 main() { return 0; }\n");
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--diagnostics=json", "-"}, input, output, error),
				0
			);
			EXPECT_NE(error.str().find("\"ok\":true"), std::string::npos);
			EXPECT_NE(error.str().find("\"diagnostics\":[]"), std::string::npos);
		}

		// 3. `--smt-solver=none` vs `--smt-solver=builtin --proof-cache=PATH`.
		TempDirectory  temp;
		const fs::path src        = temp.Path() / "tri.rhn";
		const fs::path cache_file = temp.Path() / "vc.rvc";
		WriteFile(src, R"rhn(
u32 tri(u32 a, u32 b, u32 c)
requires a <= 10
requires b <= 10
requires c <= 10
requires a + b <= 10
requires b + c <= 10
requires a + c <= 10
ensures result <= 15
{
    return a + b + c;
}
)rhn");
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--smt-solver=none", src.string()}, input, output, error),
				1
			);
		}
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--smt-solver=builtin",
						"--smt-rlimit=20000",
						"--proof-cache=" + cache_file.string(),
						src.string(),
					},
					input,
					output,
					error
				),
				0
			) << error.str();
			EXPECT_TRUE(fs::exists(cache_file));
		}
		// Invalid CLI flag values return exit code 2.
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--diagnostics=xml", src.string()}, input, output, error),
				2
			);
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--smt-rlimit=abc", src.string()}, input, output, error),
				2
			);
		}
	}

	TEST(CompilerCLI, EmitsVerifiedDwarfDebugInfoWithGFlag)
	{
		TempDirectory  temp;
		const fs::path src = temp.Path() / "dwarf_demo.rhn";
		const fs::path obj = temp.Path() / "dwarf_demo.o";
		const fs::path bin = temp.Path() / "dwarf_demo";
		WriteFile(src, R"rhn(
struct Pair {
    i32 a;
    i32 b;
}

i32 combine(Pair p)
requires p.a >= -100 && p.a <= 100
requires p.b >= -100 && p.b <= 100
{
    const i32 sum = p.a + p.b;
    return sum;
}

i32 main() {
    Pair p = { .a = 20, .b = 22 };
    const i32 ans = combine(p);
    return ans == 42 ? 0 : 1;
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{"-g", "-O0", "--emit-obj=" + obj.string(), src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(obj));

		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"--debug-info", "-O2", "-o", bin.string(), src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(bin));
		EXPECT_EQ(RunCommand({bin.string()}), 0);

		// Verify emitted ELF DWARF sections using llvm-dwarfdump if present on host.
		const std::string dwarfdump =
			fs::exists("/usr/bin/llvm-dwarfdump") ? "/usr/bin/llvm-dwarfdump" : "";
		if (!dwarfdump.empty())
		{
			EXPECT_EQ(RunCommand({dwarfdump, "--verify", obj.string()}), 0);
			EXPECT_EQ(RunCommand({dwarfdump, "--verify", bin.string()}), 0);

			const fs::path dump_out = temp.Path() / "dwarf.txt";
			const std::string cmd =
				dwarfdump + " --debug-info " + obj.string() + " > " + dump_out.string();
			ASSERT_EQ(std::system(cmd.c_str()), 0);
			std::ifstream     in(dump_out);
			std::ostringstream buf;
			buf << in.rdbuf();
			const std::string dumped = buf.str();
			EXPECT_NE(dumped.find("DW_TAG_compile_unit"), std::string::npos);
			EXPECT_NE(dumped.find("dwarf_demo.rhn"), std::string::npos);
			EXPECT_NE(dumped.find("DW_TAG_subprogram"), std::string::npos);
			EXPECT_NE(dumped.find("combine"), std::string::npos);
			EXPECT_NE(dumped.find("DW_TAG_formal_parameter"), std::string::npos);
			EXPECT_NE(dumped.find("DW_TAG_variable"), std::string::npos);
			EXPECT_NE(dumped.find("DW_TAG_structure_type"), std::string::npos);
			EXPECT_NE(dumped.find("Pair"), std::string::npos);
		}
	}

	TEST(CompilerCLI, EnforcesNoAbortAllocAndCrossModuleMaxStackBytesViaRhi)
	{
		TempDirectory  temp;
		const fs::path ifaces_dir = temp.Path() / "ifaces";
		fs::create_directories(ifaces_dir);

		const fs::path lib_src = temp.Path() / "heavy.rhn";
		const fs::path lib_obj = temp.Path() / "heavy.o";
		const fs::path lib_rhi = ifaces_dir / "mem.heavy.rhi";
		const fs::path app_src = temp.Path() / "app.rhn";
		const fs::path app_bin = temp.Path() / "app_bin";
		const fs::path bad_src = temp.Path() / "infallible.rhn";

		WriteFile(lib_src, R"rhn(
module mem.heavy;

pub u8 big_frame(u8 seed) {
    u8[2048] scratch;
    scratch[0] = seed;
    return scratch[0];
}
)rhn");

		WriteFile(app_src, R"rhn(
module demo.stack_app;

import mem.heavy;

i32 main()
stack_limit 4096
{
    usize n = 16;
    u8[n] buf else {
        return 2;
    };
    buf[0] = heavy.big_frame(42);
    return buf[0] == 42 ? 0 : 1;
}
)rhn");

		WriteFile(bad_src, R"rhn(
i32 main() {
    usize n = 8;
    u8[n] buf;
    return buf.len == 8 ? 0 : 1;
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;

		// 1. Build `mem.heavy` producing `.o` + `.rhi` (carrying `computed_stack_bytes >= 2048`).
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--emit-obj=" + lib_obj.string(),
					"--emit-interface=" + lib_rhi.string(),
					lib_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();

		// 2. Consumer succeeds under `--no-abort-alloc --max-stack-bytes=4096` and runs cleanly.
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--no-abort-alloc",
					"--max-stack-bytes=4096",
					"-I",
					ifaces_dir.string(),
					"-o",
					app_bin.string(),
					app_src.string(),
					lib_obj.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_EQ(RunCommand({app_bin.string()}), 0);

		// 3. Consumer FAILS under `--max-stack-bytes=1024` because imported `heavy.big_frame`
		// propagates its 2048+ byte stack usage through `.rhi`!
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{
					"--check",
					"--max-stack-bytes=1024",
					"-I",
					ifaces_dir.string(),
					app_src.string(),
				},
				input,
				output,
				error
			),
			1
		);
		EXPECT_NE(error.str().find("--max-stack-bytes=1024"), std::string::npos) << error.str();
		EXPECT_NE(error.str().find("heavy.big_frame"), std::string::npos) << error.str();

		// 4. Bare `T[n] buf;` is rejected by `--no-abort-alloc`.
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--no-abort-alloc", bad_src.string()}, input, output, error),
			1
		);
		EXPECT_NE(error.str().find("--no-abort-alloc"), std::string::npos) << error.str();

		// 5. Invalid `--max-stack-bytes` value returns exit code 2.
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--max-stack-bytes=abc", bad_src.string()}, input, output, error),
			2
		);
	}

	TEST(CompilerCLI, SupportsMcpuMattrAndCompileTimeCfgFlags)
	{
		TempDirectory  temp;
		const fs::path src      = temp.Path() / "cfg_target.rhn";
		const fs::path obj_gen  = temp.Path() / "generic.o";
		const fs::path obj_nat  = temp.Path() / "native.o";
		const fs::path bin_slow = temp.Path() / "app_slow";
		const fs::path bin_fast = temp.Path() / "app_fast";

		WriteFile(src, R"rhn(
const bool kFast = cfg("fast_mode");

u32 slow_path(u32 x)
requires x <= 100
{
    return x + 10;
}

u32 fast_path(u32 x)
requires x <= 100
{
    return x + 42;
}

i32 main() {
    u32 x = 0;
    if (kFast) {
        return i32(fast_path(x));
    } else {
        return i32(slow_path(x));
    }
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;

		// 1. `--mcpu=generic` and `--mcpu=native` + `--mattr` emit valid objects.
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--mcpu=generic",
					"--mattr=+sse4.2",
					"--emit-obj=" + obj_gen.string(),
					src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_TRUE(fs::exists(obj_gen));

		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--mcpu=native",
					"--emit-obj=" + obj_nat.string(),
					src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_TRUE(fs::exists(obj_nat));

		// 2. Default (`--cfg fast_mode=false`) executes `slow_path` -> exit 10.
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"-O2", "--cfg", "fast_mode=false", "-o", bin_slow.string(), src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_EQ(RunCommand({bin_slow.string()}), 10);

		// 3. Enabled (`-D fast_mode` / `--cfg fast_mode=true`) executes `fast_path` -> exit 42.
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"-O2", "-D", "fast_mode", "-o", bin_fast.string(), src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_EQ(RunCommand({bin_fast.string()}), 42);

		// 4. Invalid flag syntax returns exit code 2.
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--cfg", "=true", src.string()}, input, output, error),
			2
		);
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--cfg", "fast_mode=maybe", src.string()}, input, output, error),
			2
		);
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--mcpu=", src.string()}, input, output, error),
			2
		);
	}

	TEST(RheniumCompilerCLI, MultiFileBuildPropagatesCfgFlagsAndRequireFormalTv)
	{
		TempDirectory  temp;
		const fs::path lib_src  = temp.Path() / "lib.rhn";
		const fs::path main_src = temp.Path() / "main.rhn";
		const fs::path bin_out  = temp.Path() / "multi_cfg_app";

		WriteFile(lib_src, R"rhn(
module demo.lib;
const bool kFast = cfg("multi_fast");
pub i32 get_code() {
    if (kFast) { return 77; }
    return 11;
}
)rhn");
		WriteFile(main_src, R"rhn(
import demo.lib;
i32 main() { return lib.get_code(); }
)rhn");

		// R8: multi-file CLI compilation forwards `--cfg multi_fast=true` to every unit!
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"-O2",
					"--cfg",
					"multi_fast=true",
					"-o",
					bin_out.string(),
					lib_src.string(),
					main_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		EXPECT_EQ(RunCommand({bin_out.string()}), 77);

		// `--require-formal-tv` accepts pure scalar AND loop-free memory functions (via QF_AUFBV),
		// and rejects loop / opaque-call functions that fall back to structural validation.
		const fs::path pure_src = temp.Path() / "pure_tv.rhn";
		const fs::path mem_src  = temp.Path() / "mem_tv.rhn";
		const fs::path loop_src = temp.Path() / "loop_tv.rhn";
		const fs::path obj_out  = temp.Path() / "tv.o";
		WriteFile(pure_src, "export c u32 add1(u32 x) requires x < 100 { return x + 1; }\n");
		WriteFile(mem_src, "export c u8 first(const u8[] s) requires s.len > 0 { return s[0]; }\n");
		WriteFile(
			loop_src,
			"export c u64 sum_all(const u8[] s) requires s.len <= 1000000 {\n"
			"    u64 acc = 0;\n"
			"    for (usize i = 0; i < s.len; i++)\n"
			"    invariant i <= s.len\n"
			"    invariant acc <= u64(i) * 255\n"
			"    decreases s.len - i {\n"
			"        acc += u64(s[i]);\n"
			"    }\n"
			"    return acc;\n"
			"}\n"
		);

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"-O2", "--require-formal-tv", "--emit-obj=" + obj_out.string(), pure_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"-O2", "--require-formal-tv", "--emit-obj=" + obj_out.string(), mem_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		EXPECT_NE(
			RunCompilerCLI(
				{"-O2", "--require-formal-tv", "--emit-obj=" + obj_out.string(), loop_src.string()},
				input,
				output,
				error
			),
			0
		);
		EXPECT_NE(error.str().find("could not formally verify"), std::string::npos) << error.str();
	}

	TEST(CompilerCLI, Pass11RejectsMultiFileCertNegativeRlimitAndReportsCacheWriteError)
	{
		TempDirectory  temp;
		const fs::path a_src = temp.Path() / "a.rhn";
		const fs::path b_src = temp.Path() / "b.rhn";
		WriteFile(a_src, "module demo.a;\npub u8 fa(u8 x) { return x >> 2u8; }\n");
		WriteFile(b_src, "module demo.b;\npub u8 fb(u8 x) { return x >> 3u8; }\n");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;

		// 1. Multi-file invocation with `--emit-certificate` or `--emit-ir` fails cleanly (exit 2).
		EXPECT_EQ(
			RunCompilerCLI(
				{"--check", "--emit-certificate=" + (temp.Path() / "multi.rhcert").string(),
				 a_src.string(), b_src.string()},
				input,
				output,
				error
			),
			2
		);
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--emit-ir=" + (temp.Path() / "multi.ll").string(), a_src.string(),
				 b_src.string()},
				input,
				output,
				error
			),
			2
		);

		// 2. Negative `--smt-rlimit` is rejected cleanly.
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--smt-rlimit=-1", a_src.string()}, input, output, error),
			2
		);

		// 3. Unwritable `--proof-cache` emits warning, while unwritable `--emit-certificate` fails.
		const fs::path plain = temp.Path() / "plain_file";
		WriteFile(plain, "not a directory\n");
		error.str("");
		output.str("");
		const fs::path smt_src = temp.Path() / "smt.rhn";
		WriteFile(smt_src, "u8 f(u8 a) requires a / 8 == 0 { return 1u8 >> a; }\n");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--check", "--proof-cache=" + (plain / "child.rvc").string(), smt_src.string()},
				input,
				output,
				error
			),
			0
		);
		EXPECT_NE(error.str().find("failed to write proof cache"), std::string::npos)
			<< error.str();

		error.str("");
		EXPECT_NE(
			RunCompilerCLI(
				{"--check", "--emit-certificate=" + (plain / "child.rhcert").string(),
				 smt_src.string()},
				input,
				output,
				error
			),
			0
		);
	}

	TEST(CompilerCLI, Pass12RejectsPrivateLeakageInContractsAndChecksTransitiveRhiGraph)
	{
		TempDirectory  temp;
		const fs::path ifaces = temp.Path() / "ifaces";
		fs::create_directories(ifaces);

		// P12-M1 + P12-M3: Transitive module chain `app -> mid -> base` with aliased `pub spec`
		// contract and stale-dependency hash detection when `base` changes without rebuilding `mid`.
		const fs::path base_src = temp.Path() / "base.rhn";
		const fs::path mid_src  = temp.Path() / "mid.rhn";
		const fs::path app_src  = temp.Path() / "app.rhn";
		WriteFile(base_src, R"rhn(
module p12.base;
pub spec u32 bump(u32 x) requires x < 100 { return x + 1; }
pub u32 get(u32 x) requires x < 100 { return x + 1; }
)rhn");
		WriteFile(mid_src, R"rhn(
module p12.mid;
import p12.base as b;
pub u32 forward(u32 x) requires x < 100 requires b.bump(x) <= 50 { return b.get(x); }
)rhn");
		WriteFile(app_src, R"rhn(
module p12.app;
import p12.mid;
u32 run(u32 x) requires x < 20 { return mid.forward(x); }
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;

		ASSERT_EQ(
			RunCompilerCLI(
				{"--emit-obj=" + (temp.Path() / "base.o").string(),
				 "--emit-interface=" + (ifaces / "p12.base.rhi").string(),
				 base_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"-I",
				 ifaces.string(),
				 "--emit-obj=" + (temp.Path() / "mid.o").string(),
				 "--emit-interface=" + (ifaces / "p12.mid.rhi").string(),
				 mid_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		// `app` must verify cleanly against `mid.rhi` + `base.rhi` (alias `b.bump` canonicalized).
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "-I", ifaces.string(), app_src.string()}, input, output, error),
			0
		) << error.str();

		// Now change `base.rhn` and rebuild `base.rhi` ONLY -> `app` must detect stale `mid.rhi`!
		WriteFile(base_src, R"rhn(
module p12.base;
pub spec u32 bump(u32 x) requires x < 100 { return x + 2; }
pub u32 get(u32 x) requires x < 100 { return x + 2; }
)rhn");
		error.str("");
		ASSERT_EQ(
			RunCompilerCLI(
				{"--emit-obj=" + (temp.Path() / "base2.o").string(),
				 "--emit-interface=" + (ifaces / "p12.base.rhi").string(),
				 base_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "-I", ifaces.string(), app_src.string()}, input, output, error),
			1
		);
		EXPECT_NE(error.str().find("stale"), std::string::npos) << error.str();
	}

	TEST(CompilerCLI, CheckEmitDocIrPreservesModuleDocsAfterSpdxHeader)
	{
		TempDirectory  temp;
		const fs::path src    = temp.Path() / "spdx_mod.rhn";
		const fs::path doc_ir = temp.Path() / "spdx_mod.docir";
		WriteFile(
			src,
			"// SPDX-License-Identifier: Apache-2.0 OR MIT\n"
			"// Copyright (c) 2026 Rhenium Contributors\n"
			"\n"
			"//! Module doc preserved after SPDX header.\n"
			"module cli.spdx;\n"
			"\n"
			"/// Doubles input.\n"
			"pub u32 twice(u32 x) requires x <= 1000 { return x + x; }\n"
		);

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{"--check", "--emit-doc-ir=" + doc_ir.string(), src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(doc_ir));
		std::ifstream     ir_in(doc_ir, std::ios::binary);
		const std::string ir((std::istreambuf_iterator<char>(ir_in)), {});
		EXPECT_NE(
			ir.find("MODULE cli.spdx\nDOC_BEGIN\nD|Module doc preserved after SPDX header.\nDOC_END\n"),
			std::string::npos
		) << ir;
	}

	TEST(CompilerCLI, RejectsConflictingExternAgainstImportedMangledSymbol)
	{
		TempDirectory  temp;
		const fs::path ifaces  = temp.Path() / "ifaces";
		fs::create_directories(ifaces);
		const fs::path lib_src = temp.Path() / "status.rhn";
		const fs::path lib_obj = temp.Path() / "status.o";
		const fs::path lib_rhi = ifaces / "demo.status.rhi";
		const fs::path bad_src = temp.Path() / "bad_caller.rhn";

		WriteFile(lib_src, R"rhn(
module demo.status;
pub const u32 k_ver = 1;
pub u32 init_fuel(u64 limit) { return limit > 0 ? 1 : 0; }
)rhn");
		WriteFile(bad_src, R"rhn(
import demo.status;
extern u32 __rhn_4demo6status__init_fuel();
pub u32 f() { return __rhn_4demo6status__init_fuel(); }
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{"--emit-obj=" + lib_obj.string(),
				 "--emit-interface=" + lib_rhi.string(),
				 lib_src.string()},
				input,
				output,
				error
			),
			0
		) << error.str();

		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"-I", ifaces.string(), "--check", bad_src.string()},
				input,
				output,
				error
			),
			1
		);
		EXPECT_NE(error.str().find("__rhn_4demo6status__init_fuel"), std::string::npos)
			<< error.str();
	}

	TEST(CompilerCLI, MinimalTcbIsCanonicalPrimaryFlagWithStrictKernelAlias)
	{
		TempDirectory  temp;
		const fs::path ok_src   = temp.Path() / "minimal_ok.rhn";
		const fs::path ok_cert  = temp.Path() / "minimal_ok.rhcert";
		const fs::path dom_src  = temp.Path() / "minimal_dom.rhn";
		WriteFile(ok_src, R"rhn(
module cli.minimal_ok;

pub u32 add_bounded(u32 a, u32 b)
requires a <= 10
requires b <= 20
ensures result <= 30
{
    assert 3 * a + 2 * b <= 70;
    return a + b;
}
)rhn");
		WriteFile(dom_src, R"rhn(
module cli.minimal_dom;

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");

		// 1. `--help` advertises `--minimal-tcb` as the primary flag (not `--strict-kernel`).
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(RunCompilerCLI({"--help"}, input, output, error), 0);
			EXPECT_NE(output.str().find("--minimal-tcb"), std::string::npos) << output.str();
			EXPECT_EQ(output.str().find("--strict-kernel"), std::string::npos) << output.str();
		}

		// 2. `--minimal-tcb` accepts elementary kernel-only proofs and emits a `.rhcert`.
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--minimal-tcb",
						"--emit-certificate=" + ok_cert.string(),
						ok_src.string(),
					},
					input,
					output,
					error
				),
				0
			) << error.str();
			EXPECT_TRUE(fs::exists(ok_cert));
		}

		// 3. Bounded quantifier now closes under `--minimal-tcb` with the self-hosted solver;
		//    forcing `--smt-solver=none` triggers the `DomainStep` fallback, which passes default
		//    `--check` and is rejected by both `--minimal-tcb` and legacy alias `--strict-kernel`.
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--minimal-tcb", dom_src.string()}, input, output, error),
				0
			) << error.str();
		}
		for (const char* flag: {"--minimal-tcb", "--strict-kernel"})
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", flag, "--smt-solver=none", dom_src.string()}, input, output, error
				),
				1
			) << flag;
			EXPECT_NE(error.str().find("strict kernel mode rejects"), std::string::npos)
				<< flag << ": " << error.str();
		}
	}

	TEST(CompilerCLI, SupportsO0ThroughO3OsOzAndRejectsOfast)
	{
		TempDirectory  temp;
		const fs::path src = temp.Path() / "opt_levels.rhn";
		WriteFile(src, R"rhn(
module cli.opt_levels;

pub u32 sum_up(const u8[] xs)
requires xs.len <= 1024
{
    u32 acc = 0;
    for (usize i = 0; i < xs.len; i += 1)
    invariant i <= xs.len
    invariant acc <= u32(i) * 255
    {
        acc += u32(xs[i]);
    }
    return acc;
}

i32 main() {
    const u8[4] data = {1, 2, 3, 4};
    return sum_up(data) == 10 ? 0 : 1;
}
)rhn");

		// 1. `--help` lists all supported optimization levels (and never `-Ofast`).
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(RunCompilerCLI({"--help"}, input, output, error), 0);
			for (const char* flag: {"-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"})
				EXPECT_NE(output.str().find(flag), std::string::npos) << flag << "\n" << output.str();
			EXPECT_EQ(output.str().find("-Ofast"), std::string::npos) << output.str();
		}

		// 2. `-O0`, `-O1`, `-O2`, `-O3`, `-Os`, `-Oz` compile, pass `--verify-translation`, and run.
		for (const char* flag: {"-O0", "-O1", "-O2", "-O3", "-Os", "-Oz"})
		{
			const fs::path bin = temp.Path() / (std::string("app") + flag);
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			ASSERT_EQ(
				RunCompilerCLI(
					{flag, "--verify-translation", "-o", bin.string(), src.string()},
					input,
					output,
					error
				),
				0
			) << flag << ": " << error.str();
			ASSERT_TRUE(fs::exists(bin)) << flag;
			EXPECT_EQ(RunCommand({bin.string()}), 0) << flag;
		}

		// 3. `-Ofast` is explicitly rejected with a clear IEEE-754 soundness explanation and `-O3` hint.
		{
			std::istringstream input;
			std::ostringstream output;
			std::ostringstream error;
			EXPECT_EQ(RunCompilerCLI({"-Ofast", "--check", src.string()}, input, output, error), 2);
			EXPECT_NE(error.str().find("-Ofast"), std::string::npos) << error.str();
			EXPECT_NE(error.str().find("IEEE-754"), std::string::npos) << error.str();
			EXPECT_NE(error.str().find("-O3"), std::string::npos) << error.str();
		}
	}

	TEST(CompilerCLI, PersistentProofCacheDirAndEnvVarEmitIdenticalCertificates)
	{
		TempDirectory  temp;
		const fs::path src = temp.Path() / "cached.rhn";
		WriteFile(src, R"rhn(
module cli_cache_test;

pub usize bound(usize n)
requires n <= 33_554_432
ensures result >= n + 64
{
    return n + (n / 16384) * 5 + 64;
}
)rhn");
		const fs::path cache_dir = temp.Path() / "proof_cache_dir";
		const fs::path cert_cold = temp.Path() / "cold.rhcert";
		const fs::path cert_warm = temp.Path() / "warm.rhcert";

		// 1. Cold compile with `--proof-cache-dir` + `--minimal-tcb` + `--emit-certificate`.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--proof-cache-dir=" + cache_dir.string(),
					 "--emit-certificate=" + cert_cold.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(cert_cold));
		}

		// Verify `.rhfn` entries were created under `cache_dir`.
		std::size_t rhfn_files = 0;
		for (const auto& entry: fs::recursive_directory_iterator(cache_dir))
			if (entry.is_regular_file() && entry.path().extension() == ".rhfn")
				++rhfn_files;
		EXPECT_GE(rhfn_files, 1u);

		// 2. Warm compile with `--proof-cache-dir` emits BIT-IDENTICAL verified `.rhcert`!
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--proof-cache-dir=" + cache_dir.string(),
					 "--emit-certificate=" + cert_warm.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(cert_warm));
		}
		auto read_bytes = [](const fs::path& p)
		{
			std::ifstream f(p, std::ios::binary);
			return std::string((std::istreambuf_iterator<char>(f)), {});
		};
		EXPECT_EQ(read_bytes(cert_cold), read_bytes(cert_warm));

		// 3. `RHENIUM_PROOF_CACHE=` (empty) disables cache cleanly without creating any directory.
		const char*       prev_env  = std::getenv("RHENIUM_PROOF_CACHE");
		const std::string saved_env = prev_env ? std::string(prev_env) : std::string();
		const bool        had_env   = prev_env != nullptr;
		const fs::path    env_dir   = temp.Path() / "env_cache_dir";
		setenv("RHENIUM_PROOF_CACHE", "", 1);
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunCompilerCLI({"--check", "--minimal-tcb", src.string()}, in, out, err), 0)
				<< err.str();
		}
		EXPECT_FALSE(fs::exists(env_dir));

		// 4. `RHENIUM_PROOF_CACHE=<dir>` populates `<dir>`, and `--proof-cache-dir=` overrides/disables.
		setenv("RHENIUM_PROOF_CACHE", env_dir.c_str(), 1);
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--proof-cache-dir=", src.string()}, in, out, err
				),
				0
			) << err.str();
		}
		EXPECT_FALSE(fs::exists(env_dir));
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunCompilerCLI({"--check", "--minimal-tcb", src.string()}, in, out, err), 0)
				<< err.str();
		}
		EXPECT_TRUE(fs::exists(env_dir));

		if (had_env)
			setenv("RHENIUM_PROOF_CACHE", saved_env.c_str(), 1);
		else
			unsetenv("RHENIUM_PROOF_CACHE");
	}

	TEST(CompilerCLI, ExplainProofAndExplainCodegenDeterminismCacheAndBitIdenticalObj)
	{
		TempDirectory  temp;
		const fs::path src = temp.Path() / "explain_sample.rhn";
		WriteFile(src, R"rhn(
module cli.explain_sample;

type EvenU32 = u32 where self % 2 == 0;
const u8[4] small_lut = { 1, 2, 3, 4 };

export c u32 div_even(EvenU32 x) {
    return x / 2;
}

export c u32 sum_lut(noalias const u8[] xs, usize n)
requires n <= xs.len && n <= 16
{
    u32 acc = 0;
    for (usize i = 0; i < n; i += 1)
    invariant i <= n
    invariant acc <= u32(i) * 4
    decreases n - i
    {
        const u8 idx = xs[i] & 3;
        acc += u32(small_lut[idx]);
    }
    return acc;
}

export c u64 choose_secret(secret bool cond, secret u64 a, secret u64 b) {
    return declassify(ct_select(cond, a, b));
}
)rhn");

		// 1. `--help` lists both `--explain-proof` and `--explain-codegen`.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunCompilerCLI({"--help"}, in, out, err), 0);
			EXPECT_NE(out.str().find("--explain-proof"), std::string::npos);
			EXPECT_NE(out.str().find("--explain-codegen"), std::string::npos);
		}

		// 2. Invalid explain formats and `--check --explain-codegen` are rejected with exit 2.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(RunCompilerCLI({"--explain-proof=xml", "--check", src.string()}, in, out, err), 2);
			EXPECT_NE(err.str().find("--explain-proof must be"), std::string::npos);

			err.str("");
			EXPECT_EQ(RunCompilerCLI({"--explain-codegen=yaml", "--emit-obj", src.string()}, in, out, err), 2);
			EXPECT_NE(err.str().find("--explain-codegen must be"), std::string::npos);

			err.str("");
			EXPECT_EQ(RunCompilerCLI({"--check", "--explain-codegen", src.string()}, in, out, err), 2);
			EXPECT_NE(err.str().find("--check cannot be combined with --explain-codegen"), std::string::npos);
		}

		// 3. `--explain-proof` text & JSON determinism, `--minimal-tcb`, and warm `--proof-cache-dir`.
		const fs::path cache_dir = temp.Path() / "explain_cache";
		std::string    cold_text;
		std::string    warm_text_1;
		std::string    warm_text_2;
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--explain-proof",
					 "--proof-cache-dir=" + cache_dir.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_TRUE(out.str().empty());
			cold_text = err.str();
			EXPECT_NE(cold_text.find("[rhenium:explain-proof]"), std::string::npos) << cold_text;
			EXPECT_NE(cold_text.find("minimal_tcb=PASS (0 prover-trusted steps)"), std::string::npos)
				<< cold_text;
			EXPECT_NE(cold_text.find("0 compiler-inserted runtime bounds checks"), std::string::npos)
				<< cold_text;
			EXPECT_NE(cold_text.find("fn sum_lut"), std::string::npos) << cold_text;
			EXPECT_NE(cold_text.find("fn choose_secret"), std::string::npos) << cold_text;
			EXPECT_NE(cold_text.find("secret_flow=typechecked"), std::string::npos) << cold_text;
			EXPECT_NE(cold_text.find("cache=miss"), std::string::npos) << cold_text;
			EXPECT_NE(cold_text.find("decreases="), std::string::npos) << cold_text;
		}
		for (std::string* dst: {&warm_text_1, &warm_text_2})
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--explain-proof",
					 "--proof-cache-dir=" + cache_dir.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_TRUE(out.str().empty());
			*dst = err.str();
		}
		EXPECT_EQ(warm_text_1, warm_text_2);
		EXPECT_NE(warm_text_1.find("cache=hit(disk)"), std::string::npos) << warm_text_1;
		EXPECT_NE(warm_text_1.find("minimal_tcb=PASS (0 prover-trusted steps)"), std::string::npos)
			<< warm_text_1;
		EXPECT_NE(warm_text_1.find("domain_step=0"), std::string::npos) << warm_text_1;

		// Strict RFC 8259 single-document JSON + UTF-8 validator helper.
		auto is_valid_single_json_doc = [](std::string_view s) -> bool
		{
			// 1. Validate UTF-8 across the entire output.
			for (std::size_t i = 0; i < s.size();)
			{
				const unsigned char c = static_cast<unsigned char>(s[i]);
				if (c < 0x80u)
				{
					++i;
					continue;
				}
				std::size_t len = 0;
				if ((c & 0xE0u) == 0xC0u && c >= 0xC2u) len = 2;
				else if ((c & 0xF0u) == 0xE0u) len = 3;
				else if ((c & 0xF8u) == 0xF0u && c <= 0xF4u) len = 4;
				else return false;
				if (i + len > s.size()) return false;
				for (std::size_t k = 1; k < len; ++k)
					if ((static_cast<unsigned char>(s[i + k]) & 0xC0u) != 0x80u) return false;
				i += len;
			}
			std::size_t p = 0;
			auto skip_ws = [&]()
			{
				while (p < s.size()
				       && (s[p] == ' ' || s[p] == '\t' || s[p] == '\r' || s[p] == '\n'))
					++p;
			};
			auto parse_str = [&]() -> bool
			{
				if (p >= s.size() || s[p] != '"') return false;
				++p;
				while (p < s.size())
				{
					const unsigned char c = static_cast<unsigned char>(s[p++]);
					if (c == '"') return true;
					if (c < 0x20u) return false;
					if (c == '\\')
					{
						if (p >= s.size()) return false;
						const char e = s[p++];
						if (e == 'u')
						{
							if (p + 4 > s.size()) return false;
							for (int k = 0; k < 4; ++k)
							{
								const char h = s[p++];
								if (!((h >= '0' && h <= '9') || (h >= 'a' && h <= 'f')
								      || (h >= 'A' && h <= 'F')))
									return false;
							}
						}
						else if (e != '"' && e != '\\' && e != '/' && e != 'b' && e != 'f'
						         && e != 'n' && e != 'r' && e != 't')
							return false;
					}
				}
				return false;
			};
			auto parse_val = [&](auto&& self) -> bool
			{
				skip_ws();
				if (p >= s.size()) return false;
				const char c = s[p];
				if (c == '"') return parse_str();
				if (c == '{')
				{
					++p;
					skip_ws();
					if (p < s.size() && s[p] == '}') { ++p; return true; }
					for (;;)
					{
						skip_ws();
						if (!parse_str()) return false;
						skip_ws();
						if (p >= s.size() || s[p] != ':') return false;
						++p;
						if (!self(self)) return false;
						skip_ws();
						if (p >= s.size()) return false;
						if (s[p] == '}') { ++p; return true; }
						if (s[p] != ',') return false;
						++p;
					}
				}
				if (c == '[')
				{
					++p;
					skip_ws();
					if (p < s.size() && s[p] == ']') { ++p; return true; }
					for (;;)
					{
						if (!self(self)) return false;
						skip_ws();
						if (p >= s.size()) return false;
						if (s[p] == ']') { ++p; return true; }
						if (s[p] != ',') return false;
						++p;
					}
				}
				if (s.compare(p, 4, "true") == 0) { p += 4; return true; }
				if (s.compare(p, 5, "false") == 0) { p += 5; return true; }
				if (s.compare(p, 4, "null") == 0) { p += 4; return true; }
				if (c == '-' || (c >= '0' && c <= '9'))
				{
					if (s[p] == '-') ++p;
					if (p >= s.size() || s[p] < '0' || s[p] > '9') return false;
					while (p < s.size() && s[p] >= '0' && s[p] <= '9') ++p;
					return true;
				}
				return false;
			};
			if (!parse_val(parse_val)) return false;
			skip_ws();
			return p == s.size();
		};

		// JSON mode determinism (warm cache).
		{
			std::istringstream in1, in2;
			std::ostringstream out1, out2;
			std::ostringstream err1, err2;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--explain-proof=json",
					 "--proof-cache-dir=" + cache_dir.string(), src.string()},
					in1,
					out1,
					err1
				),
				0
			);
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--explain-proof=json",
					 "--proof-cache-dir=" + cache_dir.string(), src.string()},
					in2,
					out2,
					err2
				),
				0
			);
			EXPECT_EQ(err1.str(), err2.str());
			EXPECT_TRUE(is_valid_single_json_doc(err1.str())) << err1.str();
			EXPECT_NE(err1.str().find("\"kind\":\"explain-proof\""), std::string::npos);
			EXPECT_NE(err1.str().find("\"minimal_tcb_passed\":true"), std::string::npos);
			EXPECT_NE(err1.str().find("\"codegen_eligible\":true"), std::string::npos);
			EXPECT_NE(err1.str().find("\"codegen_succeeded\":null"), std::string::npos);
			EXPECT_NE(err1.str().find("\"proof_requires_runtime_bounds_checks\":false"), std::string::npos);
			EXPECT_NE(err1.str().find("\"kernel_runtime_bounds_checks\":null"), std::string::npos);
			EXPECT_NE(err1.str().find("\"cache\":\"hit(disk)\""), std::string::npos);
		}

		// 3b. Rejected `--minimal-tcb` obligation must NOT be reported as proved or elementary_verified.
		{
			const fs::path dom_src = temp.Path() / "dom_step_reject.rhn";
			WriteFile(dom_src, R"rhn(
module cli.dom_reject;

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--smt-solver=none",
					 "--diagnostics=json", "--explain-proof=json", dom_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"minimal_tcb_passed\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"codegen_eligible\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"kernel_runtime_bounds_checks\":null"), std::string::npos)
				<< err.str();
			EXPECT_NE(err.str().find("\"obligations_proved\":0"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"elementary_verified\":0"), std::string::npos) << err.str();
		}

		// 3c. Mixed kernel outcome: one elementary-verified function + one strict-rejected
		//     DomainStep must preserve authoritative individual elementary verification counts
		//     while keeping module status failed and codegen refused.
		{
			const fs::path mixed_src = temp.Path() / "mixed_reject.rhn";
			WriteFile(mixed_src, R"rhn(
module cli.mixed_reject;

export c u32 inc(u32 x) requires x < 100 {
    return x + 1;
}

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--smt-solver=none",
					 "--diagnostics=json", "--explain-proof=json", mixed_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"status\":\"failed\""), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"codegen_eligible\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"obligations_proved\":1"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"obligations_candidate\":2"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"obligations_rejected\":1"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"elementary_verified\":1"), std::string::npos) << err.str();

			// Same strict rejection with BOTH explain JSON flags (without `--diagnostics=json`)
			// MUST still emit ONE valid RFC 8259 JSON document on stderr.
			std::istringstream in2;
			std::ostringstream out2;
			std::ostringstream err2;
			EXPECT_EQ(
				RunCompilerCLI(
					{"-O2", "--minimal-tcb", "--smt-solver=none",
					 "--emit-obj=" + (temp.Path() / "mixed_fail.o").string(),
					 "--explain-proof=json", "--explain-codegen=json", mixed_src.string()},
					in2,
					out2,
					err2
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err2.str())) << err2.str();
			EXPECT_NE(err2.str().find("\"ok\":false"), std::string::npos) << err2.str();
			EXPECT_NE(err2.str().find("\"explain_proof\":"), std::string::npos) << err2.str();
		}

		// 3d. Proof-eligible module whose `--checked-exports` codegen fails MUST report
		//     `codegen_eligible: true`, `codegen_succeeded: false`, and
		//     `kernel_runtime_bounds_checks: null`.
		{
			const fs::path ce_src = temp.Path() / "ce_fail.rhn";
			WriteFile(ce_src, R"rhn(
module cli.ce_fail;

target_feature("avx512f")
export c u32 need_avx512(u32 x) requires x < 100 {
    return x + 1;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--target=x86_64-unknown-linux-gnu", "--mcpu=generic",
					 "--checked-exports", "--diagnostics=json", "--explain-proof=json",
					 "--emit-obj=" + (temp.Path() / "ce_fail.o").string(), ce_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"codegen_eligible\":true"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"codegen_succeeded\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"kernel_runtime_bounds_checks\":null"), std::string::npos)
				<< err.str();
		}

		// 4. Bit-identical `.o` invariance with and without `--explain-proof` / `--explain-codegen`.
		const fs::path obj_plain   = temp.Path() / "plain.o";
		const fs::path obj_proof   = temp.Path() / "with_proof.o";
		const fs::path obj_both    = temp.Path() / "with_both.o";
		std::string    codegen_txt;
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O2", "--minimal-tcb", "--emit-obj=" + obj_plain.string(), src.string()},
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
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O2", "--minimal-tcb", "--explain-proof",
					 "--emit-obj=" + obj_proof.string(), src.string()},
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
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O2", "--minimal-tcb", "--explain-proof", "--explain-codegen",
					 "--emit-obj=" + obj_both.string(), src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			codegen_txt = err.str();
		}
		auto read_bytes = [](const fs::path& p)
		{
			std::ifstream f(p, std::ios::binary);
			return std::string((std::istreambuf_iterator<char>(f)), {});
		};
		const std::string plain_bytes = read_bytes(obj_plain);
		ASSERT_FALSE(plain_bytes.empty());
		EXPECT_EQ(plain_bytes, read_bytes(obj_proof));
		EXPECT_EQ(plain_bytes, read_bytes(obj_both));

		EXPECT_NE(codegen_txt.find("[rhenium:explain-codegen]"), std::string::npos) << codegen_txt;
		EXPECT_NE(codegen_txt.find("opt=-O2"), std::string::npos) << codegen_txt;
		EXPECT_NE(codegen_txt.find("traps=0, 0 external IR declarations"), std::string::npos)
			<< codegen_txt;
		EXPECT_NE(codegen_txt.find("ct_select=1"), std::string::npos) << codegen_txt;

		// 5. Combined `--diagnostics=json --explain-proof=json --explain-codegen=json`
		//    and `--explain-proof=json --explain-codegen=json` emit ONE valid JSON doc on stderr,
		//    while `--emit-ir` keeps stdout clean.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O2", "--emit-ir", "--emit-obj=" + (temp.Path() / "ir.o").string(),
					 "--diagnostics=json", "--explain-proof=json", "--explain-codegen=json",
					 src.string()},
					in,
					out,
					err
				),
				0
			);
			EXPECT_EQ(out.str().find("[rhenium:explain"), std::string::npos);
			EXPECT_EQ(out.str().find("\"kind\":\"explain-codegen\""), std::string::npos);
			EXPECT_NE(out.str().find("define "), std::string::npos);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"explain_proof\":"), std::string::npos);
			EXPECT_NE(err.str().find("\"explain_codegen\":"), std::string::npos);
			EXPECT_NE(err.str().find("\"codegen_succeeded\":true"), std::string::npos);
			EXPECT_NE(err.str().find("\"kernel_runtime_bounds_checks\":0"), std::string::npos);
			EXPECT_NE(err.str().find("\"trap_calls\":0"), std::string::npos);
			EXPECT_NE(err.str().find("\"ir_external_declaration_count\":0"), std::string::npos);
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O2", "--emit-obj=" + (temp.Path() / "both.o").string(),
					 "--explain-proof=json", "--explain-codegen=json", src.string()},
					in,
					out,
					err
				),
				0
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":true"), std::string::npos);
			EXPECT_NE(err.str().find("\"explain_proof\":"), std::string::npos);
			EXPECT_NE(err.str().find("\"explain_codegen\":"), std::string::npos);
		}

		// 5b. Mixed implicit flags, explicit conflicting text+JSON, CLI argument errors,
		//     post-codegen failure, missing input file, and native linker failure MUST all
		//     emit ONE valid RFC 8259 JSON document on stderr.
		{
			for (const std::vector<std::string>& implicit_json_case:
			     {std::vector<std::string>{
					  "--check", "--diagnostics=json", "--explain-proof", src.string()},
			      std::vector<std::string>{
					  "-O2", "--emit-obj=" + (temp.Path() / "mix1.o").string(),
					  "--explain-proof=json", "--explain-codegen", src.string()},
			      std::vector<std::string>{
					  "-O2", "--emit-obj=" + (temp.Path() / "mix2.o").string(),
					  "--explain-proof", "--explain-codegen=json", src.string()}})
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(RunCompilerCLI(implicit_json_case, in, out, err), 0) << err.str();
				EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
				EXPECT_NE(err.str().find("\"ok\":true"), std::string::npos) << err.str();
				EXPECT_NE(err.str().find("\"explain_proof\":"), std::string::npos) << err.str();
			}
			for (const std::vector<std::string>& cli_err_case:
			     {std::vector<std::string>{"--diagnostics=json"},
			      std::vector<std::string>{"--diagnostics=json", "--check", "--explain-codegen",
			                               src.string()},
			      std::vector<std::string>{"--diagnostics=json", "--explain-proof=text",
			                               src.string()}})
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(RunCompilerCLI(cli_err_case, in, out, err), 2);
				EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
				EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			}
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"-O2", "--emit-obj=" + (temp.Path() / "hdr_fail.o").string(),
					 "--emit-header=" + (temp.Path() / "no_such_dir" / "out.h").string(),
					 "--explain-proof=json", "--explain-codegen=json", src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("\"explain_codegen\":"), std::string::npos) << err.str();
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--diagnostics=json", "--explain-proof=json", "--explain-codegen=json",
					 (temp.Path() / "does_not_exist.rhn").string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("cannot read"), std::string::npos) << err.str();
		}
		{
			// Native linker failure must capture linker diagnostics inside the JSON envelope.
			const fs::path link_fail_src = temp.Path() / "link_fail.rhn";
			WriteFile(link_fail_src, R"rhn(
extern i32 definitely_undefined_rhenium_sym();
i32 main() {
    return definitely_undefined_rhenium_sym();
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--diagnostics=json", "-o", (temp.Path() / "link_fail_bin").string(),
					 link_fail_src.string()},
					in,
					out,
					err
				),
				1
			);
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("native linker failed"), std::string::npos) << err.str();
			EXPECT_NE(err.str().find("definitely_undefined_rhenium_sym"), std::string::npos)
				<< err.str();
		}

		// 5c. Whole-executable stderr verification (when RHENIUMC_BIN is set):
		//     verifies TMPDIR=/nonexistent + unknown `--mattr` backend warning and
		//     mixed `--diagnostics=json --explain-proof` emit ONE valid JSON doc on real stderr.
		if (const char* rheniumc_bin = std::getenv("RHENIUMC_BIN");
		    rheniumc_bin != nullptr && rheniumc_bin[0] != '\0')
		{
			auto run_capture_stderr = [](const std::string& cmd, int& exit_code) -> std::string
			{
				FILE* p = popen((cmd + " 2>&1 >/dev/null").c_str(), "r");
				if (!p)
				{
					exit_code = -1;
					return {};
				}
				std::string captured;
				char        buf[1024];
				while (const std::size_t n = std::fread(buf, 1, sizeof(buf), p))
					captured.append(buf, n);
				const int st = pclose(p);
				exit_code    = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
				return captured;
			};

			int               rc1 = -1;
			const std::string cmd1 =
				"TMPDIR=/nonexistent/rhenium_no_tmp '" + std::string(rheniumc_bin)
				+ "' -O2 --mattr=+bogus_nonexistent_feat --diagnostics=json "
				  "--explain-proof=json --explain-codegen=json --emit-obj='"
				+ (temp.Path() / "exec_bogus.o").string() + "' '" + src.string() + "'";
			const std::string err1 = run_capture_stderr(cmd1, rc1);
			EXPECT_EQ(rc1, 0) << err1;
			EXPECT_TRUE(is_valid_single_json_doc(err1)) << err1;
			EXPECT_NE(err1.find("\"ok\":true"), std::string::npos) << err1;
			EXPECT_NE(err1.find("bogus_nonexistent_feat"), std::string::npos) << err1;

			int               rc2 = -1;
			const std::string cmd2 = "'" + std::string(rheniumc_bin)
			                       + "' --check --diagnostics=json --explain-proof '"
			                       + src.string() + "'";
			const std::string err2 = run_capture_stderr(cmd2, rc2);
			EXPECT_EQ(rc2, 0) << err2;
			EXPECT_TRUE(is_valid_single_json_doc(err2)) << err2;
			EXPECT_NE(err2.find("\"explain_proof\":"), std::string::npos) << err2;

			// Repeated format flags resolve consistently under ONE policy across all occurrences.
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--explain-proof=json", "--explain-proof", src.string()},
						in, out, err
					),
					0
				) << err.str();
				EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
				EXPECT_NE(err.str().find("\"explain_proof\":"), std::string::npos) << err.str();
			}
			for (const std::vector<std::string>& bad_repeat:
			     {std::vector<std::string>{
					  "--check", "--explain-codegen=json", "--explain-codegen", src.string()},
			      std::vector<std::string>{
					  "--check", "--explain-proof=json", "--explain-proof=text", src.string()},
			      std::vector<std::string>{
					  "--check", "--diagnostics=json", "--diagnostics=text", src.string()},
			      std::vector<std::string>{
					  "--check", "--diagnostics=text", "--diagnostics=json", src.string()}})
			{
				std::istringstream in;
				std::ostringstream out, err;
				EXPECT_EQ(RunCompilerCLI(bad_repeat, in, out, err), 2);
				EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
				EXPECT_NE(err.str().find("\"ok\":false"), std::string::npos) << err.str();
			}

			// Non-seekable `/dev/stdout` pipe object emission MUST succeed cleanly without
			// hanging or silently losing bytes across ELF, Mach-O, and COFF, for both immediate
			// and delayed readers. Uses portable POSIX `fork`/`pipe`/`poll` with a 5s deadline
			// (no dependency on GNU `timeout`, so stock macOS runners execute this identically).
			auto run_stdout_pipe_with_deadline =
				[&](const std::vector<std::string>& argv,
				    bool                            delayed_reader,
				    std::string&                    out_stdout,
				    std::string&                    out_stderr,
				    int&                            out_exit,
				    bool&                           timed_out)
			{
				out_stdout.clear();
				out_stderr.clear();
				out_exit  = -1;
				timed_out = false;
				int out_pipe[2] = {-1, -1};
				int err_pipe[2] = {-1, -1};
				ASSERT_EQ(::pipe(out_pipe), 0);
				ASSERT_EQ(::pipe(err_pipe), 0);
				std::vector<char*> cargv;
				cargv.reserve(argv.size() + 1);
				for (const std::string& a: argv)
					cargv.push_back(const_cast<char*>(a.c_str()));
				cargv.push_back(nullptr);
				const pid_t pid = ::fork();
				ASSERT_GE(pid, 0);
				if (pid == 0)
				{
					::close(out_pipe[0]);
					::close(err_pipe[0]);
					(void)::dup2(out_pipe[1], STDOUT_FILENO);
					(void)::dup2(err_pipe[1], STDERR_FILENO);
					::close(out_pipe[1]);
					::close(err_pipe[1]);
					::execv(cargv[0], cargv.data());
					_exit(127);
				}
				::close(out_pipe[1]);
				::close(err_pipe[1]);
				if (delayed_reader)
					std::this_thread::sleep_for(std::chrono::milliseconds(150));

				const auto deadline =
					std::chrono::steady_clock::now() + std::chrono::seconds(5);
				bool out_open = true;
				bool err_open = true;
				while (out_open || err_open)
				{
					const auto now = std::chrono::steady_clock::now();
					if (now >= deadline)
					{
						timed_out = true;
						::kill(pid, SIGKILL);
						break;
					}
					const int rem_ms = static_cast<int>(
						std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now)
							.count()
					);
					struct pollfd pfds[2]{};
					nfds_t        nfds = 0;
					int           oi   = -1;
					int           ei   = -1;
					if (out_open)
					{
						oi            = static_cast<int>(nfds);
						pfds[nfds++]  = pollfd{out_pipe[0], POLLIN | POLLHUP, 0};
					}
					if (err_open)
					{
						ei            = static_cast<int>(nfds);
						pfds[nfds++]  = pollfd{err_pipe[0], POLLIN | POLLHUP, 0};
					}
					const int pr = ::poll(pfds, nfds, rem_ms > 0 ? rem_ms : 1);
					if (pr == 0)
					{
						timed_out = true;
						::kill(pid, SIGKILL);
						break;
					}
					if (pr < 0)
					{
						if (errno == EINTR)
							continue;
						::kill(pid, SIGKILL);
						break;
					}
					char buf[4096];
					if (oi >= 0 && (pfds[oi].revents & (POLLIN | POLLHUP | POLLERR)))
					{
						const ssize_t n = ::read(out_pipe[0], buf, sizeof(buf));
						if (n > 0)
							out_stdout.append(buf, static_cast<std::size_t>(n));
						else if (n == 0 || errno != EINTR)
							out_open = false;
					}
					if (ei >= 0 && (pfds[ei].revents & (POLLIN | POLLHUP | POLLERR)))
					{
						const ssize_t n = ::read(err_pipe[0], buf, sizeof(buf));
						if (n > 0)
							out_stderr.append(buf, static_cast<std::size_t>(n));
						else if (n == 0 || errno != EINTR)
							err_open = false;
					}
				}
				::close(out_pipe[0]);
				::close(err_pipe[0]);
				int st = 0;
				while (::waitpid(pid, &st, 0) < 0 && errno == EINTR)
				{}
				out_exit = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
			};

			struct PipeTargetCase
			{
				const char*  flag;
				std::uint8_t magic0;
				std::uint8_t magic1;
			};
			for (const PipeTargetCase& tc:
			     std::initializer_list<PipeTargetCase>{
					 {"--target=x86_64-unknown-none-elf", 0x7fu, 'E'},
					 {"--target=arm64-apple-macosx15.0", 0xcfu, 0xfau},
					 {"--target=x86_64-pc-windows-msvc", 0x64u, 0x86u},
				 })
			{
				for (bool delayed_reader: {false, true})
				{
					std::string obj_bytes;
					std::string err_json;
					int         prod_rc   = -1;
					bool        timed_out = false;
					run_stdout_pipe_with_deadline(
						{std::string(rheniumc_bin), tc.flag, "--diagnostics=json",
						 "--explain-codegen=json", "--emit-obj=/dev/stdout", src.string()},
						delayed_reader,
						obj_bytes,
						err_json,
						prod_rc,
						timed_out
					);
					EXPECT_FALSE(timed_out) << tc.flag << " delayed=" << delayed_reader;
					EXPECT_EQ(prod_rc, 0)
						<< tc.flag << " delayed=" << delayed_reader << " err=" << err_json;
					EXPECT_TRUE(is_valid_single_json_doc(err_json)) << err_json;
					EXPECT_NE(err_json.find("\"ok\":true"), std::string::npos) << err_json;
					ASSERT_GT(obj_bytes.size(), 64u)
						<< tc.flag << " delayed=" << delayed_reader;
					EXPECT_EQ(static_cast<std::uint8_t>(obj_bytes[0]), tc.magic0) << tc.flag;
					EXPECT_EQ(static_cast<std::uint8_t>(obj_bytes[1]), tc.magic1) << tc.flag;
				}
			}

			// If JSON stderr capture initialization fails (e.g. fd exhaustion via `ulimit -n`),
			// the standalone CLI MUST fail closed with a valid RFC 8259 JSON setup error instead
			// of falling back to uncaptured stderr.
			{
				const fs::path err_file = temp.Path() / "ulimit_json.err";
#if defined(__linux__)
				const char* fd_limit = "4";
#else
				const char* fd_limit = "5";
#endif
				const std::string shell_cmd =
					"(ulimit -n " + std::string(fd_limit) + "; exec '" + std::string(rheniumc_bin)
					+ "' --check --target=x86_64-unknown-none-elf "
					  "--mattr=+bogus_nonexistent_feat --diagnostics=json '"
					+ src.string() + "') >/dev/null 2>'" + err_file.string() + "'";
				const int         st   = std::system(shell_cmd.c_str());
				const int         rc3  = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
				const std::string err3 = read_bytes(err_file);
				EXPECT_EQ(rc3, 1) << err3;
				EXPECT_TRUE(is_valid_single_json_doc(err3)) << err3;
				EXPECT_NE(err3.find("\"ok\":false"), std::string::npos) << err3;
				EXPECT_NE(err3.find("stderr capture"), std::string::npos) << err3;
			}

			// Deterministic object-write failure (nonexistent directory) emits valid JSON.
			{
				int               rc4  = -1;
				const std::string cmd4 =
					"'" + std::string(rheniumc_bin)
					+ "' --diagnostics=json --emit-obj=/nonexistent/rhenium_no_dir/out.o '"
					+ src.string() + "'";
				const std::string err4 = run_capture_stderr(cmd4, rc4);
				EXPECT_EQ(rc4, 1) << err4;
				EXPECT_TRUE(is_valid_single_json_doc(err4)) << err4;
				EXPECT_NE(err4.find("\"ok\":false"), std::string::npos) << err4;
			}

#if defined(__linux__)
			// Tight virtual-memory sandbox (`ulimit -v`) with multiple functions in JSON
			// mode MUST fall back gracefully to fewer/serial verification workers instead of
			// aborting with empty stderr. Skip under ASan/TSan (multi-TiB shadow mappings).
#if !defined(__SANITIZE_ADDRESS__) && !defined(__SANITIZE_THREAD__)
			{
				bool under_clang_san = false;
#if defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(thread_sanitizer)
				under_clang_san = true;
#endif
#endif
				if (!under_clang_san)
				{
					const fs::path multi_fn_src = temp.Path() / "multi_fn_ulimit.rhn";
					WriteFile(
						multi_fn_src,
						"pub u64 f0(u64 x){return x;}\n"
						"pub u64 f1(u64 x){return x;}\n"
						"pub u64 f2(u64 x){return x;}\n"
						"pub u64 f3(u64 x){return x;}\n"
					);
					std::error_code   sz_ec;
					const auto        bin_bytes = fs::file_size(rheniumc_bin, sz_ec);
					const std::uint64_t bin_kib =
						sz_ec ? 0u : static_cast<std::uint64_t>((bin_bytes + 1023u) / 1024u);
					// Static-LLVM binaries map ~60-120 MiB of ELF segments before main();
					// keep ~56 MiB headroom above the binary image so worker thread stacks
					// still hit ENOMEM and exercise graceful serial fallback.
					const std::uint64_t vmem_kib = (bin_kib > 16384u) ? (bin_kib + 57344u) : 57344u;
					const fs::path      err_file = temp.Path() / "ulimit_v_json.err";
					const std::string   shell_cmd =
						"(ulimit -c 0; ulimit -s 8192; ulimit -v " + std::to_string(vmem_kib)
						+ "; exec '" + std::string(rheniumc_bin) + "' --check --diagnostics=json '"
						+ multi_fn_src.string() + "') >/dev/null 2>'" + err_file.string() + "'";
					const int         st   = std::system(shell_cmd.c_str());
					const int         rc5  = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
					const std::string err5 = read_bytes(err_file);
					EXPECT_EQ(rc5, 0) << err5;
					EXPECT_TRUE(is_valid_single_json_doc(err5)) << err5;
					EXPECT_NE(err5.find("\"ok\":true"), std::string::npos) << err5;
				}
			}
#endif

			// Regression for `scripts/darwin-static-llvm-flags.sh` long-form aliases
			// (`--library-directory`, `--library`, `--rpath`) when present in repo tree.
			if (fs::exists("scripts/darwin-static-llvm-flags.sh"))
			{
				const fs::path fake_zstd = temp.Path() / "libzstd.a";
				WriteFile(fake_zstd, "!<arch>\n");
				const fs::path out_file = temp.Path() / "darwin_flags.out";
				const std::string cmd_ld =
					"sh scripts/darwin-static-llvm-flags.sh --zstd-lib '" + fake_zstd.string()
					+ "' --ldflags -- "
					  "--library-directory=/opt/homebrew/opt/llvm@20/lib/c++ "
					  "--library-directory /usr/local/lib "
					  "-Wl,--library-directory=/opt/homebrew/lib "
					  "-Xlinker --library-directory -Xlinker /opt/homebrew/opt/zstd/lib "
					  "-Wl,--rpath=/opt/homebrew/opt/llvm@20/lib "
					  "-Wl,--rpath,/opt/homebrew/lib "
					  "-Wl,-search_paths_first >'"
					+ out_file.string() + "' 2>&1";
				EXPECT_EQ(std::system(cmd_ld.c_str()), 0);
				const std::string ld_out = read_bytes(out_file);
				EXPECT_EQ(ld_out.find("/opt/homebrew"), std::string::npos) << ld_out;
				EXPECT_EQ(ld_out.find("/usr/local"), std::string::npos) << ld_out;
				EXPECT_NE(ld_out.find("-Wl,-search_paths_first"), std::string::npos) << ld_out;
				EXPECT_NE(ld_out.find("__OK__"), std::string::npos) << ld_out;

				const std::string cmd_sys =
					"sh scripts/darwin-static-llvm-flags.sh --zstd-lib '" + fake_zstd.string()
					+ "' --system-libs -- "
					  "-lm -lz --library=zstd --library zstd --library=c++ --library LLVM-20 "
					  "--library-directory=/opt/homebrew/lib -lcurses >'"
					+ out_file.string() + "' 2>&1";
				EXPECT_EQ(std::system(cmd_sys.c_str()), 0);
				const std::string sys_out = read_bytes(out_file);
				EXPECT_EQ(sys_out.find("/opt/homebrew"), std::string::npos) << sys_out;
				EXPECT_EQ(sys_out.find("LLVM-20"), std::string::npos) << sys_out;
				EXPECT_EQ(sys_out.find("c++"), std::string::npos) << sys_out;
				EXPECT_NE(sys_out.find(fake_zstd.string()), std::string::npos) << sys_out;
				EXPECT_NE(sys_out.find("__OK__"), std::string::npos) << sys_out;
			}
#endif
		}

		// 6. Multi-file compilation emits ONE valid JSON doc covering all units.
		{
			const fs::path mod_a = temp.Path() / "multi_a.rhn";
			const fs::path mod_b = temp.Path() / "multi_b.rhn";
			const fs::path lib_a = temp.Path() / "libmulti.a";
			WriteFile(mod_a, "module multi_a;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n");
			WriteFile(mod_b, "module multi_b;\nimport multi_a;\npub u32 g() { return multi_a.f(2); }\n");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--static-library=" + lib_a.string(), "--diagnostics=json",
					 "--explain-proof=json", "--explain-codegen=json",
					 mod_a.string(), mod_b.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_TRUE(is_valid_single_json_doc(err.str())) << err.str();
			EXPECT_NE(err.str().find("\"explain_proof_units\":["), std::string::npos);
			EXPECT_NE(err.str().find("\"explain_codegen_units\":["), std::string::npos);
		}
	}

	TEST(CompilerCLI, EmitCertificateDefaultsToMinimalTcbUnlessAllowProverSteps)
	{
		TempDirectory  temp;
		const fs::path ok_src   = temp.Path() / "ok_cert_default.rhn";
		const fs::path ok_cert  = temp.Path() / "ok_cert_default.rhcert";
		const fs::path dom_src  = temp.Path() / "dom_cert_default.rhn";
		const fs::path dom_cert = temp.Path() / "dom_cert_default.rhcert";

		WriteFile(ok_src, R"rhn(
module cli.default_strict;

pub u32 bounded(u32 a, u32 b)
requires a <= 10
requires b <= 20
ensures result <= 30
{
    return a + b;
}
)rhn");

		WriteFile(dom_src, R"rhn(
module cli.default_dom;

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");

		// 1. `--help` advertises `--allow-prover-steps` and `--minimal-tcb` (not `--strict-kernel`).
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunCompilerCLI({"--help"}, in, out, err), 0);
			EXPECT_NE(out.str().find("--minimal-tcb"), std::string::npos) << out.str();
			EXPECT_NE(out.str().find("--allow-prover-steps"), std::string::npos) << out.str();
			EXPECT_EQ(out.str().find("--strict-kernel"), std::string::npos) << out.str();
		}

		// 2. `--emit-certificate=PATH` without `--minimal-tcb` produces a 0-domain_step cert.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--emit-certificate=" + ok_cert.string(), ok_src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(ok_cert));
			std::string load_err;
			const auto  cert = ReadProofCertificateFile(ok_cert.string(), load_err);
			ASSERT_TRUE(cert.has_value()) << load_err;
			KernelVerifyOptions strict_opts;
			strict_opts.strict_kernel = true;
			const KernelVerifyResult vr = VerifyStandaloneCertificate(*cert, strict_opts);
			EXPECT_TRUE(vr.ok);
			EXPECT_EQ(vr.domain_step_present, 0u);
		}

		// 3. Plain `--check --smt-solver=none` (no `--emit-certificate`) still succeeds.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "--smt-solver=none", dom_src.string()}, in, out, err),
				0
			) << err.str();
		}

		// 4. `--emit-certificate=PATH --smt-solver=none` fails by default because DomainStep
		//    is rejected unless `--allow-prover-steps` is passed.
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--smt-solver=none",
						"--emit-certificate=" + dom_cert.string(),
						dom_src.string(),
					},
					in,
					out,
					err
				),
				1
			);
			EXPECT_NE(err.str().find("strict kernel mode rejects"), std::string::npos) << err.str();
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--smt-solver=none",
						"--allow-prover-steps",
						"--emit-certificate=" + dom_cert.string(),
						dom_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(dom_cert));
		}

		// 5. Contradictory `--minimal-tcb` / `--strict-kernel` + `--allow-prover-steps` fails (exit 2).
		for (const char* strict_flag: {"--minimal-tcb", "--strict-kernel"})
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", strict_flag, "--allow-prover-steps", ok_src.string()},
					in,
					out,
					err
				),
				2
			) << strict_flag;
			EXPECT_NE(err.str().find("cannot be combined"), std::string::npos) << err.str();
		}

		// 6. Same-enum identity conversion (`Sparse(e)`) must emit a certificate verifiable by
		//    standalone default strict `rhenium-verify-cert` (0 DomainStep, 0 ConstantEval).
		{
			const fs::path enum_src  = temp.Path() / "same_enum.rhn";
			const fs::path enum_cert = temp.Path() / "same_enum.rhcert";
			WriteFile(enum_src, R"rhn(
module cli.same_enum;

pub enum Sparse : u32 {
    A = 0,
    B = 100000,
}

pub u32 tag_plus(Sparse e, u32 n)
requires n < 10
{
    const Sparse s = Sparse(e);
    return u32(s) == 0 ? (n + 1) : n;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--check", "--emit-certificate=" + enum_cert.string(), enum_src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(enum_cert));
			out.str("");
			err.str("");
			EXPECT_EQ(Rhenium::RunVerifyCertCLI({enum_cert.string()}, out, err), 0) << err.str();
			std::string load_err;
			const auto  cert = ReadProofCertificateFile(enum_cert.string(), load_err);
			ASSERT_TRUE(cert.has_value()) << load_err;
			KernelVerifyOptions strict_opts;
			strict_opts.strict_kernel = true;
			const KernelVerifyResult vr = VerifyStandaloneCertificate(*cert, strict_opts);
			EXPECT_TRUE(vr.ok);
			EXPECT_EQ(vr.domain_step_present, 0u);
			EXPECT_EQ(vr.constant_verified, 0u);
		}

		// 7. Imported type alias `m.target_has(x)` with colliding local function `target_has(x)`,
		//    plus ordinary imported `m.kEnable` `comptime_bool` pruning in LLVM IR.
		{
			const fs::path ifaces   = temp.Path() / "m_ifaces";
			fs::create_directories(ifaces);
			const fs::path mod_src  = temp.Path() / "m_mod.rhn";
			const fs::path mod_obj  = temp.Path() / "m_mod.o";
			const fs::path mod_rhi  = ifaces / "m_mod.rhi";
			const fs::path app_src  = temp.Path() / "m_app.rhn";
			const fs::path app_ir   = temp.Path() / "m_app.ll";
			const fs::path app_bin  = temp.Path() / "m_app_bin";
			const fs::path flag_src = temp.Path() / "m_flag.rhn";
			const fs::path flag_ir  = temp.Path() / "m_flag.ll";

			WriteFile(mod_src, R"rhn(
module m_mod;

pub type target_has = u8;
pub const bool kEnable = true;
)rhn");
			WriteFile(app_src, R"rhn(
module m_app;
import m_mod as m;

u8 target_has(u8 x) {
    return 99;
}

u8 convert_via_alias(u32 x)
requires x <= 255
{
    return m.target_has(x);
}

i32 main() {
    const u8 v = convert_via_alias(42);
    return v == 42 ? 0 : 1;
}
)rhn");
			WriteFile(flag_src, R"rhn(
module m_flag;
import m_mod as m;

target_feature("avx2") u8 avx2_only(u8 x) {
    return x;
}

pub u8 dispatch_via_imported_const(u8 x) {
    if (m.kEnable && target_has("avx2")) {
        return avx2_only(x);
    }
    return x;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"--mcpu=x86-64",
						"--emit-obj=" + mod_obj.string(),
						"--emit-interface=" + mod_rhi.string(),
						mod_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();

			err.str("");
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"-O0",
						"--mcpu=x86-64",
						"-I",
						ifaces.string(),
						"--emit-ir=" + app_ir.string(),
						app_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			{
				std::ifstream     ir_in(app_ir);
				std::ostringstream ir_buf;
				ir_buf << ir_in.rdbuf();
				const std::string ir = ir_buf.str();
				// `m.target_has(x)` MUST NOT call local `@target_has`!
				EXPECT_EQ(ir.find("call zeroext i8 @target_has("), std::string::npos) << ir;
			}

			// Ordinary imported `m.kEnable` must propagate `comptime_bool` so
			// `m.kEnable && target_has("avx2")` folds & prunes `@avx2_only` on `x86-64`!
			err.str("");
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"-O0",
						"--mcpu=x86-64",
						"-I",
						ifaces.string(),
						"--emit-obj=" + (temp.Path() / "m_flag.o").string(),
						"--emit-ir=" + flag_ir.string(),
						flag_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			{
				std::ifstream     ir_in(flag_ir);
				std::ostringstream ir_buf;
				ir_buf << ir_in.rdbuf();
				const std::string ir = ir_buf.str();
				EXPECT_EQ(ir.find("call zeroext i8 @avx2_only("), std::string::npos) << ir;
			}

			// Also link & execute: must return exit 0 (`v == 42`, NOT `99`).
			err.str("");
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"-O2",
						"--mcpu=x86-64",
						"-I",
						ifaces.string(),
						"-o",
						app_bin.string(),
						app_src.string(),
						mod_obj.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_EQ(RunCommand({app_bin.string()}), 0);
		}

		// 8. End-to-end runtime verification of `{ptr, end}` tail-slice cursors on empty (0),
		//    below-threshold (15 < 16), exact-boundary (16 == 16), above-threshold (17, 64),
		//    swapped comparisons, `== 0`/`!= 0`, multi-step updates, and nested-scope shadowing.
		{
			const fs::path tail_src = temp.Path() / "tail_cursor_rt.rhn";
			const fs::path tail_bin = temp.Path() / "tail_cursor_rt";
			WriteFile(tail_src, R"rhn(
module cli.tail_cursor_rt;

const usize kMin = 16;

usize scan_sum(const u8[] src, u8[] dst, out u64 sum_out)
requires dst.len >= src.len
{
    const u8[] sp = src;
    u8[] dp = dst[0..dst.len];
    u64 acc = 0;
    usize steps = 0;
    while (likely(sp.len >= kMin && kMin <= dp.len))
    invariant steps <= src.len
    decreases src.len - steps
    {
        // Exercise multiple updates in one iteration + nested-scope shadowing of `sp`.
        {
            const u8[] sp = dst;
            if (sp.len < kMin) {
                sum_out = 999999;
                return 0;
            }
        }
        const u8 b0 = sp[0];
        dp[0] = b0;
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
        const u8 b1 = sp[0];
        dp[0] = b1;
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
        wrapping { acc = acc + u64(b0) + u64(b1); }
        if (src.len - steps >= 2) {
            steps = steps + 2;
        } else {
            break;
        }
    }
    if (sp.len > 0 && dp.len != 0 && 0 < sp.len && sp.len <= 15) {
        dp[0] = sp[0];
        wrapping { acc = acc + u64(sp[0]); }
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
    }
    sum_out = acc;
    return sp.len <= src.len ? src.len - sp.len : src.len;
}

i32 main() {
    u8[64] in_buf;
    u8[64] out_buf;
    for (usize i = 0; i < 64; i = i + 1)
    invariant i <= 64
    decreases 64 - i
    {
        in_buf[i] = u8(i + 1);
    }

    // Case A: empty slice (`len == 0`) — must not underflow `limit_ptr`.
    u64 s0 = 123;
    const usize n0 = scan_sum(in_buf[0..0], out_buf[0..0], s0);
    if (n0 != 0 || s0 != 0) { return 1; }

    // Case B: `len == 15 < 16` — main loop skipped, tail takes 1 byte (`in_buf[0] == 1`).
    u64 s15 = 0;
    const usize n15 = scan_sum(in_buf[0..15], out_buf[0..15], s15);
    if (n15 != 1 || s15 != 1 || out_buf[0] != 1) { return 2; }

    // Case C: `len == 16 == kMin` — main loop runs once (2 bytes: 1+2=3), tail takes 1 byte (3) -> 3 bytes, sum 6.
    u64 s16 = 0;
    const usize n16 = scan_sum(in_buf[0..16], out_buf[0..16], s16);
    if (n16 != 3 || s16 != 6 || out_buf[0] != 1 || out_buf[1] != 2 || out_buf[2] != 3) { return 3; }

    // Case D: `len == 64` — main loop runs 25 times (50 bytes -> rem 14), tail takes 1 byte -> 51 bytes!
    // Sum 1..51 = 51 * 52 / 2 = 1326.
    u64 s64 = 0;
    const usize n64 = scan_sum(in_buf[0..64], out_buf[0..64], s64);
    if (n64 != 51 || s64 != 1326 || out_buf[50] != 51) { return 4; }

    return 0;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"-O3", "--mcpu=x86-64-v3", "-o", tail_bin.string(), tail_src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
			EXPECT_EQ(RunCommand({tail_bin.string()}), 0);
		}

		// 9. Round-5 regressions:
		//    - Identity-only zero-obligation module rejected by default strict `--emit-certificate`
		//      (preventing creation of a cert that default `rhenium-verify-cert` would reject),
		//      while `--allow-prover-steps` emits + verifies cleanly on both tools.
		//    - Outer `defer` reading `sp.len` + early `return` inside inner scope shadowing `sp`
		//      resolves the exact outer `sp` at runtime.
		{
			const fs::path id_src  = temp.Path() / "id_only.rhn";
			const fs::path id_cert = temp.Path() / "id_only.rhcert";
			WriteFile(id_src, "module cli.id_only;\npub u32 id(u32 x) { return x; }\n");
			{
				std::istringstream in;
				std::ostringstream out;
				std::ostringstream err;
				EXPECT_EQ(
					RunCompilerCLI(
						{"--check", "--emit-certificate=" + id_cert.string(), id_src.string()},
						in,
						out,
						err
					),
					1
				);
				EXPECT_NE(err.str().find("zero proof obligations"), std::string::npos) << err.str();
				EXPECT_FALSE(fs::exists(id_cert));
			}
			{
				std::istringstream in;
				std::ostringstream out;
				std::ostringstream err;
				ASSERT_EQ(
					RunCompilerCLI(
						{
							"--check",
							"--allow-prover-steps",
							"--emit-certificate=" + id_cert.string(),
							id_src.string(),
						},
						in,
						out,
						err
					),
					0
				) << err.str();
				ASSERT_TRUE(fs::exists(id_cert));
				out.str("");
				err.str("");
				EXPECT_EQ(
					Rhenium::RunVerifyCertCLI({"--allow-prover-steps", id_cert.string()}, out, err),
					0
				) << err.str();
			}

			const fs::path defer_src = temp.Path() / "defer_shadow_rt.rhn";
			const fs::path defer_bin = temp.Path() / "defer_shadow_rt";
			WriteFile(defer_src, R"rhn(
module cli.defer_shadow_rt;

const usize IDX = 3;

union Box {
    usize A;
    u8 B;
};

usize probe_defer(const u8[] outer_s, const u8[] inner_s, out usize outer_seen) {
    const u8[] sp = outer_s;
    defer {
        outer_seen = sp.len;
    }
    {
        const u8[] sp = inner_s;
        if (sp.len >= 4) {
            sp = sp[1..sp.len];
        }
        return sp.len;
    }
}

void probe_global_defer(const u8[] a, usize n, out u8 o)
requires a.len >= 4
{
    o = 0;
    defer {
        o = a[IDX];
    }
    {
        usize IDX = n;
        if (IDX > 100) {
            return;
        }
    }
}

void probe_match_defer(Box b, const u8[] a, usize n, out u8 o)
requires a.len >= 4
{
    o = 0;
    match b {
        .A(x) => {
            if (x < a.len) {
                defer {
                    o = a[x];
                }
                {
                    usize x = n;
                    if (x > 100) {
                        return;
                    }
                }
            }
        }
        .B(v) => {
            o = v;
        }
    }
}

i32 main() {
    u8[20] a;
    u8[10] b;
    for (usize i = 0; i < 20; i = i + 1)
    invariant i <= 20
    decreases 20 - i
    {
        a[i] = u8(i + 10);
    }
    usize seen = 0;
    const usize ret = probe_defer(a[0..20], b[0..10], seen);
    if (ret != 9 || seen != 20) { return 1; }

    u8 g_out = 0;
    probe_global_defer(a[0..4], 99999, g_out);
    if (g_out != 13) { return 2; }

    u8 m_out = 0;
    const Box bx = Box.A(2);
    probe_match_defer(bx, a[0..4], 99999, m_out);
    if (m_out != 12) { return 3; }

    return 0;
}
)rhn");
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI({"-O2", "-o", defer_bin.string(), defer_src.string()}, in, out, err),
				0
			) << err.str();
			EXPECT_EQ(RunCommand({defer_bin.string()}), 0);
		}
	}

	TEST(RheniumCompilerCLI, RejectsRemovedStdCoreImportWhenFlatStdIsAvailable)
	{
		TempDirectory temp;
		const fs::path ifaces_dir = temp.Path() / "ifaces";
		fs::create_directories(ifaces_dir);
		const fs::path fmt_src = temp.Path() / "fmt.rhn";
		WriteFile(
			fmt_src,
			"module std.fmt;\n"
			"pub u64 identity_u64(u64 x) { return x; }\n"
		);
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{"--emit-obj=" + (temp.Path() / "std.fmt.o").string(),
					 "--emit-interface=" + (ifaces_dir / "std.fmt.rhi").string(),
					 fmt_src.string()},
					in,
					out,
					err
				),
				0
			) << err.str();
		}

		// Positive: flat `import std.fmt;` resolves cleanly.
		const fs::path ok_src = temp.Path() / "use_flat_std.rhn";
		WriteFile(
			ok_src,
			"module user_ok;\n"
			"import std.fmt;\n"
			"pub u64 run(u64 x) { return fmt.identity_u64(x); }\n"
		);
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI({"--check", "-I", ifaces_dir.string(), ok_src.string()}, in, out, err),
				0
			) << err.str();
		}

		// Negative: legacy `import std.core.fmt;` must fail cleanly when only flat `std.*` exists.
		const fs::path bad_src = temp.Path() / "use_removed_std_core.rhn";
		WriteFile(
			bad_src,
			"module user_bad;\n"
			"import std.core.fmt;\n"
			"pub u64 run(u64 x) { return fmt.identity_u64(x); }\n"
		);
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_NE(
				RunCompilerCLI({"--check", "-I", ifaces_dir.string(), bad_src.string()}, in, out, err),
				0
			);
			EXPECT_NE(err.str().find("cannot find module interface"), std::string::npos) << err.str();
		}
	}
}  // namespace
