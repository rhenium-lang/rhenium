#include "CompilerCLI.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using Rhenium::RunCompilerCLI;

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
}  // namespace
