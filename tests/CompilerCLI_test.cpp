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

		output.str("");
		EXPECT_EQ(RunCompilerCLI({}, input, output, error), 2);
		EXPECT_NE(error.str().find("Usage:"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--unknown", "input.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("unknown option"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunCompilerCLI({"a.rhn", "b.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("exactly one"), std::string::npos);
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
		const fs::path library = temp.Path() / "libanswer.so";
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
}  // namespace
