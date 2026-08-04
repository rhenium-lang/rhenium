#include "CompilerCLI.h"

#include <gtest/gtest.h>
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
	using Rhenium::Native::RunCompilerCLI;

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

	TEST(CompilerCLI, HelpAndInvocationErrorsHaveDistinctExitStatus)
	{
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunCompilerCLI({"--help"}, input, output, error), 0);
		EXPECT_NE(output.str().find("--emit-ir"), std::string::npos);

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
		EXPECT_NE(output.str().find("define i32 @main"), std::string::npos);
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
}  // namespace
