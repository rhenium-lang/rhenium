#include "FormatterCLI.h"

#include <gtest/gtest.h>
#include <sys/stat.h>
#include <unistd.h>

#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using Rhenium::Native::RunFormatterCLI;

	class TempDirectory
	{
	public:
		TempDirectory()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'f', 'o', 'r', 'm', 'a', 't',
			                          '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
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
		ASSERT_TRUE(output) << path;
		output << text;
		ASSERT_TRUE(output.good());
	}

	std::string ReadFile(const fs::path& path)
	{
		std::ifstream input(path, std::ios::binary);
		return {std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
	}

	TEST(FormatterCLI, FormatsStandardInputAndShowsHelp)
	{
		std::istringstream input("i32 main(){return 0i32;}");
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunFormatterCLI({"-"}, input, output, error), 0);
		EXPECT_EQ(output.str(), "i32 main() {\n    return 0i32;\n}\n");
		EXPECT_TRUE(error.str().empty());

		std::istringstream empty;
		output.str("");
		EXPECT_EQ(RunFormatterCLI({"--help"}, empty, output, error), 0);
		EXPECT_NE(output.str().find("--line-length"), std::string::npos);
	}

	TEST(FormatterCLI, RejectsInvalidInvocationWithoutTouchingFiles)
	{
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunFormatterCLI({}, input, output, error), 2);
		EXPECT_NE(error.str().find("no input files"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunFormatterCLI({"--unknown", "file.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("unknown option"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunFormatterCLI({"--in-place", "--check", "file.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("mutually exclusive"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunFormatterCLI({"a.rhn", "b.rhn"}, input, output, error), 2);
		EXPECT_NE(error.str().find("multiple inputs"), std::string::npos);

		error.str("");
		EXPECT_EQ(RunFormatterCLI({"--files="}, input, output, error), 2);
		EXPECT_NE(error.str().find("non-empty path"), std::string::npos);

		error.str("");
		EXPECT_EQ(
			RunFormatterCLI({"--files", "/definitely/missing/files.txt"}, input, output, error),
			1
		);
		EXPECT_NE(error.str().find("cannot open file list"), std::string::npos);
	}

	TEST(FormatterCLI, CheckModeHasStableExitStatus)
	{
		TempDirectory  temp;
		const fs::path clean = temp.Path() / "clean.rhn";
		const fs::path dirty = temp.Path() / "dirty file.rhn";
		WriteFile(clean, "i32 main() {\n    return 0i32;\n}\n");
		WriteFile(dirty, "i32 main(){return 0i32;}");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunFormatterCLI({"--check", clean.string()}, input, output, error), 0);
		EXPECT_TRUE(error.str().empty());

		EXPECT_EQ(RunFormatterCLI({"--check", dirty.string()}, input, output, error), 1);
		EXPECT_NE(error.str().find("needs formatting"), std::string::npos);
		EXPECT_EQ(ReadFile(dirty), "i32 main(){return 0i32;}");
	}

	TEST(FormatterCLI, InPlaceFormattingIsAtomicAndPreservesPermissions)
	{
		TempDirectory  temp;
		const fs::path source = temp.Path() / "program.rhn";
		WriteFile(source, "i32 main(){return 0i32;}");
		ASSERT_EQ(chmod(source.c_str(), 0751), 0);
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunFormatterCLI({"--in-place", source.string()}, input, output, error), 0);
		EXPECT_EQ(ReadFile(source), "i32 main() {\n    return 0i32;\n}\n");
		struct stat metadata{};
		ASSERT_EQ(stat(source.c_str(), &metadata), 0);
		EXPECT_EQ(metadata.st_mode & static_cast<mode_t>(0777), static_cast<mode_t>(0751));
		EXPECT_TRUE(output.str().empty());
		EXPECT_TRUE(error.str().empty());
	}

	TEST(FormatterCLI, FileListsAcceptPathsWithSpaces)
	{
		TempDirectory  temp;
		const fs::path first  = temp.Path() / "first source.rhn";
		const fs::path second = temp.Path() / "second source.rhn";
		const fs::path list   = temp.Path() / "sources.txt";
		WriteFile(first, "i32 first(){return 1i32;}");
		WriteFile(second, "i32 second(){return 2i32;}");
		WriteFile(list, first.string() + "\n" + second.string() + "\n");
		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(
			RunFormatterCLI({"--in-place", "--files", list.string()}, input, output, error),
			0
		);
		EXPECT_NE(ReadFile(first).find("i32 first() {"), std::string::npos);
		EXPECT_NE(ReadFile(second).find("i32 second() {"), std::string::npos);
	}

	TEST(FormatterCLI, ParseFailuresUseSourceAwareDiagnostics)
	{
		std::istringstream input("i32 main() {\n    return 0i32\n}\n");
		std::ostringstream output;
		std::ostringstream error;
		EXPECT_EQ(RunFormatterCLI({"-"}, input, output, error), 1);
		EXPECT_NE(error.str().find("<stdin>:3:1: error[parser]:"), std::string::npos);
		EXPECT_NE(error.str().find("^"), std::string::npos);
		EXPECT_TRUE(output.str().empty());
	}
}  // namespace
