#include "Compiler.h"
#include "Source.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <fstream>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium::Native;

	struct Example
	{
		const char* name;
		int         expected_status;
	};

	std::string Read(const std::string& path)
	{
		std::ifstream input(path, std::ios::binary);
		EXPECT_TRUE(input.is_open()) << path;
		return std::string(std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>());
	}

	std::string TemporaryPath()
	{
		std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'e', 'x', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
		const int         descriptor = mkstemp(pattern.data());
		EXPECT_GE(descriptor, 0);
		if (descriptor >= 0)
			close(descriptor);
		return pattern.data();
	}

	int RunExecutable(const std::string& path)
	{
		const pid_t child = fork();
		if (child == 0)
		{
			execl(path.c_str(), path.c_str(), nullptr);
			_exit(127);
		}
		if (child < 0)
			return -1;
		int status = 0;
		if (waitpid(child, &status, 0) < 0 || !WIFEXITED(status))
			return -1;
		return WEXITSTATUS(status);
	}

	TEST(NativeExamples, CompileLinkAndRun)
	{
		const Example examples[] = {
			{           "gcd.rhn",   6},
			{     "fibonacci.rhn",  55},
			{"wildcard_match.rhn",   0},
			{    "mini_regex.rhn",   0},
			{         "crc32.rhn",  38},
			{ "utf8_validate.rhn",   0},
			{ "binary_search.rhn",   4},
			{         "fnv1a.rhn",   0},
			{    "bit_fields.rhn",  86},
			{ "parse_decimal.rhn", 255},
		};

		std::size_t contract_count  = 0;
		std::size_t invariant_count = 0;
		for (const Example& example: examples)
		{
			SCOPED_TRACE(example.name);
			const std::string source_path = std::string("examples/native/") + example.name;
			const std::string output_path = TemporaryPath();
			CompileOptions    options;
			options.input_name       = source_path;
			options.output_path      = output_path;
			options.strict_proofs    = true;
			const std::string source = Read(source_path);
			for (std::size_t offset = 0;
			     (offset = source.find("requires ", offset)) != std::string::npos;
			     ++offset)
				++contract_count;
			for (std::size_t offset = 0;
			     (offset = source.find("invariant ", offset)) != std::string::npos;
			     ++offset)
				++invariant_count;
			CompileResult result = Compiler().Compile(source, options);
			for (const Diagnostic& diagnostic: result.diagnostics)
				EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
					<< FormatDiagnostic(diagnostic, source_path);
			ASSERT_TRUE(result.object_emitted);
			ASSERT_TRUE(result.executable_linked);
			EXPECT_EQ(RunExecutable(output_path), example.expected_status);
			std::remove(output_path.c_str());
		}
		EXPECT_GE(contract_count, 8u);
		EXPECT_GE(invariant_count, 1u);
	}
}  // namespace
