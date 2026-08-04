#include "Compiler.h"
#include "Formatter.h"
#include "Lexer.h"
#include "Parser.h"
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
		const char* expected_stdout = "";
		const char* expected_stderr = "";
	};

	struct CapturedExecution
	{
		int         status = -1;
		std::string standard_output;
		std::string standard_error;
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

	std::string ReadDescriptor(int descriptor)
	{
		std::string result;
		char        buffer[256];
		for (;;)
		{
			const ssize_t count = read(descriptor, buffer, sizeof(buffer));
			if (count <= 0)
				break;
			result.append(buffer, static_cast<std::size_t>(count));
		}
		return result;
	}

	CapturedExecution RunExecutable(const std::string& path)
	{
		int output_pipe[2] = {-1, -1};
		int error_pipe[2]  = {-1, -1};
		EXPECT_EQ(pipe(output_pipe), 0);
		EXPECT_EQ(pipe(error_pipe), 0);
		const pid_t child = fork();
		if (child == 0)
		{
			close(output_pipe[0]);
			close(error_pipe[0]);
			dup2(output_pipe[1], STDOUT_FILENO);
			dup2(error_pipe[1], STDERR_FILENO);
			close(output_pipe[1]);
			close(error_pipe[1]);
			execl(path.c_str(), path.c_str(), nullptr);
			_exit(127);
		}
		CapturedExecution result;
		if (child < 0)
			return result;
		close(output_pipe[1]);
		close(error_pipe[1]);
		result.standard_output = ReadDescriptor(output_pipe[0]);
		result.standard_error  = ReadDescriptor(error_pipe[0]);
		close(output_pipe[0]);
		close(error_pipe[0]);
		int status = 0;
		if (waitpid(child, &status, 0) >= 0 && WIFEXITED(status))
			result.status = WEXITSTATUS(status);
		return result;
	}

	TEST(RheniumExamples, CompileLinkAndRun)
	{
		const char*   base64_stdout = "Umhlbml1bSBjb250cmFjdHMgKyBMTFZNISEh\n"
									  "Rhenium contracts + LLVM!!!\n";
		const char*   base64_stderr = "base64 round trip ok\n";
		const Example examples[]    = {
            {"gcd.rhn", 6},
            {"fibonacci.rhn", 55},
            {"wildcard_match.rhn", 0},
            {"mini_regex.rhn", 0},
            {"crc32.rhn", 38},
            {"utf8_validate.rhn", 0},
            {"binary_search.rhn", 4},
            {"fnv1a.rhn", 0},
            {"base64_codec.rhn", 0, base64_stdout, base64_stderr},
            {"parse_decimal.rhn", 255},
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
			const std::string source = Read(source_path);
			TokenBuffer       tokens = Lexer(source).Lex();
			ParseResult       parsed = Parser(tokens).ParseModule();
			ASSERT_FALSE(HasErrors(tokens.diagnostics));
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			ASSERT_NE(parsed.module, nullptr);
			EXPECT_EQ(Formatter().Format(tokens, *parsed.module), source)
				<< "example source must remain canonically formatted";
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
					<< FormatDiagnostic(diagnostic, source_path, source);
			ASSERT_TRUE(result.object_emitted);
			ASSERT_TRUE(result.executable_linked);
			const CapturedExecution execution = RunExecutable(output_path);
			EXPECT_EQ(execution.status, example.expected_status);
			EXPECT_EQ(execution.standard_output, example.expected_stdout);
			EXPECT_EQ(execution.standard_error, example.expected_stderr);
			std::remove(output_path.c_str());
		}
		EXPECT_GE(contract_count, 8u);
		EXPECT_GE(invariant_count, 1u);
	}
}  // namespace
