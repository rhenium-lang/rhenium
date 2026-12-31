#include "Compiler.h"
#include "Formatter.h"
#include "Lexer.h"
#include "Literals.h"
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
	using namespace Rhenium;

	struct Example
	{
		const char* name;
		int         expected_status;
		const char* expected_stdout        = "";
		const char* expected_stderr        = "";
		bool        expected_stdout_prefix = false;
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

	bool HasErrorContaining(const std::vector<Diagnostic>& diagnostics, const std::string& text)
	{
		for (const Diagnostic& diagnostic: diagnostics)
			if (diagnostic.severity == DiagnosticSeverity::Error
			    && diagnostic.message.find(text) != std::string::npos)
				return true;
		return false;
	}

	TEST(RheniumExamples, CompileLinkAndRun)
	{
		const char*   base64_stdout = "Umhlbml1bSBjb250cmFjdHMgKyBMTFZNISEh\n"
									  "Rhenium contracts + LLVM!!!\n";
		const char*   base64_stderr = "base64 round trip ok\n";
		const Example examples[]    = {
            {"gcd.rhn", 0},
            {"crc32.rhn", 0},
            {"utf8_validate.rhn", 0},
            {"binary_search.rhn", 0},
            {"base64_codec.rhn", 0, base64_stdout, base64_stderr},
            {"parse_decimal.rhn", 0},
            {"n_choose_k.rhn", 0},
            {"gregorian_to_julian_day.rhn", 0},
            {"floating_point.rhn", 0},
            {"tlv_packet.rhn", 0},
            {"chacha20_poly1305.rhn", 0, "PASS: RFC 8439 ChaCha20-Poly1305 (verified vectors + ", "", true},
        };

		std::size_t contract_count = 0;
		for (const Example& example: examples)
		{
			SCOPED_TRACE(example.name);
			const std::string source_path = std::string("examples/") + example.name;
			const std::string output_path = TemporaryPath();
			CompileOptions    options;
			options.input_name       = source_path;
			options.output_path      = output_path;
			const std::string source = Read(source_path);
			ParseResult       parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			ASSERT_NE(parsed.module, nullptr);
			EXPECT_EQ(Formatter().Format(source, *parsed.module), source)
				<< "example source must remain canonically formatted";
			for (std::size_t offset = 0;
			     (offset = source.find("requires ", offset)) != std::string::npos;
			     ++offset)
				++contract_count;
			CompileResult result = Compiler().Compile(source, options);
			for (const Diagnostic& diagnostic: result.diagnostics)
				EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
					<< FormatDiagnostic(diagnostic, source_path, source);
			ASSERT_TRUE(result.object_emitted);
			ASSERT_TRUE(result.executable_linked);
			const CapturedExecution execution = RunExecutable(output_path);
			EXPECT_EQ(execution.status, example.expected_status);
			if (example.expected_stdout_prefix)
			{
				EXPECT_EQ(execution.standard_output.rfind(example.expected_stdout, 0), 0u)
					<< execution.standard_output;
				EXPECT_NE(execution.standard_output.find(" dispatch)\n"), std::string::npos)
					<< execution.standard_output;
			}
			else
			{
				EXPECT_EQ(execution.standard_output, example.expected_stdout);
			}
			EXPECT_EQ(execution.standard_error, example.expected_stderr);
			std::remove(output_path.c_str());
		}
		EXPECT_GE(contract_count, 8u);
	}

	TEST(RheniumExamples, UsesIntegerSuffixOnlyForAnIntentionalConversionSourceWidth)
	{
		const char* examples[] = {
			"base64_codec.rhn",
			"binary_search.rhn",
			"crc32.rhn",
			"floating_point.rhn",
			"foreign_exports.rhn",
			"gcd.rhn",
			"gregorian_to_julian_day.rhn",
			"n_choose_k.rhn",
			"parse_decimal.rhn",
			"tlv_packet.rhn",
			"utf8_validate.rhn",
		};
		std::vector<std::string> suffixed_literals;
		for (const char* example: examples)
		{
			const std::string source = Read(std::string("examples/") + example);
			Lexer             lexer(source);
			for (;;)
			{
				const Token token = lexer.Next();
				if (token.kind == TokenKind::End)
					break;
				if (token.kind != TokenKind::Integer)
					continue;
				const ParsedIntegerLiteral literal = ParseIntegerLiteral(token.text);
				ASSERT_TRUE(literal.valid) << example << ": " << token.text;
				if (!literal.suffix.empty())
					suffixed_literals.push_back(
						std::string(example) + ":" + std::string(token.text)
					);
			}
			EXPECT_TRUE(lexer.TakeDiagnostics().empty()) << example;
		}

		EXPECT_EQ(suffixed_literals, std::vector<std::string>({"floating_point.rhn:7u32"}));
	}

	TEST(RheniumExamples, GregorianJulianDayRejectsInvalidDatesAtCompileTime)
	{
		const std::string original = Read("examples/gregorian_to_julian_day.rhn");
		struct InvalidDate
		{
			const char* valid_call;
			const char* invalid_call;
			const char* expected_error;
		};
		const InvalidDate invalid_dates[] = {
			{     "gregorian_to_julian_day(1, 1, 1)",     "gregorian_to_julian_day(0, 1, 1)", "cannot establish refinement predicate"},
			{  "gregorian_to_julian_day(1970, 1, 1)",  "gregorian_to_julian_day(1970, 0, 1)",                 "provably always false"},
			{  "gregorian_to_julian_day(2000, 1, 1)", "gregorian_to_julian_day(2000, 13, 1)", "cannot establish refinement predicate"},
			{"gregorian_to_julian_day(1582, 10, 15)", "gregorian_to_julian_day(1582, 10, 0)",                 "provably always false"},
			{ "gregorian_to_julian_day(2024, 2, 29)", "gregorian_to_julian_day(2023, 2, 29)",             "cannot establish contract"},
			{  "gregorian_to_julian_day(1900, 3, 1)", "gregorian_to_julian_day(1900, 4, 31)",             "cannot establish contract"},
		};

		for (const InvalidDate& invalid: invalid_dates)
		{
			SCOPED_TRACE(invalid.invalid_call);
			std::string source   = original;
			const auto  position = source.find(invalid.valid_call);
			ASSERT_NE(position, std::string::npos);
			source.replace(position, std::string(invalid.valid_call).size(), invalid.invalid_call);
			CompileOptions options;
			options.input_name = "gregorian_to_julian_day_invalid.rhn";
			options.check_only = true;
			const CompileResult result = Compiler().Compile(source, options);
			EXPECT_TRUE(HasErrorContaining(result.diagnostics, invalid.expected_error));
			EXPECT_FALSE(result.object_emitted);
			EXPECT_FALSE(result.executable_linked);
		}
	}
}  // namespace
