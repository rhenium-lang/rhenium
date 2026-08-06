#include "Compiler.h"
#include "Formatter.h"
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
            {"n_choose_k.rhn", 0},
            {"gregorian_to_julian_day.rhn", 0},
            {"floating_point.rhn", 0},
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
			EXPECT_EQ(execution.standard_output, example.expected_stdout);
			EXPECT_EQ(execution.standard_error, example.expected_stderr);
			std::remove(output_path.c_str());
		}
		EXPECT_GE(contract_count, 8u);
	}

	TEST(RheniumExamples, GregorianJulianDayRejectsInvalidDatesAtCompileTime)
	{
		const std::string original = Read("examples/gregorian_to_julian_day.rhn");
		struct InvalidDate
		{
			const char* valid_call;
			const char* invalid_call;
		};
		const InvalidDate invalid_dates[] = {
		    {"gregorian_to_julian_day(1u32, 1u8, 1u8)",
		     "gregorian_to_julian_day(0u32, 1u8, 1u8)"},
		    {"gregorian_to_julian_day(1970u32, 1u8, 1u8)",
		     "gregorian_to_julian_day(1970u32, 0u8, 1u8)"},
		    {"gregorian_to_julian_day(2000u32, 1u8, 1u8)",
		     "gregorian_to_julian_day(2000u32, 13u8, 1u8)"},
		    {"gregorian_to_julian_day(1582u32, 10u8, 15u8)",
		     "gregorian_to_julian_day(1582u32, 10u8, 0u8)"},
		    {"gregorian_to_julian_day(2024u32, 2u8, 29u8)",
		     "gregorian_to_julian_day(2023u32, 2u8, 29u8)"},
		    {"gregorian_to_julian_day(1900u32, 3u8, 1u8)",
		     "gregorian_to_julian_day(1900u32, 4u8, 31u8)"},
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
			EXPECT_TRUE(HasErrorContaining(result.diagnostics, "cannot establish contract"));
			EXPECT_FALSE(result.object_emitted);
			EXPECT_FALSE(result.executable_linked);
		}
	}
}  // namespace
