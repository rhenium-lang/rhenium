#include "Compiler.h"
#include "Source.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium::Native;

	std::string TemporaryPath()
	{
		std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm',
		                          '-', 't', 'e', 's', 't', '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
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

	TEST(NativeCompiler, EmitsLinksAndRunsANativeExecutable)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "augmented.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    var i32 value = 1i32;
    value += 2i32;
    return value;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.object_emitted);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 3);
		std::remove(output.c_str());
	}

	TEST(NativeCompiler, RangeForIsALoweredPointerLoopWithoutIteratorRuntime)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "range_for.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
const u8[3] values = b"\x01\x02\x03";

i32 main() {
    var u8 total = 0u8;
    for (u8 value in values) {
        total += value;
    }
    return i32(total);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(result.llvm_ir.find("iterator"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 6);
		std::remove(output.c_str());
	}

	TEST(NativeCompiler, NeverEmitsUncheckedMemoryAccess)
	{
		const std::string object = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "unsafe_index.rhn";
		options.object_path  = object;
		options.link         = false;
		CompileResult result = Compiler().Compile(
			R"rhn(
u8 unchecked(const u8[] input, usize index) {
    return input[index];
}
)rhn",
			options
		);
		EXPECT_TRUE(HasErrors(result.diagnostics));
		EXPECT_FALSE(result.object_emitted);
		EXPECT_TRUE(result.llvm_ir.empty());
		std::remove(object.c_str());
	}

	TEST(NativeCompiler, PostfixArrayDimensionsApplyLeftToRight)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "postfix_arrays.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    var u8[4][64] matrix;
    matrix[63][3] = 7;
    return i32(matrix[63][3]);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		EXPECT_NE(result.llvm_ir.find("alloca [64 x [4 x i8]]"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 7);
		std::remove(output.c_str());
	}

	TEST(NativeCompiler, LocalArraysPreserveStorageAndCopySemantics)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "local_arrays.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    const u8[3] original = b"abc";
    var u8[3] copy = original;
    var u8[3] assigned;
    assigned = copy;
    assigned[1usize] = b'z';
    return i32(assigned[1usize]);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		EXPECT_NE(result.llvm_ir.find("alloca [3 x i8]"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 122);
		std::remove(output.c_str());
	}

	TEST(NativeCompiler, EmitsAnAArch64ObjectWithoutUsingTheHostTargetInitializer)
	{
		const std::string object = TemporaryPath();
		CompileOptions    options;
		options.input_name    = "cross_target.rhn";
		options.object_path   = object;
		options.target_triple = "aarch64-unknown-linux-gnu";
		options.link          = false;
		CompileResult result  = Compiler().Compile(
            R"rhn(
i32 value() {
    return 7i32;
}
)rhn",
            options
        );
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		EXPECT_TRUE(result.object_emitted);
		EXPECT_FALSE(result.executable_linked);
		std::remove(object.c_str());
	}

	TEST(NativeCompiler, LowersLookupTablesAndMatchWithoutRuntimeWork)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "lut_match.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
const u8[8] mapping = lut(default = 9u8) {
    1usize..=3usize => 4u8..=6u8;
    7usize => 8u8;
};

i32 main() {
    const u8 selected = mapping[2usize];
    match selected {
        5u8 => { return 17i32; }
        _ => { return 1i32; }
    }
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		EXPECT_NE(result.llvm_ir.find("@mapping"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 17);
		std::remove(output.c_str());
	}
}  // namespace
