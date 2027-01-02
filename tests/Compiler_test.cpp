#include "Compiler.h"
#include "Source.h"

#include <gtest/gtest.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium;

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

	struct CapturedExecution
	{
		int         status = -1;
		std::string standard_output;
		std::string standard_error;
	};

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

	CapturedExecution RunExecutableCaptured(const std::string& path)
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

	TEST(RheniumCompiler, EmitsLinksAndRunsANativeExecutable)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "augmented.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    i32 value = 1i32;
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
		ASSERT_TRUE(result.linked_output_emitted);
		EXPECT_EQ(result.llvm_ir.find("declare i64 @write"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 3);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, ContextualIntegerLiteralsCompileAndRunNatively)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "contextual-integers.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
bool is_gregorian_leap_year(u32 year) {
    return year % 400 == 0 || year % 4 == 0 && year % 100 != 0;
}

i32 main() {
    u32 year = 2000;
    u32 total = (1 + 2) + (3 + 4);
    return is_gregorian_leap_year(year) && total == 10 ? 0 : 1;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.linked_output_emitted);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, LowersForwardAndBackwardGotoToNativeControlFlow)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "goto.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    i32 value = 0i32;
again:
    wrapping {
        value += 1i32;
    }
    if (value < 3i32) {
        goto again;
    }
    goto done;
    value = 99i32;
done:
    return value;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 3);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, LowersEveryAugmentedAssignmentAtTheDeclaredWidth)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "augmented_matrix.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 main() {
    u32 value = 10u32;
    wrapping {
        value += 6u32;
        value -= 1u32;
        value *= 3u32;
        value /= 5u32;
        value %= 7u32;
        value |= 8u32;
        value &= 14u32;
        value ^= 3u32;
        value <<= 1u8;
        value >>= 2u8;
        return i32(value);
    }
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 4);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, ExecutesWrappingArithmeticModuloTheDeclaredWidth)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "wrapping.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
u8 wrap_once() {
    u8 value = 255u8;
    wrapping {
        value += 1u8;
    }
    return value;
}

u8 wrap_signed_division() {
    i8 minimum = -127i8;
    wrapping {
        minimum -= 1i8;
        return u8(minimum / -1i8);
    }
}

i32 main() {
    if (wrap_once() != 0u8) {
        return 1i32;
    }
    return wrap_signed_division() == 128u8 ? 0i32 : 2i32;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(
            R"rhn(
u8 wrap_once() {
    u8 value = 255u8;
    wrapping {
        value += 1u8;
    }
    return value;
}

u8 wrap_signed_division() {
    i8 minimum = -127i8;
    wrapping {
        minimum -= 1i8;
        return u8(minimum / -1i8);
    }
}

i32 main() {
    if (wrap_once() != 0u8) {
        return 1i32;
    }
    return wrap_signed_division() == 128u8 ? 0i32 : 2i32;
}
)rhn",
            unoptimized
        );
		EXPECT_NE(unopt.llvm_ir.find("add i8"), std::string::npos);
		EXPECT_EQ(unopt.llvm_ir.find("add nuw i8"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, DiscardsNonVoidExpressionStatementResults)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "discarded_results.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 side_effect_value() {
    return 91i32;
}

i32 main() {
    side_effect_value();
    side_effect_value();
    return 3i32;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 3);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, HostedIoWritesBytesAndPrintsLines)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "hosted_io.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
isize emit(const u8[] text) {
    return write_stdout(text);
}

void emit_error_line(const u8[] text) {
    eprint(text);
}

i32 main() {
    if (emit(b"out") != 3isize) {
        return 1i32;
    }
    print(b"line");
    if (write_stderr(b"err") != 3isize) {
        return 2i32;
    }
    emit_error_line(b"problem");
    return 0i32;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		const CapturedExecution execution = RunExecutableCaptured(output);
		EXPECT_EQ(execution.status, 0);
		EXPECT_EQ(execution.standard_output, "outline\n");
		EXPECT_EQ(execution.standard_error, "errproblem\n");
		EXPECT_NE(result.llvm_ir.find("@write("), std::string::npos);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, RangeForIsALoweredPointerLoopWithoutIteratorRuntime)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "range_for.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
const u8[3] values = b"\x01\x02\x03";

i32 main() {
    u8 total = 0u8;
    for (u8 value in values) {
        wrapping {
            total += value;
        }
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

	TEST(RheniumCompiler, CForLowersContinueThroughIterationAndBreakToExit)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "c_for.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
u8 c_for_storage(usize count)
requires count > 0usize
{
    bool once = true;
    for (u8[count] values; once; once = false) {
        values[0usize] = 7u8;
    }
    return 7u8;
}

i32 main() {
    u32 total = 0u32;
    for (u32 index = 0u32; index < 10u32; index += 1u32) {
        if (index == 2u32) { continue; }
        if (index == 8u32) { break; }
        wrapping { total += index; }
    }
    for (;;) { break; }
    if (c_for_storage(32usize) != 7u8) { return 2i32; }
    return total == 26u32 ? 0i32 : 1i32;
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("cfor.cond"), std::string::npos);
		EXPECT_NE(unopt.llvm_ir.find("cfor.iter"), std::string::npos);
		EXPECT_NE(unopt.llvm_ir.find("call ptr @calloc"), std::string::npos);
		EXPECT_NE(unopt.llvm_ir.find("call void @free"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, NeverEmitsUncheckedMemoryAccess)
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

	TEST(RheniumCompiler, PostfixArrayDimensionsApplyLeftToRight)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "postfix_arrays.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
i32 main() {
    u8[4][64] matrix;
    matrix[63][3] = 7;
    return i32(matrix[63][3]);
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("alloca [64 x [4 x i8]]"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 7);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, LocalArraysPreserveStorageAndCopySemantics)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "local_arrays.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
i32 main() {
    const u8[3] original = b"abc";
    u8[3] copy = original;
    u8[3] assigned;
    assigned = copy;
    assigned[1usize] = b'z';
    return i32(assigned[1usize]);
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("alloca [3 x i8]"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 122);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, RuntimeSizedArraysCompileRunAndCleanUpAcrossControlFlow)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "automatic_arrays.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
u8 cleanup_paths(usize count, u8 mode)
requires count > 0usize
{
    {
        u8[count] nested;
        nested[0usize] = 1u8;
    }
    while (true) {
        u8[count] looped;
        looped[0usize] = 2u8;
        if (mode == 1u8) {
            mode = 0u8;
            continue;
        }
        if (mode == 2u8) { return looped[0usize]; }
        break;
    }
retry:
    u8[count] jumped;
    jumped[0usize] = 7u8;
    if (mode == 3u8) {
        mode = 0u8;
        goto retry;
    }
    return jumped[0usize];
}

u8 all_zero(usize count) {
    u8[count] values;
    for (u8 value in values) {
        if (value != 0u8) { return 1u8; }
    }
    return 0u8;
}

i32 main() {
    if (all_zero(4096usize) != 0u8) { return 1i32; }
    return i32(cleanup_paths(1048576usize, 3u8));
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("call ptr @calloc"), std::string::npos);
		EXPECT_NE(unopt.llvm_ir.find("call void @free"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 7);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, RuntimeOuterDimensionPreservesPostfixArrayLayout)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "runtime_matrix.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
u8 matrix_value(usize rows)
requires rows > 0usize
requires rows <= 4611686018427387903usize
{
    u8[4][rows] matrix;
    matrix[0usize][3usize] = 11u8;
    return matrix[0usize][3usize];
}

i32 main() {
    return i32(matrix_value(1024usize));
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("call ptr @calloc(i64"), std::string::npos);
		EXPECT_TRUE(
			unopt.llvm_ir.find("getelementptr inbounds nuw [4 x i8]") != std::string::npos
			|| unopt.llvm_ir.find("getelementptr inbounds [4 x i8]") != std::string::npos
		) << unopt.llvm_ir;
		EXPECT_EQ(RunExecutable(output), 11);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesStructuredHelperBoundsIntoANativeRuntimeArray)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "structured_helper_bounds.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
u32 smaller(u32 left, u32 right) {
    if (left > right) {
        return right;
    } else {
        return left;
    }
}

u32 choose_value(u32 n, u32 k)
requires k <= n
requires n < u32.max
{
    u32 selected = smaller(k, n - k);
    u32[n - k + 1u32] values;
    values[0u32] = 1u32;
    values[selected] = 7u32;
    return values[selected];
}

i32 main() {
    return choose_value(10u32, 3u32) == 7u32 ? 0i32 : 1i32;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, ErasesSpecLemmaAndForallAfterProvingUserBinomialDp)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name  = "n_choose_k_proof.rhn";
		options.output_path = output;
		const std::string source = R"rhn(
spec u64 sat_add(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures result <= cap
{
    if (a > cap - b) { return cap; }
    return a + b;
}

spec u64 choose_bounded(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures result <= cap
decreases n
{
    if (k == 0 || k == n) { return 1; }
    return sat_add(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        cap
    );
}

lemma sat_add_comm(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures sat_add(a, b, cap) == sat_add(b, a, cap)
{
    if (a > cap - b) { return; }
}

lemma sat_add_ge_right(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures b <= sat_add(a, b, cap)
{
    if (a > cap - b) { return; }
}

lemma sat_add_monotone(u64 a1, u64 b1, u64 a2, u64 b2, u64 cap)
requires a1 <= a2 && a2 <= cap
requires b1 <= b2 && b2 <= cap
ensures sat_add(a1, b1, cap) <= sat_add(a2, b2, cap)
{
    if (a1 > cap - b1) { return; }
    if (a2 > cap - b2) { return; }
}

lemma sat_add_below_cap(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
requires sat_add(a, b, cap) < cap
ensures a <= cap - b
ensures a + b == sat_add(a, b, cap)
{
    if (a <= cap - b) { return; }
}

lemma choose_ge_one(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures choose_bounded(n, k, cap) >= 1
decreases n
{
    if (k == 0 || k == n) { return; }
    choose_ge_one(n - 1, k, cap);
    sat_add_ge_right(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        cap
    );
}

lemma choose_symmetry(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures choose_bounded(n, k, cap) == choose_bounded(n, n - k, cap)
decreases n
{
    if (k == 0) { return; }
    if (k == n) { return; }
    choose_symmetry(n - 1, k - 1, cap);
    choose_symmetry(n - 1, k, cap);
    sat_add_comm(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        cap
    );
}

lemma choose_row_step(u32 n, u32 k, u64 cap)
requires k <= n
requires n < u32.max
requires cap >= 1
ensures choose_bounded(n, k, cap) <= choose_bounded(n + 1, k, cap)
{
    if (k == 0) { return; }
    sat_add_ge_right(
        choose_bounded(n, k - 1, cap),
        choose_bounded(n, k, cap),
        cap
    );
}

lemma choose_row_monotone(u32 r, u32 n, u32 k, u64 cap)
requires k <= r
requires r <= n
requires cap >= 1
ensures choose_bounded(r, k, cap) <= choose_bounded(n, k, cap)
decreases n - r
{
    if (r == n) { return; }
    choose_row_step(r, k, cap);
    choose_row_monotone(r + 1, n, k, cap);
}

lemma choose_col_step(u32 n, u32 k, u64 cap)
requires k <= n
requires k < n - k
requires cap >= 1
ensures choose_bounded(n, k, cap) <= choose_bounded(n, k + 1, cap)
decreases n
{
    if (k == 0) { choose_ge_one(n, 1, cap); return; }
    if (k + 1 == n - k) { choose_symmetry(n, k, cap); return; }
    assert n - k <= n - 1;
    choose_col_step(n - 1, k - 1, cap);
    choose_col_step(n - 1, k, cap);
    sat_add_monotone(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        choose_bounded(n - 1, k, cap),
        choose_bounded(n - 1, k + 1, cap),
        cap
    );
}

lemma choose_col_monotone(u32 n, u32 c, u32 k, u64 cap)
requires c <= k
requires k <= n
requires k <= n - k
requires cap >= 1
ensures choose_bounded(n, c, cap) <= choose_bounded(n, k, cap)
decreases k - c
{
    if (c == k) { return; }
    assert c < n - k;
    assert n - k <= n - c;
    choose_col_step(n, c, cap);
    choose_col_monotone(n, c + 1, k, cap);
}

lemma choose_min_eq(u32 n, u32 k, u32 selected, u64 cap)
requires k <= n
requires selected == k || selected == n - k
requires cap >= 1
ensures choose_bounded(n, selected, cap) == choose_bounded(n, k, cap)
{
    if (selected != k) { choose_symmetry(n, k, cap); return; }
}

lemma pascal_update_lemma(u32 n, u32 selected, u32 row, u32 column, u64 cap)
requires selected <= n
requires selected <= n - selected
requires row < n
requires 1 <= column && column <= selected && column <= row + 1
requires cap == u64(u32.max) + 1
requires choose_bounded(n, selected, cap) <= u64(u32.max)
ensures (column <= row ? choose_bounded(row, column, cap) : 0)
      + choose_bounded(row, column - 1, cap)
      == choose_bounded(row + 1, column, cap)
ensures choose_bounded(row + 1, column, cap) <= u64(u32.max)
{
    choose_row_monotone(row + 1, n, column, cap);
    choose_col_monotone(n, column, selected, cap);
    if (column <= row) {
        assert choose_bounded(row + 1, column, cap)
            == sat_add(
                choose_bounded(row, column - 1, cap),
                choose_bounded(row, column, cap),
                cap
            );
        sat_add_below_cap(
            choose_bounded(row, column - 1, cap),
            choose_bounded(row, column, cap),
            cap
        );
        return;
    }
}

u32 min(u32 a, u32 b)
ensures result <= a
ensures result <= b
ensures result == a || result == b
{
    if (a > b) { return b; } else { return a; }
}

u32 coefficient(u32 n, u32 k)
requires k <= n
requires choose_bounded(n, k, u64(u32.max) + 1) <= u64(u32.max)
ensures u64(result) == choose_bounded(n, k, u64(u32.max) + 1)
{
    const u64 cap = u64(u32.max) + 1;
    const u32 selected = min(k, n - k);
    choose_min_eq(n, k, selected, cap);
    u32[selected + 1] dp;
    dp[0] = 1;
    for (u32 row = 0; row < n; row += 1)
    invariant row <= n
    invariant forall (u32 c in 0..=selected)
        u64(dp[c]) == (c <= row ? choose_bounded(row, c, cap) : 0)
    decreases n - row
    {
        u32 column = min(row + 1, selected);
        for (; column > 0; column -= 1)
        invariant column <= selected
        invariant column <= row + 1
        invariant forall (u32 c in 0..=column)
            u64(dp[c]) == (c <= row ? choose_bounded(row, c, cap) : 0)
        invariant forall (u32 c in column + 1..=selected)
            u64(dp[c]) == (c <= row + 1 ? choose_bounded(row + 1, c, cap) : 0)
        decreases column
        {
            pascal_update_lemma(n, selected, row, column, cap);
            dp[column] += dp[column - 1];
        }
    }
    return dp[selected];
}

i32 main() {
    return coefficient(10, 3) == 120 ? 0 : 1;
}
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_EQ(unopt.llvm_ir.find("choose_bounded"), std::string::npos);
		EXPECT_EQ(unopt.llvm_ir.find("sat_add"), std::string::npos);
		EXPECT_EQ(unopt.llvm_ir.find("pascal_update_lemma"), std::string::npos);
		EXPECT_EQ(unopt.llvm_ir.find("llvm.uadd.with.overflow"), std::string::npos);
		EXPECT_NE(unopt.llvm_ir.find("add nuw i32"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, EmitsAnAArch64ObjectWithoutUsingTheHostTargetInitializer)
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

	TEST(RheniumCompiler, RejectsTargetsWhosePointerWidthContradictsUsize)
	{
		const std::string object = TemporaryPath();
		CompileOptions    options;
		options.input_name    = "unsupported_pointer_width.rhn";
		options.object_path   = object;
		options.target_triple = "i686-unknown-linux-gnu";
		options.link          = false;
		CompileResult result  = Compiler().Compile("i32 main() { return 0i32; }", options);
		EXPECT_TRUE(HasErrors(result.diagnostics));
		EXPECT_FALSE(result.object_emitted);
		ASSERT_FALSE(result.diagnostics.empty());
		EXPECT_NE(
			result.diagnostics.back().message.find("does not use 64-bit pointers"),
			std::string::npos
		);
		std::remove(object.c_str());
	}

	TEST(RheniumCompiler, LowersLookupTablesAndMatchWithoutRuntimeWork)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "lut_match.rhn";
		options.output_path  = output;
		const std::string source = R"rhn(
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
)rhn";
		CompileResult result = Compiler().Compile(source, options);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error) << diagnostic.message << "\n"
																	  << diagnostic.detail;
		ASSERT_TRUE(result.executable_linked);
		CompileOptions unoptimized = options;
		unoptimized.optimize       = false;
		unoptimized.link           = false;
		const CompileResult unopt  = Compiler().Compile(source, unoptimized);
		EXPECT_NE(unopt.llvm_ir.find("@mapping"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 17);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, WrappingSignedI64DivisionAndRemainderHandleMinDivMinusOneNatively)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "i64_sdiv_srem.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
export c i64 wrap_div(i64 left, i64 right)
requires right != 0
{
    wrapping {
        return left / right;
    }
}

export c i64 safe_rem(i64 left, i64 right)
requires right != 0
{
    return left % right;
}

i32 main() {
    i64[4] lhs;
    i64[4] rhs;
    i64[4] expected_q;
    i64[4] expected_r;
    lhs[0] = i64.min;
    rhs[0] = -1i64;
    expected_q[0] = i64.min;
    expected_r[0] = 0i64;
    lhs[1] = 42i64;
    rhs[1] = -7i64;
    expected_q[1] = -6i64;
    expected_r[1] = 0i64;
    lhs[2] = 43i64;
    rhs[2] = -7i64;
    expected_q[2] = -6i64;
    expected_r[2] = 1i64;
    lhs[3] = -43i64;
    rhs[3] = 7i64;
    expected_q[3] = -6i64;
    expected_r[3] = -1i64;
    for (usize i = 0; i < 4; i += 1) {
        const i64 d = rhs[i];
        if (d == 0i64) {
            return 9;
        }
        if (wrap_div(lhs[i], d) != expected_q[i]) {
            return 1;
        }
        if (safe_rem(lhs[i], d) != expected_r[i]) {
            return 2;
        }
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(result.llvm_ir.find("i65"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, RejectsConstGlobalAndLocalArraysPassedToMutableSlices)
	{
		CompileOptions options;
		options.check_only = false;
		options.link       = false;

		const CompileResult global_const = Compiler().Compile(
			R"rhn(
const u8[4] ro = b"abcd";
void smash(u8[] slice) requires slice.len > 0 { slice[0] = 0; }
i32 main() { smash(ro); return 0; }
)rhn",
			options
		);
		EXPECT_TRUE(HasErrors(global_const.diagnostics));
		EXPECT_FALSE(global_const.object_emitted);
		EXPECT_TRUE(global_const.llvm_ir.empty());

		const CompileResult local_const = Compiler().Compile(
			R"rhn(
void smash(u8[] slice) requires slice.len > 0 { slice[0] = 0; }
i32 main() { const u8[4] bytes = b"abcd"; smash(bytes); return 0; }
)rhn",
			options
		);
		EXPECT_TRUE(HasErrors(local_const.diagnostics));
		EXPECT_FALSE(local_const.object_emitted);
		EXPECT_TRUE(local_const.llvm_ir.empty());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsSignedMinLiteralsAndNegativeMatch)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "signed_min_exec.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
const i8 g_min8 = -128i8;
const i32 g_min32 = -2147483648;
const i32 g_next32 = g_min32 + 1;
const i64 g_min64 = -9223372036854775808;

i32 classify_i8(i8 x) {
    match x {
        -128..=-1 => { return -i32(x); }
        0 => { return 0; }
        1..=127 => { return i32(x); }
    }
}

i64 div_pos(i64 a, i64 b)
requires a >= 0
requires b > 0
{
    return a / b;
}

i64 sub_pos(i64 a, i64 b)
requires a >= 0
requires b >= 0
requires b <= a
{
    return a - b;
}

bool check_i32_pair(const i32[] values, i32 a, i32 b)
requires values.len == 2
{
    return values[0] == a && values[1] == b;
}

bool check_i64_values(const i64[] values, i64 expected_first)
requires values.len == 2
{
    if (values[0] != expected_first) { return false; }
    const i64 val = values[1];
    if (val < 30i64) { return false; }
    if (div_pos(val, 4i64) != 25i64) { return false; }
    if (sub_pos(val, 30i64) != 70i64) { return false; }
    return true;
}

i32 main() {
    i8[3] samples;
    samples[0] = g_min8;
    samples[1] = 0i8;
    samples[2] = 127i8;
    if (classify_i8(samples[0]) != 128) { return 1; }
    if (classify_i8(samples[1]) != 0) { return 2; }
    if (classify_i8(samples[2]) != 127) { return 3; }

    i32[2] mins;
    mins[0] = i32.min;
    mins[1] = g_next32;
    if (!check_i32_pair(mins, g_min32, -2147483647)) { return 4; }

    i64[2] big;
    big[0] = i64.min;
    big[1] = 100i64;
    if (!check_i64_values(big, g_min64)) { return 5; }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsPass3aSyntaxFeatures)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass3a_exec.rhn";
		options.output_path  = output;
		CompileResult result = Compiler().Compile(
			R"rhn(
const usize k_header_bytes = sizeof(u32[4]) + alignof(const u8[]);

u32 count_even_bytes(const u8[] data)
requires data.len <= 100
{
    usize count = 0;
    for (usize i = 0; i < data.len; i++)
    invariant count <= 100
    {
        if (data[i] & 1 == 0 && count < 100) {
            count++;
        }
    }
    return u32(count);
}

u32 drain_sum(u32 start)
requires start <= 100
{
    u32 remaining = start;
    u32 total = 0;
    while (remaining > 0)
    invariant remaining <= start && total <= 10000
    {
        remaining--;
        if (total <= 9900) {
            total += remaining;
        }
    }
    return total;
}

bool check_metrics(const usize[] metrics, usize a, usize b, usize c)
requires metrics.len == 3
{
    return metrics[0] == a && metrics[1] == b && metrics[2] == c;
}

i32 main() {
    u8[6] values;
    values[0] = 2;
    values[1] = 3;
    values[2] = 4;
    values[3] = 5;
    values[4] = 6;
    values[5] = 7;
    if (count_even_bytes(values) != 3) {
        return 1;
    }
    if (drain_sum(5) != 10) {
        return 2;
    }
    usize[3] metrics;
    metrics[0] = k_header_bytes;
    metrics[1] = sizeof(u128);
    metrics[2] = alignof(u64);
    if (!check_metrics(metrics, 24, 16, 8)) {
        return 3;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsStructsInvariantsAndCompoundLiterals)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass3b_structs.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
    invariant day >= 1 && day <= 31;
}

struct Span {
    Date start;
    Date end;
}

const Date k_epoch = { .year = 1970, .month = 1, .day = 1 };
const u32[3] k_weights = { 10, 20, 30 };

u8 remaining_months(Date d) {
    return 12 - d.month;
}

Date make_date(u16 y, u8 m, u8 d)
requires m >= 1 && m <= 12
requires d >= 1 && d <= 31
{
    return { .year = y, .month = m, .day = d };
}

void bump_month(out Date target) {
    target = { .year = 2026, .month = 11, .day = 25 };
}

u32 sum_slice(const u32[] vals)
requires vals.len <= 10
{
    u32 acc = 0;
    for (usize i = 0; i < vals.len; i++)
    invariant acc <= 1000
    {
        const u32 v = vals[i];
        if (v <= 100 && acc <= 900) {
            acc += v;
        }
    }
    return acc;
}

bool span_matches(Span s, u16 sy, u8 em) {
    return s.start.year == sy && s.end.month == em;
}

i32 main() {
    Date d = make_date(2026, 4, 10);
    if (remaining_months(d) != 8) {
        return 1;
    }
    d.month = 10;
    if (remaining_months(d) != 2) {
        return 2;
    }
    Span s = {
        .start = k_epoch,
        .end = Date{ .year = 2026, .month = 12, .day = 31 },
    };
    assert s.start.year == 1970 && s.end.month == 12;
    if (!span_matches(s, 1970, 12)) {
        return 3;
    }
    bump_month(d);
    if (d.month != 11 || d.day != 25) {
        return 4;
    }
    Date[2] list = { k_epoch, d };
    if (list[0].year != 1970 || list[1].month != 11) {
        return 5;
    }
    u64 total = u64(sum_slice(u32[3]{ 5, 15, 25 })) + u64(sum_slice(k_weights));
    if (total != 105) {
        return 6;
    }
    usize[3] layout = { sizeof(Date), alignof(Date), sizeof(Span) };
    if (layout[0] != 4 || layout[1] != 2 || layout[2] != 8) {
        return 7;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsTaggedUnionsAndPayloadMatch)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass3c_unions.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
enum ParseError: u8 {
    overflow,
    invalid_digit,
}

struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
    invariant day >= 1 && day <= 31;
}

union Value {
    void none;
    u32 number;
    Date date;
    ParseError error;
}

const Value k_none = .none;
const Value k_num = Value.number(42);
const Value[2] k_table = { .none, Value.error(.overflow) };

Value try_make_date(u16 y, u8 m, u8 d) {
    if (m < 1 || m > 12 || d < 1 || d > 31) {
        return .error(.invalid_digit);
    }
    return Value.date({ .year = y, .month = m, .day = d });
}

void write_number(out Value dst, u32 n) {
    dst = { .number = n };
}

u32 score(Value v) {
    match v {
        .none => { return 10; }
        .number(n) => { return n; }
        .date(d) => { return u32(12 - d.month) + u32(d.day); }
        .error(e) => {
            match e {
                .overflow => { return 100; }
                .invalid_digit => { return 200; }
            }
        }
    }
}

i32 main() {
    if (score(k_none) != 10) {
        return 1;
    }
    if (score(k_num) != 42) {
        return 2;
    }
    if (score(k_table[0]) != 10 || score(k_table[1]) != 100) {
        return 3;
    }
    Value good = try_make_date(2026, 5, 20);
    Value bad = try_make_date(2026, 99, 1);
    if (score(good) != 27 || score(bad) != 200) {
        return 4;
    }
    write_number(good, 77);
    if (score(good) != 77) {
        return 5;
    }
    usize[2] metrics = { sizeof(Value), alignof(Value) };
    if (metrics[0] != 8 || metrics[1] != 4) {
        return 6;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsSubSlicesLocalSlicesAndZeroCopyFrameParser)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass3d_subslices.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
struct Frame {
    u8 tag;
    const u8[] payload;
}

union ParseFrame {
    void incomplete;
    Frame ok;
}

ParseFrame parse_next(const u8[] input, out const u8[] rest) {
    if (input.len < 2) {
        rest = input;
        return .incomplete;
    }
    const u8 tag = input[0];
    const usize n = usize(input[1]);
    const usize total = 2 + n;
    if (input.len < total) {
        rest = input;
        return .incomplete;
    }
    rest = input[total..input.len];
    return ParseFrame.ok({ .tag = tag, .payload = input[2..total] });
}

u32 sum_bytes(const u8[] s) {
    u32 acc = 0;
    for (u8 b in s) {
        if (acc <= u32.max - u32(b)) {
            acc += u32(b);
        }
    }
    return acc;
}

void fill_window(u8[] buf, u8 v)
requires buf.len >= 4
{
    u8[] mid = buf[1..3];
    mid[0] = v;
    mid[1] = v;
}

i32 main() {
    const u8[9] packet = { 10, 3, 1, 2, 3, 20, 2, 40, 50 };
    const u8[] cur = packet[0..9];
    u64 checksum = 0;
    while (cur.len > 0) {
        const u8[] next = cur;
        ParseFrame res = parse_next(cur, next);
        match res {
            .incomplete => { return 1; }
            .ok(f) => {
                const u64 part = u64(f.tag) + u64(sum_bytes(f.payload));
                if (checksum <= u64.max - part) {
                    checksum += part;
                }
            }
        }
        cur = next;
    }
    // Frame 1: 10 + (1 + 2 + 3) = 16; Frame 2: 20 + (40 + 50) = 110; total = 126.
    if (checksum != 126) {
        return 2;
    }

    u8[4] scratch = { 1, 2, 3, 4 };
    fill_window(scratch, 9);
    if (scratch[0] != 1 || scratch[1] != 9 || scratch[2] != 9 || scratch[3] != 4) {
        return 3;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesLinksAndRunsDeferLifoAndLinearConsumeHandles)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass3e_defer_consume.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
consume struct Token {
    u8 code;
    invariant code > 0;
}

union MaybeToken {
    void none;
    Token ok;
}

void push_log(u8[] log, out usize pos, u8 value) {
    if (pos < log.len) {
        log[pos] = value;
        pos++;
    }
}

void release_token(consume Token tok, u8[] log, out usize pos) {
    push_log(log, pos, tok.code);
}

MaybeToken make_token(u8 code) {
    if (code == 0) {
        return .none;
    }
    return MaybeToken.ok({ .code = code });
}

u8 return_before_defer(out u8 observed) {
    u8 result = 10;
    observed = 0;
    defer {
        observed = result + 5;
        result = 99;
    }
    return result;
}

void test_lifo_and_loops(u8[] log, out usize pos) {
    pos = 0;
    {
        MaybeToken mt = make_token(30);
        match mt {
            .none => {}
            .ok(tok) => {
                defer release_token(tok, log, pos);
                defer push_log(log, pos, 20);
                defer push_log(log, pos, 10);
            }
        }
    }
    for (u8 i = 1; i <= 3; i++) {
        defer push_log(log, pos, i);
        if (i == 2) {
            break;
        }
    }
}

i32 main() {
    u8 observed = 0;
    const u8 ret = return_before_defer(observed);
    if (ret != 10 || observed != 15) {
        return 1;
    }

    u8[8] log;
    usize pos = 0;
    test_lifo_and_loops(log, pos);
    // Block defers run LIFO: 10, 20, 30. Loop runs i=1 (defer 1), i=2 break (defer 2).
    if (pos != 5) {
        return 2;
    }
    if (log[0] != 10 || log[1] != 20 || log[2] != 30 || log[3] != 1 || log[4] != 2) {
        return 3;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesEnsuresOldAndAssertWithZeroRuntimeCode)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass4a_contracts.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
void bump(out u32 x)
requires x < u32.max
ensures x == old(x) + 1
{
    x = x + 1;
    assert x == old(x) + 1;
}

isize binary_search(const u8[] values, u8 needle)
requires values.len <= usize(isize.max)
ensures result >= -1
ensures result < isize(values.len)
ensures result < 0 || values[usize(result)] == needle
{
    usize low = 0;
    usize high = values.len;
    while (low < high)
    invariant low <= high && high <= values.len
    {
        const usize mid = low + (high - low) / 2;
        const u8 current = values[mid];
        if (current == needle) {
            return isize(mid);
        }
        if (current < needle) {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    return -1;
}

i32 main() {
    u32 counter = 41;
    bump(counter);
    assert counter == 42;
    const u8[5] sorted = { 2, 5, 9, 14, 27 };
    const isize hit = binary_search(sorted, 14);
    const isize miss = binary_search(sorted, 15);
    if (hit < 0 || miss >= 0) {
        return 1;
    }
    const u8 found = sorted[usize(hit)];
    assert found == 14;
    return i32(found - 14) + i32(counter - 42);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(result.llvm_ir.find("assert"), std::string::npos);
		EXPECT_EQ(result.llvm_ir.find("ensures"), std::string::npos);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesModifiesReadsAndDecreasesTerminationEndToEnd)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass4b_frames_decreases.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
void write_a_only(u8[] a, u8[] b)
requires a.len > 0
modifies a
reads;
{
    a[0] = 99;
}

u32 gcd(u32 a, u32 b)
decreases b
{
    if (b == 0) {
        return a;
    }
    return gcd(b, a % b);
}

i32 main() {
    u8[2] a = { 1, 2 };
    u8[2] b = { 33, 44 };
    const u8 before = b[0];
    write_a_only(a, b);
    const u8 after = b[0];
    assert after == before;
    const u32 g = gcd(48, 18);
    if (a[0] != 99 || g != 6) {
        return 1;
    }
    return i32(after) - 33;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesRefinementTypesAndMustUseEndToEnd)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass6a_refinements.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
type Month = u8 where 1..=12;
type NonEmpty = const u8[] where len > 0;
must_use union Lookup { void missing; Month found; }

Month next_month(Month m) {
    if (m == 12) {
        return 1;
    }
    return m + 1;
}

must_use u8 head_byte(NonEmpty data) {
    return data[0];
}

Lookup parse_month(u8 raw) {
    if (raw >= 1 && raw <= 12) {
        return .found(raw);
    }
    return .missing;
}

i32 main() {
    const u8[3] bytes = b"XYZ";
    const u8 h = head_byte(bytes);
    _ = head_byte(bytes);
    Lookup r = parse_month(12);
    match (r) {
        .found(m) => {
            Month n = next_month(m);
            if (n == 1 && h == b'X') {
                return 0;
            }
            return 2;
        }
        .missing => {
            return 1;
        }
    }
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesAndRunsFloatFinitenessAndProvedFloatToIntEndToEnd)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name   = "pass6b_float_proofs.rhn";
		options.output_path  = output;
		options.optimize     = true;
		CompileResult result = Compiler().Compile(
			R"rhn(
type UnitFloat = float64 where finite(self) && self >= 0.0 && self <= 1.0;

u8 unit_to_byte(UnitFloat u) {
    return u8(round(u * 255.0));
}

u32 bucket(const u32[] table, float64 x)
requires table.len >= 4
{
    if (x >= 0.0 && x < 4.0) {
        return table[usize(floor(x))];
    }
    return 999;
}

i32 signed_rounding_sum(float64 x) {
    if (!finite(x) || x < -10.0 || x > 10.0) {
        return 0;
    }
    // For x = -3.7: trunc=-3, floor=-4, ceil=-3, round=-4 => sum = -14.
    return i32(trunc(x)) + i32(floor(x)) + i32(ceil(x)) + i32(round(x));
}

i32 run_runtime_checks(
    float64 f_zero,
    float64 f_half,
    float64 f_one,
    float64 f_neg,
    float64 f_bucket,
    float64 f_any_finite
)
requires f_zero >= 0.0 && f_zero <= 1.0
requires f_half >= 0.0 && f_half <= 1.0
requires f_one >= 0.0 && f_one <= 1.0
{
    const float64 nan_val = f_zero / f_zero;
    const float64 pos_inf = f_one / f_zero;
    const float64 neg_inf = -f_one / f_zero;

    if (finite(nan_val) || finite(pos_inf) || finite(neg_inf)) {
        return 1;
    }
    if (!finite(f_any_finite)) {
        return 2;
    }
    if (unit_to_byte(f_zero) != 0 || unit_to_byte(f_half) != 128 || unit_to_byte(f_one) != 255) {
        return 3;
    }
    const u32[4] table = { 10, 20, 30, 40 };
    if (bucket(table, f_bucket) != 40 || bucket(table, nan_val) != 999 || bucket(table, 4.0) != 999) {
        return 4;
    }
    if (signed_rounding_sum(f_neg) != -14 || signed_rounding_sum(pos_inf) != 0) {
        return 5;
    }
    return 0;
}

i32 main() {
    assert finite(42.5);
    assert unit_to_byte(0.5) == 128;
    return run_runtime_checks(0.0, 0.5, 1.0, -3.7, 3.99, -0.0);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesAndRunsFallibleAllocationOnSuccessAndRealOomWithDeferCleanup)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name         = "pass6e_fallible_alloc.rhn";
		options.output_path        = output;
		options.optimize           = true;
		options.forbid_abort_alloc = true;
		options.max_stack_bytes    = 2048;
		CompileResult result       = Compiler().Compile(
			R"rhn(
void bump(out u32 counter)
requires counter < u32.max
{
    counter += 1;
}

export c i32 fill_or_oom(usize n, out u32 cleaned)
requires n <= (usize(1) << 56)
stack_limit 512
{
    cleaned = 0;
    defer bump(cleaned);
    u8[n] buf else {
        return -7;
    };
    u32 total = 0;
    for (usize i = 0; i < buf.len; i++)
    invariant i <= buf.len
    {
        buf[i] = u8(i & 7);
    }
    for (usize i = 0; i < buf.len; i++)
    invariant i <= buf.len
    {
        wrapping {
            total += u32(buf[i]);
        }
    }
    return i32(total & 0x7fffffff);
}

i32 main()
stack_limit 1024
{
    // 64 bytes of (i & 7) => 8 full cycles of (0+1+2+3+4+5+6+7 = 28) = 224.
    u32 cleaned_ok = 0;
    const i32 ok = fill_or_oom(64, cleaned_ok);
    if (ok != 224 || cleaned_ok != 1) {
        return 1;
    }

    // Requesting 2^56 bytes (64 PiB) exceeds virtual address space and makes calloc return NULL,
    // exercising the `else` OOM handler and outer `defer` without calling `abort()`.
    u32 cleaned_oom = 0;
    const usize huge = usize(1) << 56;
    const i32 oom = fill_or_oom(huge, cleaned_oom);
    if (oom != -7 || cleaned_oom != 1) {
        return 2;
    }
    return 0;
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesAndRunsPortableWideBitAndSimdIntrinsics)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name  = "portable_intrinsics.rhn";
		options.output_path = output;
		options.optimize    = true;
		options.cpu         = "generic";
		CompileResult result = Compiler().Compile(
			R"rhn(
i32 run_checks(u32 v32, u64 v64, u32 rev1, u32 rev2, u32 z32, u32 nz32, u64 z64, u64 nz64) {
    u8[32] a;
    u8[32] b;
    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    decreases 32 - i
    {
        a[i] = u8(i);
        b[i] = u8(i);
    }

    store_le32(a, 0, v32);
    if (load_le32(a, 0) != 0x11223344) {
        return 1;
    }
    if (bswap32(v32) != 0x44332211) {
        return 2;
    }

    store_le64(a, 8, v64);
    if (load_le64(a, 8) != 0x0102030405060708) {
        return 3;
    }
    if (bswap64(v64) != 0x0807060504030201) {
        return 4;
    }

    if (bitreverse32(rev1) != 0x80000001 || bitreverse32(rev2) != 0x1E6A2C48) {
        return 5;
    }
    if (ctz32(z32) != 32 || ctz32(nz32) != 20) {
        return 6;
    }
    if (ctz64(z64) != 64 || ctz64(nz64) != 40) {
        return 7;
    }
    if (clz32(z32) != 32 || clz32(nz32) != 11) {
        return 8;
    }
    if (clz64(z64) != 64 || clz64(nz64) != 23) {
        return 9;
    }

    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    decreases 32 - i
    {
        a[i] = u8(i + 1);
        b[i] = u8(i + 1);
    }
    if (simd_mismatch_u8x16(a, 4, b, 4) != 16) {
        return 10;
    }
    b[4 + 11] = 0xFF;
    if (simd_mismatch_u8x16(a, 4, b, 4) != 11) {
        return 11;
    }
    b[4] = 0xEE;
    if (simd_mismatch_u8x16(a, 4, b, 4) != 0) {
        return 12;
    }
    return 0;
}

i32 main() {
    return run_checks(
        0x11223344,
        0x0102030405060708,
        0x80000001,
        0x12345678,
        0,
        0x00100000,
        0,
        u64(1) << 40
    );
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, CompilesAndRunsPass9SimdPortableAsmDispatchAndSecretCryptoEndToEnd)
	{
		const std::string output = TemporaryPath();
		CompileOptions    options;
		options.input_name  = "pass9_end_to_end.rhn";
		options.output_path = output;
		options.optimize    = true;
		options.cpu         = "generic";
		CompileResult result = Compiler().Compile(
			R"rhn(
target_feature("ssse3") u8x16 shuf_hw(u8x16 tbl, u8x16 idx) {
    return vpshufb(tbl, idx);
}
target_feature("pclmul") u64x2 clmul_hw(u64x2 a, u64x2 b) {
    return clmul_u64x2(a, b, 0x00);
}
target_feature("bmi2") u64 pext_hw(u64 v, u64 m) {
    return pext64(v, m);
}

i32 run_all(u64 a, u64 b, u8 p10, u8 p13, u32 pf0) {
    // 1. SIMD memory, saturating arithmetic, widen/narrow, shuffle, vpshufb, reductions.
    u8[32] buf;
    u8[32] out_buf;
    for (usize i = 0; i < 32; i++)
    invariant i <= 32
    decreases 32 - i {
        buf[i] = u8(i * 5);
        out_buf[i] = 0;
    }
    const u8x16 v0 = vload_bytes(u8x16, buf, 0);
    const u8x16 v1 = vload_bytes(u8x16, buf, 16);
    const u8x16 sat = vadd_sat(v0, u8x16(240));
    if (sat[0] != 240 || sat[4] != 255) { return 1; }
    const u8x16 avg = vavg(u8x16(p10), u8x16(p13));
    if (avg[0] != 11) { return 2; }
    const u8x16 avgr = vavg_round(u8x16(p10), u8x16(p13));
    if (avgr[0] != 12) { return 3; }
    const u64 sad = vsad(v1, v0);
    if (sad != 16 * 80) { return 4; }
    vstore_partial(out_buf, 0, 5, v0);
    if (out_buf[4] != 20 || out_buf[5] != 0) { return 5; }
    const u8x16 loaded_p = vload_partial(u8x16, buf, 0, 3);
    if (loaded_p[2] != 10 || loaded_p[3] != 0) { return 6; }

    // 2. Carry-chain, wide multiply, rotates, popcnt, pext/pdep, endian loads, clmul.
    u64 c_out = 0;
    const u64 s = addc_u64(0xffffffffffffffff, 1, 0, c_out);
    if (s != 0 || c_out != 1) { return 7; }
    u64 b_out = 0;
    const u64 d = subb_u64(0, 1, 0, b_out);
    if (d != 0xffffffffffffffff || b_out != 1) { return 8; }
    u64 m_hi = 0;
    const u64 m_lo = mul_wide_u64(0x100000000, 0x100000000, m_hi);
    if (m_lo != 0 || m_hi != 1 || umulh_u64(0x100000000, 0x100000000) != 1) { return 9; }
    if (rotl32(0x80000001, 1) != 3 || rotr64(1, 1) != 0x8000000000000000) { return 10; }
    if (popcnt32(pf0) != 16 || popcnt64(a | ~a) != 64) { return 11; }
    if (pext32(0x12345678, 0x0f0f0f0f) != 0x2468 || pdep32(0x2468, 0x0f0f0f0f) != 0x02040608) {
        return 12;
    }
    if (cpu_has("bmi2")) {
        if (pext_hw(a, 0x0f0f0f0f0f0f0f0f) != pext64(a, 0x0f0f0f0f0f0f0f0f)) { return 13; }
    }
    u64 sw_hi = 0;
    const u64 sw_lo = clmul_u64(a, b, sw_hi);
    if (cpu_has("pclmul")) {
        const u64x2 hw = clmul_hw(u64x2{ a, 0 }, u64x2{ b, 0 });
        if (hw[0] != sw_lo || hw[1] != sw_hi) { return 14; }
    }
    if (cpu_has("ssse3")) {
        const u8x16 idx = u8x16{ 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0 };
        const u8x16 rev = shuf_hw(v0, idx);
        if (rev[0] != v0[15] || rev[15] != v0[0]) { return 15; }
    }
    store_be16(out_buf, 0, 0x1234);
    store_be32(out_buf, 4, 0x12345678);
    store_be64(out_buf, 8, 0x0102030405060708);
    if (load_be16(out_buf, 0) != 0x1234 || load_le16(out_buf, 0) != 0x3412
        || load_be32(out_buf, 4) != 0x12345678 || load_be64(out_buf, 8) != 0x0102030405060708) {
        return 16;
    }

    // 3. Constant-time `secret` arithmetic + `ct_select` + `declassify`.
    const secret u64 sa = a;
    const secret u64 sb = b;
    const secret u64 pick = ct_select((sa ^ sb) != 0, sa, sb);
    if (declassify(pick) != a) { return 17; }
    const secret u32x4 vsel = ct_select(sa == sb, u32x4(11), u32x4(22));
    if (declassify(vsel[0]) != 22) { return 18; }
    return 0;
}

i32 main() {
    return run_all(0x123456789abcdef0, 0xfedcba9876543211, 10, 13, 0xf0f0f0f0);
}
)rhn",
			options
		);
		for (const Diagnostic& diagnostic: result.diagnostics)
			EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(diagnostic, options.input_name);
		ASSERT_TRUE(result.executable_linked);
		EXPECT_EQ(RunExecutable(output), 0);
		std::remove(output.c_str());
	}

	TEST(RheniumCompiler, Pass10MixedFeatureWideVectorAbiAndBitOpsExecuteCorrectlyAtO0AndO2)
	{
		const std::string src = R"rhn(
target_feature("avx2") u32 sum8(u32x8 x) {
    return vhsum(x);
}
target_feature("avx2") u32x8 bump8(u32x8 x) {
    wrapping { return x + u32x8(3); }
}
export c u32 route_sum(u32 n) {
    if (cpu_has("avx2")) {
        return sum8(u32x8(n));
    }
    return vhsum(u32x8(n));
}
export c u32 route_lane7(u32 n) {
    if (cpu_has("avx2")) {
        const u32x8 r = bump8(u32x8(n));
        return r[7];
    }
    wrapping { return n + 3; }
}
export c i32 check_bitops(u64 x, u16 y) {
    const u64 r64 = bitreverse64(x);
    if (r64 != 9223372036854775808) { return 3; }
    const u16 s16 = bswap16(y);
    if (s16 != 256) { return 4; }
    return 0;
}
pub u32 plain_sum8(u32x8 x) { return vhsum(x); }
pub u32x8 plain_make8(u32 n) { return u32x8(n); }
target_feature("avx2") u32 avx2_calls_plain_arg(u32 n) { return plain_sum8(u32x8(n)); }
target_feature("avx2") u32 avx2_calls_plain_ret(u32 n) { return vhsum(plain_make8(n)); }
export c u32 route_reverse_arg(u32 n) {
    if (cpu_has("avx2")) { return avx2_calls_plain_arg(n); }
    return vhsum(u32x8(n));
}
export c u32 route_reverse_ret(u32 n) {
    if (cpu_has("avx2")) { return avx2_calls_plain_ret(n); }
    return vhsum(u32x8(n));
}
i32 main() {
    if (route_sum(57) != 456) { return 1; }
    if (route_lane7(57) != 60) { return 2; }
    if (route_reverse_arg(57) != 456) { return 5; }
    if (route_reverse_ret(57) != 456) { return 6; }
    assert(bitreverse64(1) == 9223372036854775808);
    assert(bswap16(1) == 256);
    const i32 rc = check_bitops(1, 1);
    if (rc != 0) { return rc; }
    return 0;
}
)rhn";
		for (bool opt: {false, true})
		{
			const std::string output = TemporaryPath();
			CompileOptions    options;
			options.input_name  = opt ? "pass10_abi_o2.rhn" : "pass10_abi_o0.rhn";
			options.output_path = output;
			options.optimize    = opt;
			options.cpu         = "generic";
			CompileResult result = Compiler().Compile(src, options);
			for (const Diagnostic& diagnostic: result.diagnostics)
				EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
					<< FormatDiagnostic(diagnostic, options.input_name);
			ASSERT_TRUE(result.executable_linked);
			EXPECT_EQ(RunExecutable(output), 0);
			std::remove(output.c_str());
		}
	}

	TEST(RheniumCompiler, AuditConstAggregateAliasingAndReturnedAggregateArrayIndex)
	{
		const std::string src = R"rhn(
struct Big {
    u64[8] data;
}

u64 read_aliased(const Big b, u64[] p)
requires p.len > 0
{
    p[0] = 99;
    return b.data[0];
}

Big make_big()
{
    Big t;
    t.data[0] = 42;
    return t;
}

i32 main() {
    Big t;
    t.data[0] = 42;
    u64[] p = t.data[0..8];
    if (read_aliased(t, p) != 42) { return 1; }
    if (make_big().data[0] != 42) { return 2; }
    return 0;
}
)rhn";
		for (bool opt: {false, true})
		{
			const std::string output = TemporaryPath();
			CompileOptions    options;
			options.input_name  = opt ? "audit_agg_o2.rhn" : "audit_agg_o0.rhn";
			options.output_path = output;
			options.optimize    = opt;
			CompileResult result = Compiler().Compile(src, options);
			for (const Diagnostic& diagnostic: result.diagnostics)
				EXPECT_NE(diagnostic.severity, DiagnosticSeverity::Error)
					<< FormatDiagnostic(diagnostic, options.input_name);
			ASSERT_TRUE(result.executable_linked);
			EXPECT_EQ(RunExecutable(output), 0) << (opt ? "-O2" : "-O0");
			std::remove(output.c_str());
		}
	}

	TEST(RheniumCompiler, CheckedExportsValidateBoundaryContractsOverlapAndNeverAssumeNoaliasEarly)
	{
		const std::string rhn_src = R"rhn(
module checked_boundary;

type Percent = u8 where 0 ..= 100;
type NonZero = u32 where self != 0;
enum Mode : u8 { off = 0, on = 1 }

struct Pack {
    Percent[4] scores;
}

struct BigPack {
    Percent[20] scores;
}

struct FlagRow {
    bool[4] bits;
}

struct PlainPtr {
    const u32* p;
}

struct Bound {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
}

export c u32 safe_div(u32 a, u32 b)
requires b != 0
{
    return a / b;
}

export c u8 read_at_plus4(const u8[] src, usize pos)
requires src.len <= 1024
requires pos <= src.len
requires pos + 4 <= src.len
{
    return src[pos + 3];
}

export c void copy_buf(noalias u8[] dst, noalias const u8[] src)
requires dst.len == src.len
{
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    decreases src.len - i {
        dst[i] = src[i];
    }
}

export c u32 sum_two_readonly(const u8[] a, const u8[] b)
requires a.len == b.len && a.len <= 1024
{
    u32 acc = 0;
    for (usize i = 0; i < a.len; i++)
    invariant i <= a.len && acc <= u32(i) * 510
    decreases a.len - i {
        acc += u32(a[i]) + u32(b[i]);
    }
    return acc;
}

export c u32 sum_noalias_readonly(noalias const u8[] a, noalias const u8[] b)
requires a.len == b.len && a.len <= 1024
{
    u32 acc = 0;
    for (usize i = 0; i < a.len; i++)
    invariant i <= a.len && acc <= u32(i) * 510
    decreases a.len - i {
        acc += u32(a[i]) + u32(b[i]);
    }
    return acc;
}

export c u32 sum_u32(const u32[] xs)
requires xs.len <= 16
{
    u32 acc = 0;
    for (usize i = 0; i < xs.len; i++)
    invariant i <= xs.len
    decreases xs.len - i {
        wrapping { acc = acc + xs[i]; }
    }
    return acc;
}

export c u8 use_refined(Percent p, Mode m, const Percent[] items, out u32 written)
requires items.len <= 32
{
    u32 total = u32(p);
    for (usize i = 0; i < items.len; i++)
    invariant i <= items.len && total <= 100 + u32(i) * 100
    decreases items.len - i {
        total += u32(items[i]);
    }
    written = total;
    return m == .on ? u8(1) : u8(0);
}

export c u32 sum_pack(const Pack[] packs)
requires packs.len <= 8
{
    u32 acc = 0;
    for (usize i = 0; i < packs.len; i++)
    invariant i <= packs.len && acc <= u32(i) * 400
    decreases packs.len - i {
        acc += u32(packs[i].scores[0]) + u32(packs[i].scores[1])
             + u32(packs[i].scores[2]) + u32(packs[i].scores[3]);
    }
    return acc;
}

export c u32 check_bound_shadow(u32 lo, const Bound[] bs)
requires bs.len == 1
{
    wrapping {
        return bs[0].hi - bs[0].lo + (lo & 1);
    }
}

export c u32 inc_out_nonzero(out NonZero v) {
    const u32 cur = u32(v);
    if (cur < 1000) {
        v = NonZero(cur + 1);
    }
    return cur;
}

export c u32 count_true(const bool[] flags)
requires flags.len <= 16
{
    u32 c = 0;
    for (usize i = 0; i < flags.len; i++)
    invariant i <= flags.len
    decreases flags.len - i {
        if (flags[i]) {
            wrapping { c = c + 1; }
        }
    }
    return c;
}

export c i8 accept_i8_min(i8 x)
requires x == -128 || x >= 0
{
    return x;
}

export c u32 secret_len_only(const secret u8[] key)
requires key.len == 32
{
    return u32(key.len);
}

export c u32 first_big_pack(const BigPack[] ps)
requires ps.len == 1
{
    return u32(ps[0].scores[19]);
}

export c u32 count_flag_row(const FlagRow[] rows)
requires rows.len == 1
{
    u32 n = 0;
    for (usize i = 0; i < 4; i++)
    invariant i <= 4
    decreases 4 - i {
        if (rows[0].bits[i]) {
            wrapping { n = n + 1; }
        }
    }
    return n;
}

export c u32 check_raw_u32_ptr(const u32* p) {
    return p != null ? u32(1) : u32(0);
}

export c u32 check_plain_ptr_slice(const PlainPtr[] ps)
requires ps.len == 1
{
    return ps[0].p != null ? u32(1) : u32(0);
}
)rhn";

		const std::string obj_path = TemporaryPath() + ".o";
		const std::string hdr_path = TemporaryPath() + ".h";
		const std::string c_path   = TemporaryPath() + ".c";
		const std::string exe_path = TemporaryPath();

		CompileOptions opts;
		opts.input_name         = "checked_boundary.rhn";
		opts.object_path        = obj_path;
		opts.header_path        = hdr_path;
		opts.link               = false;
		opts.optimize           = true;
		opts.opt_level          = OptLevel::O2;
		opts.checked_exports    = true;
		opts.verify_translation = true;
		CompileResult res       = Compiler().Compile(rhn_src, opts);
		for (const Diagnostic& d: res.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< FormatDiagnostic(d, opts.input_name, rhn_src);
		ASSERT_TRUE(res.object_emitted);
		ASSERT_TRUE(res.header_emitted);

		// Verify LLVM IR at -O2 NEVER attaches `noalias`, `nonnull`, or `readonly` to
		// `@copy_buf_checked` parameters!
		auto fn_sig_line = [&](const std::string& name) -> std::string
		{
			const std::string needle = "@" + name + "(";
			const std::size_t pos    = res.llvm_ir.find(needle);
			if (pos == std::string::npos)
				return {};
			const std::size_t line_start = res.llvm_ir.rfind('\n', pos);
			const std::size_t line_end   = res.llvm_ir.find('\n', pos);
			return res.llvm_ir.substr(
				line_start == std::string::npos ? 0 : line_start + 1,
				line_end == std::string::npos
					? std::string::npos
					: line_end - (line_start == std::string::npos ? 0 : line_start + 1)
			);
		};
		const std::string copy_sig = fn_sig_line("copy_buf_checked");
		ASSERT_FALSE(copy_sig.empty()) << res.llvm_ir;
		EXPECT_EQ(copy_sig.find("noalias"), std::string::npos) << copy_sig;
		EXPECT_EQ(copy_sig.find("nonnull"), std::string::npos) << copy_sig;
		EXPECT_EQ(copy_sig.find("readonly"), std::string::npos) << copy_sig;

		// Compile and run a real C harness calling every `<sym>_checked` wrapper.
		const std::string c_harness = "#include \"" + hdr_path + "\"\n" + R"c(
#include <stdint.h>
#include <stddef.h>

int main(void) {
    /* 1. Divisor precondition & NULL out_result */
    uint32_t q = 0;
    if (safe_div_checked(20, 4, &q) != RHENIUM_CHECKED_OK || q != 5) return 1;
    if (safe_div_checked(20, 0, &q) != RHENIUM_CHECKED_ERR_PRECONDITION) return 2;
    if (safe_div_checked(20, 4, NULL) != RHENIUM_CHECKED_ERR_NULL_POINTER) return 3;

    /* 2. Overflow-bypass attempt: pos = SIZE_MAX on `requires pos + 4 <= src.len` */
    uint8_t bytes[8] = {10, 20, 30, 40, 50, 60, 70, 80};
    uint8_t b = 0;
    if (read_at_plus4_checked(bytes, 8, 2, &b) != RHENIUM_CHECKED_OK || b != 60) return 4;
    if (read_at_plus4_checked(bytes, 8, SIZE_MAX, &b) != RHENIUM_CHECKED_ERR_PRECONDITION) return 5;
    if (read_at_plus4_checked(bytes, 8, SIZE_MAX - 2, &b) != RHENIUM_CHECKED_ERR_PRECONDITION) return 6;
    if (read_at_plus4_checked(NULL, 8, 0, &b) != RHENIUM_CHECKED_ERR_NULL_POINTER) return 7;

    /* 3. Overlap rejection on mutable/noalias slices (including partial overlap) */
    uint8_t buf[8] = {1, 2, 3, 4, 5, 6, 7, 8};
    uint8_t dst[4] = {0, 0, 0, 0};
    if (copy_buf_checked(dst, 4, buf, 4) != RHENIUM_CHECKED_OK) return 8;
    if (dst[0] != 1 || dst[3] != 4) return 9;
    if (copy_buf_checked(buf + 2, 4, buf, 4) != RHENIUM_CHECKED_ERR_OVERLAP) return 10;
    if (copy_buf_checked(buf, 4, buf + 2, 4) != RHENIUM_CHECKED_ERR_OVERLAP) return 11;
    if (copy_buf_checked(buf, 4, buf, 4) != RHENIUM_CHECKED_ERR_OVERLAP) return 12;
    /* Adjacent non-overlapping slices MUST succeed */
    if (copy_buf_checked(buf + 4, 4, buf, 4) != RHENIUM_CHECKED_OK) return 13;
    /* Empty slices (even with NULL pointer) MUST succeed when length matches */
    if (copy_buf_checked(NULL, 0, NULL, 0) != RHENIUM_CHECKED_OK) return 14;
    if (copy_buf_checked(dst, 4, buf, 3) != RHENIUM_CHECKED_ERR_PRECONDITION) return 15;

    /* 4. Overlapping two non-noalias const slices is allowed; noalias const overlap is rejected */
    uint32_t s = 0;
    if (sum_two_readonly_checked(buf, 4, buf, 4, &s) != RHENIUM_CHECKED_OK || s != 20) return 16;
    if (sum_noalias_readonly_checked(buf, 4, buf, 4, &s) != RHENIUM_CHECKED_ERR_OVERLAP) return 17;
    if (sum_noalias_readonly_checked(buf, 4, buf + 4, 4, &s) != RHENIUM_CHECKED_OK) return 18;

    /* 5. Slice byte-size overflow (`len * sizeof(u32)` overflows u64 / exceeds INT64_MAX) */
    uint32_t xs[2] = {3, 4};
    if (sum_u32_checked(xs, 2, &s) != RHENIUM_CHECKED_OK || s != 7) return 19;
    if (sum_u32_checked(xs, (SIZE_MAX / 4) + 1, &s) != RHENIUM_CHECKED_ERR_SIZE_OVERFLOW) return 20;

    /* 6. Refinements, enum validity, refined slice elements, and `out` overlap / NULL */
    uint8_t ok_items[3]  = {10, 50, 100};
    uint8_t bad_items[3] = {10, 101, 20};
    uint32_t written = 0;
    uint8_t flag = 0;
    if (use_refined_checked(25, 1, ok_items, 3, &written, &flag) != RHENIUM_CHECKED_OK
        || written != 185 || flag != 1) return 21;
    if (use_refined_checked(101, 1, ok_items, 3, &written, &flag) != RHENIUM_CHECKED_ERR_REFINEMENT) return 22;
    if (use_refined_checked(25, 2, ok_items, 3, &written, &flag) != RHENIUM_CHECKED_ERR_REFINEMENT) return 23;
    if (use_refined_checked(25, 1, bad_items, 3, &written, &flag) != RHENIUM_CHECKED_ERR_REFINEMENT) return 24;
    if (use_refined_checked(25, 1, ok_items, 3, NULL, &flag) != RHENIUM_CHECKED_ERR_NULL_POINTER) return 25;
    if (use_refined_checked(25, 1, ok_items, 3, &written, (uint8_t*)&written) != RHENIUM_CHECKED_ERR_OVERLAP) return 26;

    /* 7. Array field of refined elements inside struct (`Pack.scores`) */
    struct Pack ok_pack = { { 10, 20, 30, 100 } };
    struct Pack bad_pack = { { 10, 20, 101, 40 } };
    uint32_t psum = 0;
    if (sum_pack_checked(&ok_pack, 1, &psum) != RHENIUM_CHECKED_OK || psum != 160) return 27;
    if (sum_pack_checked(&bad_pack, 1, &psum) != RHENIUM_CHECKED_ERR_REFINEMENT) return 28;

    /* 8. Struct invariant field `lo` must NOT be shadowed by parameter `lo` */
    struct Bound ok_b = { 2, 7 };
    struct Bound bad_b = { 9, 3 };
    uint32_t bres = 0;
    if (check_bound_shadow_checked(999, &ok_b, 1, &bres) != RHENIUM_CHECKED_OK || bres != 6) return 29;
    if (check_bound_shadow_checked(0, &bad_b, 1, &bres) != RHENIUM_CHECKED_ERR_REFINEMENT) return 30;

    /* 9. Pointer ABI alignment (`RHENIUM_CHECKED_ERR_MISALIGNED = 6`) */
    _Alignas(8) uint8_t unaligned_buf[16] = {0};
    if (sum_u32_checked((const uint32_t*)(unaligned_buf + 1), 2, &s) != RHENIUM_CHECKED_ERR_MISALIGNED) return 31;
    if (safe_div_checked(20, 4, (uint32_t*)(unaligned_buf + 1)) != RHENIUM_CHECKED_ERR_MISALIGNED) return 32;

    /* 10. Entry refinement validation on `out NonZero` parameter */
    uint32_t nz_ok = 5;
    uint32_t nz_bad = 0;
    uint32_t nz_ret = 0;
    if (inc_out_nonzero_checked(&nz_ok, &nz_ret) != RHENIUM_CHECKED_OK || nz_ret != 5 || nz_ok != 6) return 33;
    if (inc_out_nonzero_checked(&nz_bad, &nz_ret) != RHENIUM_CHECKED_ERR_REFINEMENT) return 34;

    /* 11. Memory-resident `bool` byte validation (`<= 1`) */
    uint8_t ok_flags[3] = { 0, 1, 1 };
    uint8_t bad_flags[3] = { 0, 2, 1 };
    uint32_t bcnt = 0;
    if (count_true_checked((const bool*)ok_flags, 3, &bcnt) != RHENIUM_CHECKED_OK || bcnt != 2) return 35;
    if (count_true_checked((const bool*)bad_flags, 3, &bcnt) != RHENIUM_CHECKED_ERR_REFINEMENT) return 36;

    /* 12. Unary minus of `INT8_MIN` (`-128`) in `requires` */
    int8_t i8_out = 0;
    if (accept_i8_min_checked(-128, &i8_out) != RHENIUM_CHECKED_OK || i8_out != -128) return 37;
    if (accept_i8_min_checked(-1, &i8_out) != RHENIUM_CHECKED_ERR_PRECONDITION) return 40;

    /* 13. `secret u8[]` with public `.len` contract succeeds cleanly */
    uint8_t skey[32] = {0};
    uint32_t klen = 0;
    if (secret_len_only_checked(skey, 32, &klen) != RHENIUM_CHECKED_OK || klen != 32) return 38;
    if (secret_len_only_checked(skey, 16, &klen) != RHENIUM_CHECKED_ERR_PRECONDITION) return 39;

    /* 14. >16-element array loop, nested `bool[4]` array, and raw `u32*` alignment */
    struct BigPack ok_bp = { { 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,100 } };
    struct BigPack bad_bp = ok_bp;
    bad_bp.scores[19] = 101;
    uint32_t bplast = 0;
    if (first_big_pack_checked(&ok_bp, 1, &bplast) != RHENIUM_CHECKED_OK || bplast != 100) return 41;
    if (first_big_pack_checked(&bad_bp, 1, &bplast) != RHENIUM_CHECKED_ERR_REFINEMENT) return 42;

    uint8_t ok_fr[4] = { 1, 0, 1, 0 };
    uint8_t bad_fr[4] = { 1, 0, 3, 0 };
    uint32_t fcnt = 0;
    if (count_flag_row_checked((const struct FlagRow*)ok_fr, 1, &fcnt) != RHENIUM_CHECKED_OK || fcnt != 2) return 43;
    if (count_flag_row_checked((const struct FlagRow*)bad_fr, 1, &fcnt) != RHENIUM_CHECKED_ERR_REFINEMENT) return 44;

    uint32_t aligned_u32 = 7;
    uint32_t rp_res = 0;
    if (check_raw_u32_ptr_checked(NULL, &rp_res) != RHENIUM_CHECKED_OK || rp_res != 0) return 45;
    if (check_raw_u32_ptr_checked(&aligned_u32, &rp_res) != RHENIUM_CHECKED_OK || rp_res != 1) return 46;
    if (check_raw_u32_ptr_checked((const uint32_t*)(unaligned_buf + 1), &rp_res) != RHENIUM_CHECKED_ERR_MISALIGNED) return 47;

    /* 15. Plain typed pointer field inside read-only slice element */
    struct PlainPtr ok_pp = { &aligned_u32 };
    struct PlainPtr null_pp = { NULL };
    struct PlainPtr bad_pp = { (const uint32_t*)(unaligned_buf + 1) };
    if (check_plain_ptr_slice_checked(&ok_pp, 1, &rp_res) != RHENIUM_CHECKED_OK || rp_res != 1) return 48;
    if (check_plain_ptr_slice_checked(&null_pp, 1, &rp_res) != RHENIUM_CHECKED_OK || rp_res != 0) return 49;
    if (check_plain_ptr_slice_checked(&bad_pp, 1, &rp_res) != RHENIUM_CHECKED_ERR_MISALIGNED) return 50;
    return 0;
}
)c";
		{
			FILE* fp = std::fopen(c_path.c_str(), "wb");
			ASSERT_NE(fp, nullptr);
			ASSERT_EQ(std::fwrite(c_harness.data(), 1, c_harness.size(), fp), c_harness.size());
			std::fclose(fp);
		}
		const char* const env_cc = std::getenv("RHENIUM_CC");
		const std::string cc_bin = (env_cc && env_cc[0] != '\0') ? env_cc : "clang";
		const std::string cc_cmd = "\"" + cc_bin + "\" -O2 -Wall -Wextra -Werror \"" + c_path
		                         + "\" \"" + obj_path + "\" -o \"" + exe_path + "\"";
		ASSERT_EQ(std::system(cc_cmd.c_str()), 0) << cc_cmd;
		EXPECT_EQ(RunExecutable(exe_path), 0);

		std::remove(obj_path.c_str());
		std::remove(hdr_path.c_str());
		std::remove(c_path.c_str());
		std::remove(exe_path.c_str());

		// 7. Fail-closed compile-time rejection on unexpressible `forall` requires clause
		//    and on `<sym>_checked` symbol collision.
		{
			CompileOptions bad_opts;
			bad_opts.input_name      = "bad_forall.rhn";
			bad_opts.link            = false;
			bad_opts.checked_exports = true;
			CompileResult bad_res = Compiler().Compile(R"rhn(
export c u8 first_nz(const u8[] xs)
requires xs.len > 0
requires forall (usize i in 0 .. xs.len) xs[i] != 0
{
    return xs[0];
}
)rhn", bad_opts);
			EXPECT_TRUE(HasErrors(bad_res.diagnostics));
		}
		{
			CompileOptions col_opts;
			col_opts.input_name      = "bad_collision.rhn";
			col_opts.link            = false;
			col_opts.checked_exports = true;
			CompileResult col_res = Compiler().Compile(R"rhn(
export c u32 foo(u32 x) { return x; }
export c u32 foo_checked(u32 x) { return x; }
)rhn", col_opts);
			EXPECT_TRUE(HasErrors(col_res.diagnostics));
		}

		// 8. Fail-closed compile-time rejections for uncheckable boundary constructs:
		//    - H1: Builtin call (`popcnt32`) in `requires` must NOT be treated as a cast!
		//    - H3: Struct containing a raw pointer to a refined type fails closed.
		//    - H5: `noalias` raw pointer parameter without length fails closed.
		//    - L2: `secret` parameter with runtime check (`requires` or refinement) fails closed.
		auto expect_checked_compile_error = [](const char* name, const std::string& src)
		{
			CompileOptions opts;
			opts.input_name      = name;
			opts.link            = false;
			opts.checked_exports = true;
			CompileResult r      = Compiler().Compile(src, opts);
			EXPECT_TRUE(HasErrors(r.diagnostics)) << name << " unexpectedly succeeded";
		};
		expect_checked_compile_error("bad_h1_builtin.rhn", R"rhn(
export c u32 pop_req(u32 x)
requires popcnt32(x) == 3
{
    return x;
}
)rhn");
		expect_checked_compile_error("bad_h3_ptr_field.rhn", R"rhn(
type Percent = u8 where 0 ..= 100;
struct BadPtr { const Percent* p; }
export c usize take_bad(const BadPtr[] xs) { return xs.len; }
)rhn");
		expect_checked_compile_error("bad_h5_noalias_ptr.rhn", R"rhn(
export c u32 take_noalias(noalias const u8* p) {
    return p != null ? u32(1) : u32(0);
}
)rhn");
		expect_checked_compile_error("bad_l2_secret_req.rhn", R"rhn(
export c u32 bad_secret_req(secret u32 x)
requires x > 0
{
    return 1;
}
)rhn");
		expect_checked_compile_error("bad_l2_secret_ref.rhn", R"rhn(
type NonZero = u32 where self != 0;
export c u32 bad_secret_ref(secret NonZero x) {
    _ = x;
    return 1;
}
)rhn");
		// Reject raw pointer mixed with `noalias`/mutable slice or `out` param
		// MUST fail closed at compile time so LLVM `noalias` can never be violated!
		expect_checked_compile_error("bad_raw_ptr_with_noalias_slice.rhn", R"rhn(
export c u8 mix_noalias(noalias u8[] dst, const u8* p)
requires dst.len > 0 && p != null
{
    dst[0] = 4;
    u8 v = 0;
    unsafe { v = *p; }
    return v;
}
)rhn");
		expect_checked_compile_error("bad_raw_ptr_with_out.rhn", R"rhn(
export c u8 mix_out(out u8 dst, const u8* p)
requires p != null
{
    dst = 4;
    u8 v = 0;
    unsafe { v = *p; }
    return v;
}
)rhn");
		expect_checked_compile_error("bad_struct_raw_ptr_with_noalias_slice.rhn", R"rhn(
struct PtrHolder { const u8* p; }
export c u8 mix_struct_ptr(noalias u8[] dst, const PtrHolder[] hs)
requires dst.len > 0 && hs.len > 0
{
    dst[0] = 4;
    return hs[0].p != null ? u8(1) : u8(0);
}
)rhn");
	}

	TEST(RheniumCompiler, ExplainProofAndExplainCodegenStructuredReportsMatchIrAndPreserveObjBytes)
	{
		const std::string source = R"rhn(
module explain.structured;

type EvenU32 = u32 where self % 2 == 0;
const u8[4] table = { 1, 2, 3, 4 };

export c u32 exact_half(EvenU32 x) {
    return x / 2;
}

export c i32 signed_step(i32 x)
requires x >= -1000 && x <= 1000
{
    return x + 1;
}

export c u32 lut_sum(noalias const u8[] xs, usize n)
requires n <= xs.len && n <= 8
{
    u32 acc = 0;
    for (usize i = 0; i < n; i += 1)
    invariant i <= n
    invariant acc <= u32(i) * 4
    {
        const u8 idx = xs[i] & 3;
        acc += u32(table[idx]);
    }
    return acc;
}

export c u64 ct_pick(secret bool cond, secret u64 a, secret u64 b) {
    return declassify(ct_select(cond, a, b));
}
)rhn";
		const std::string obj_base = TemporaryPath();
		const std::string obj_expl = TemporaryPath();

		CompileOptions base_opts;
		base_opts.input_name                  = "explain_structured.rhn";
		base_opts.opt_level                   = OptLevel::O0;
		base_opts.proof_options.strict_kernel = true;
		base_opts.object_path                 = obj_base;
		base_opts.link                        = false;

		CompileOptions expl_opts = base_opts;
		expl_opts.object_path    = obj_expl;
		expl_opts.explain_proof  = true;
		expl_opts.explain_codegen = true;

		const CompileResult base_res = Compiler().Compile(source, base_opts);
		const CompileResult expl_res = Compiler().Compile(source, expl_opts);
		ASSERT_FALSE(HasErrors(base_res.diagnostics));
		ASSERT_FALSE(HasErrors(expl_res.diagnostics));
		ASSERT_TRUE(base_res.object_emitted);
		ASSERT_TRUE(expl_res.object_emitted);
		EXPECT_FALSE(base_res.proof_report.has_value());
		EXPECT_FALSE(base_res.codegen_report.has_value());
		ASSERT_TRUE(expl_res.proof_report.has_value());
		ASSERT_TRUE(expl_res.codegen_report.has_value());

		// Bit-identical LLVM IR and object bytes with/without explain flags.
		EXPECT_EQ(base_res.llvm_ir, expl_res.llvm_ir);
		{
			std::ifstream f1(obj_base, std::ios::binary);
			std::ifstream f2(obj_expl, std::ios::binary);
			const std::string b1((std::istreambuf_iterator<char>(f1)), {});
			const std::string b2((std::istreambuf_iterator<char>(f2)), {});
			ASSERT_FALSE(b1.empty());
			EXPECT_EQ(b1, b2);
		}
		std::remove(obj_base.c_str());
		std::remove(obj_expl.c_str());

		// Verify proof report facts.
		const ProofExplainReport& pr = *expl_res.proof_report;
		EXPECT_EQ(pr.module_name, "explain.structured");
		EXPECT_TRUE(pr.proved);
		EXPECT_TRUE(pr.codegen_eligible);
		EXPECT_TRUE(pr.codegen_attempted);
		EXPECT_TRUE(pr.codegen_succeeded);
		EXPECT_TRUE(pr.kernel_verified);
		EXPECT_TRUE(pr.minimal_tcb_requested);
		EXPECT_TRUE(pr.minimal_tcb_passed);
		EXPECT_EQ(pr.prover_trusted_steps, 0u);
		bool saw_ct = false;
		for (const FunctionProofExplain& fn: pr.functions)
			if (fn.name == "ct_pick")
				saw_ct = fn.uses_secret_types;
		EXPECT_TRUE(saw_ct);

		// Verify codegen report proof-derived annotations at -O0 (before LLVM folds ops away).
		const CodegenExplainReport& cr = *expl_res.codegen_report;
		EXPECT_EQ(cr.opt_level, OptLevel::O0);
		EXPECT_GT(cr.total_nuw_ops, 0u);
		EXPECT_GT(cr.total_nsw_ops, 0u);
		EXPECT_GE(cr.total_noalias_params, 1u);
		EXPECT_GE(cr.total_range_metadata, 1u);
		EXPECT_GE(cr.total_udiv_exact_ops, 1u);
		EXPECT_GE(cr.total_ct_select_barriers, 1u);
		EXPECT_EQ(cr.total_trap_calls, 0u);
		EXPECT_TRUE(cr.ir_external_declarations.empty());
#if defined(__linux__)
		ASSERT_TRUE(cr.object_undefined_symbols.has_value());
		EXPECT_TRUE(cr.object_undefined_symbols->empty());
#endif
	}

	TEST(RheniumCompiler, ExplainCodegenHandlesLibcallsStringLiteralsAndEdgeIrConstructs)
	{
		// 1. Byte literal containing `= external ` must NOT be misclassified as an external global,
		//    and `u128` division on ELF64 surfaces real object-level `__udivti3` undefined symbol.
		const std::string obj = TemporaryPath();
		CompileOptions    opts;
		opts.input_name      = "edge_codegen.rhn";
		opts.target_triple   = "aarch64-none-elf";
		opts.opt_level       = OptLevel::O2;
		opts.object_path     = obj;
		opts.link            = false;
		opts.explain_codegen = true;
		const CompileResult res = Compiler().Compile(
			R"rhn(
module edge_codegen;
const u8[11] marker = b"= external ";
pub u128 div128(u128 a, u128 b)
requires b > 0
{
    wrapping {
        return (a / b) + u128(marker[0]);
    }
}
)rhn",
			opts
		);
		std::remove(obj.c_str());
		ASSERT_FALSE(HasErrors(res.diagnostics));
		ASSERT_TRUE(res.codegen_report.has_value());
		EXPECT_TRUE(res.codegen_report->ir_external_declarations.empty());
		ASSERT_TRUE(res.codegen_report->object_undefined_symbols.has_value());
		EXPECT_NE(
			std::find(
				res.codegen_report->object_undefined_symbols->begin(),
				res.codegen_report->object_undefined_symbols->end(),
				"__udivti3"
			),
			res.codegen_report->object_undefined_symbols->end()
		);

		// 1b. Big-endian ELF64 (`aarch64_be-none-elf`) undefined symbol reader must also work.
		{
			const std::string be_obj = TemporaryPath();
			CompileOptions    be_opts = opts;
			be_opts.target_triple     = "aarch64_be-none-elf";
			be_opts.object_path       = be_obj;
			const CompileResult be_res = Compiler().Compile(
				R"rhn(
module edge_codegen_be;
pub u128 div128(u128 a, u128 b)
requires b > 0
{
    wrapping {
        return a / b;
    }
}
)rhn",
				be_opts
			);
			std::remove(be_obj.c_str());
			ASSERT_FALSE(HasErrors(be_res.diagnostics));
			ASSERT_TRUE(be_res.codegen_report.has_value());
			ASSERT_TRUE(be_res.codegen_report->object_undefined_symbols.has_value());
			EXPECT_NE(
				std::find(
					be_res.codegen_report->object_undefined_symbols->begin(),
					be_res.codegen_report->object_undefined_symbols->end(),
					"__udivti3"
				),
				be_res.codegen_report->object_undefined_symbols->end()
			);
		}

		// 2. Direct IR analyzer unit test: trunc nuw, gep nuw, sdiv exact, traps, extern_weak,
		//    quoted LHS with ` = `, hex-escaped quoted symbols, and UTF-8-safe JSON escaping.
		const std::string synthetic_ir =
			"@str = private constant [20 x i8] c\"\\\" = external \\\\\\\" ;\" ; comment\n"
			"@\"ext\\20weak\" = extern_weak global i32\n"
			"define i32 @f(ptr noalias %p, i32 %noalias, i64 %n) {\n"
			"entry:\n"
			"  %g = getelementptr inbounds nuw i8, ptr %p, i64 %n\n"
			"  %t = trunc nuw nsw i64 %n to i32\n"
			"  %\"a = b\" = add nuw nsw i32 %t, 1\n"
			"  %d = sdiv exact i32 %\"a = b\", 2\n"
			"  call void @llvm.trap()\n"
			"  call void @llvm.ubsantrap(i8 0)\n"
			"  ret i32 %d\n"
			"}\n"
			"declare void @llvm.trap()\n"
			"declare void @llvm.ubsantrap(i8)\n"
			"declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n";
		const CodegenExplainReport rep = AnalyzeLLVMIRForExplain(
			synthetic_ir,
			std::string("bad\xffname"),
			OptLevel::O2,
			"x86_64-unknown-none-elf",
			"generic",
			""
		);
		EXPECT_EQ(rep.total_noalias_params, 1u);
		EXPECT_EQ(rep.total_nuw_ops, 3u);
		EXPECT_EQ(rep.total_nsw_ops, 2u);
		EXPECT_EQ(rep.total_sdiv_exact_ops, 1u);
		EXPECT_EQ(rep.total_trap_calls, 2u);
		ASSERT_EQ(rep.ir_external_declarations.size(), 1u);
		EXPECT_EQ(rep.ir_external_declarations[0], "ext weak");
		ASSERT_EQ(rep.memory_intrinsics.size(), 1u);
		const std::string json = FormatCodegenExplainJson(rep);
		EXPECT_NE(json.find("\"bad\\u00ffname\""), std::string::npos) << json;
		EXPECT_NE(json.find("\"abi\":\"sysv64\""), std::string::npos) << json;

		// 3. Multi-unit `CompileFiles` MUST preserve per-unit source attribution for warnings
		//    and errors (both when both units succeed and when a later unit fails).
		{
			const std::string p1             = TemporaryPath() + "_w1.rhn";
			const std::string p2             = TemporaryPath() + "_w2.rhn";
			const std::string p3             = TemporaryPath() + "_w3_fail.rhn";
			const std::string bad_cache_file = TemporaryPath() + "_not_a_dir";
			{
				std::ofstream f(p1, std::ios::binary);
				f << "module warn_u1;\npub u32 f(u32 x) requires x < 10 { return x + 1; }\n";
			}
			{
				std::ofstream f(p2, std::ios::binary);
				f << "module warn_u2;\nimport warn_u1;\npub u32 g() { return warn_u1.f(2); }\n";
			}
			{
				std::ofstream f(p3, std::ios::binary);
				f << "module warn_u3;\nimport warn_u1;\npub u32 h(u32 x) { return x + 1; }\n";
			}
			{
				// A regular file as a parent path guarantees ENOTDIR even when tests run as root
				// inside a container (e.g. manylinux release builds).
				std::ofstream f(bad_cache_file, std::ios::binary);
				f << "not a directory\n";
			}
			CompileOptions mf_opts;
			mf_opts.check_only                       = true;
			mf_opts.link                             = false;
			mf_opts.proof_options.function_cache_dir = bad_cache_file + "/sub";
			const CompileResult mf_res               = Compiler().CompileFiles({p1, p2}, mf_opts);
			EXPECT_FALSE(HasErrors(mf_res.diagnostics));
			bool saw_p1_warn = false;
			bool saw_p2_warn = false;
			for (const Diagnostic& d: mf_res.diagnostics)
			{
				if (d.severity == DiagnosticSeverity::Warning && d.file == p1)
					saw_p1_warn = true;
				if (d.severity == DiagnosticSeverity::Warning && d.file == p2)
					saw_p2_warn = true;
			}
			EXPECT_TRUE(saw_p1_warn);
			EXPECT_TRUE(saw_p2_warn);

			// When unit 2 fails, unit 1's warning MUST still be attributed to `p1`, not `p3`.
			const CompileResult mf_fail = Compiler().CompileFiles({p1, p3}, mf_opts);
			EXPECT_TRUE(HasErrors(mf_fail.diagnostics));
			bool saw_u1_warn_on_fail = false;
			bool saw_u3_err_on_fail  = false;
			for (const Diagnostic& d: mf_fail.diagnostics)
			{
				if (d.severity == DiagnosticSeverity::Warning && d.file == p1)
					saw_u1_warn_on_fail = true;
				if (d.severity == DiagnosticSeverity::Error && d.file == p3)
					saw_u3_err_on_fail = true;
			}
			EXPECT_TRUE(saw_u1_warn_on_fail);
			EXPECT_TRUE(saw_u3_err_on_fail);

			std::remove(p1.c_str());
			std::remove(p2.c_str());
			std::remove(p3.c_str());
			std::remove(bad_cache_file.c_str());
		}

		// 4. Library callers with unrecognized `--mattr` features MUST receive a structured
		//    Warning diagnostic without LLVM writing raw warnings to process stderr.
		{
			const std::string lib_obj = TemporaryPath();
			CompileOptions    feat_opts;
			feat_opts.input_name  = "bogus_feat.rhn";
			feat_opts.features    = "+bogus_nonexistent_feat";
			feat_opts.object_path = lib_obj;
			feat_opts.link        = false;

			int pipe_fds[2] = {-1, -1};
			ASSERT_EQ(::pipe(pipe_fds), 0);
			std::fflush(stderr);
			const int saved_stderr = ::dup(STDERR_FILENO);
			ASSERT_GE(saved_stderr, 0);
			ASSERT_GE(::dup2(pipe_fds[1], STDERR_FILENO), 0);
			::close(pipe_fds[1]);

			const CompileResult feat_res = Compiler().Compile(
				"export c u32 inc(u32 x) requires x < 10 { return x + 1; }\n",
				feat_opts
			);

			std::fflush(stderr);
			ASSERT_GE(::dup2(saved_stderr, STDERR_FILENO), 0);
			::close(saved_stderr);
			std::string raw_stderr;
			char        rbuf[256];
			for (;;)
			{
				const ssize_t n = ::read(pipe_fds[0], rbuf, sizeof(rbuf));
				if (n > 0)
					raw_stderr.append(rbuf, static_cast<std::size_t>(n));
				else
					break;
			}
			::close(pipe_fds[0]);
			std::remove(lib_obj.c_str());

			EXPECT_TRUE(raw_stderr.empty()) << "unexpected raw stderr: " << raw_stderr;
			EXPECT_FALSE(HasErrors(feat_res.diagnostics));
			EXPECT_TRUE(feat_res.object_emitted);
			bool saw_feat_warn = false;
			for (const Diagnostic& d: feat_res.diagnostics)
				if (d.severity == DiagnosticSeverity::Warning
				    && d.message.find("bogus_nonexistent_feat") != std::string::npos)
					saw_feat_warn = true;
			EXPECT_TRUE(saw_feat_warn);
		}
	}

	TEST(RheniumCompiler, ImportedSpecFunctionProvesUnderMinimalTcb)
	{
		const std::string dir_tmpl = "/tmp/rhenium-impspec-XXXXXX";
		std::vector<char> buf(dir_tmpl.begin(), dir_tmpl.end());
		buf.push_back('\0');
		char* dir_raw = mkdtemp(buf.data());
		ASSERT_NE(dir_raw, nullptr);
		const std::string dir(dir_raw);

		CompileOptions dep_opts;
		dep_opts.input_name                  = dir + "/dep.rhn";
		dep_opts.interface_path              = dir + "/spec_tcb.dep.rhi";
		dep_opts.object_path                 = dir + "/dep.o";
		dep_opts.link                        = false;
		dep_opts.proof_options.strict_kernel = true;
		const CompileResult dep_res = Compiler().Compile(
			R"rhn(
module spec_tcb.dep;
pub spec u32 next_val(u32 x) requires x < 100 { return x + 1; }
)rhn",
			dep_opts
		);
		ASSERT_FALSE(HasErrors(dep_res.diagnostics)) << dep_res.diagnostics.front().message;
		ASSERT_TRUE(dep_res.interface_emitted);

		CompileOptions cli_opts;
		cli_opts.input_name                  = dir + "/cli.rhn";
		cli_opts.module_paths.push_back(dir);
		cli_opts.certificate_path            = dir + "/cli.rhcert";
		cli_opts.object_path                 = dir + "/cli.o";
		cli_opts.link                        = false;
		cli_opts.proof_options.strict_kernel = true;
		cli_opts.explain_proof               = true;
		const CompileResult cli_res = Compiler().Compile(
			R"rhn(
module spec_tcb.cli;
import spec_tcb.dep as d;
pub u32 ok(u32 x)
requires x < 10
ensures result == d.next_val(x)
{
    return x + 1;
}
)rhn",
			cli_opts
		);
		EXPECT_FALSE(HasErrors(cli_res.diagnostics))
			<< (cli_res.diagnostics.empty() ? "" : cli_res.diagnostics.front().message);
		ASSERT_TRUE(cli_res.proof_report.has_value());
		EXPECT_TRUE(cli_res.proof_report->minimal_tcb_passed);
		EXPECT_EQ(cli_res.proof_report->prover_trusted_steps, 0u);
		EXPECT_EQ(cli_res.proof_report->rejected_obligations, 0u);

		std::remove((dir + "/dep.o").c_str());
		std::remove((dir + "/spec_tcb.dep.rhi").c_str());
		std::remove((dir + "/spec_tcb.dep.rhidoc").c_str());
		std::remove((dir + "/cli.o").c_str());
		std::remove((dir + "/cli.rhcert").c_str());
		rmdir(dir.c_str());
	}

	TEST(RheniumCompiler, ExportCConstStructImportedStructAndPubConstEndToEnd)
	{
		const std::string dir_tmpl = "/tmp/rhenium-cabi-ux-XXXXXX";
		std::vector<char> buf(dir_tmpl.begin(), dir_tmpl.end());
		buf.push_back('\0');
		char* dir_raw = mkdtemp(buf.data());
		ASSERT_NE(dir_raw, nullptr);
		const std::string dir(dir_raw);

		CompileOptions dep_opts;
		dep_opts.input_name                  = dir + "/dep.rhn";
		dep_opts.interface_path              = dir + "/cabi_ux.dep.rhi";
		dep_opts.object_path                 = dir + "/dep.o";
		dep_opts.link                        = false;
		dep_opts.proof_options.strict_kernel = true;
		const CompileResult dep_res = Compiler().Compile(
			R"rhn(
module cabi_ux.dep;
pub struct BoxCfg {
    u32 limit;
    u32 offset;
    invariant limit <= 1000 && offset <= limit;
}
pub export c++ u32 dep_read_limit(const BoxCfg c)
ensures result <= 1000
{
    return c.limit;
}
)rhn",
			dep_opts
		);
		ASSERT_FALSE(HasErrors(dep_res.diagnostics)) << dep_res.diagnostics.front().message;

		CompileOptions api_opts;
		api_opts.input_name                  = dir + "/api.rhn";
		api_opts.module_paths.push_back(dir);
		api_opts.object_path                 = dir + "/api.o";
		api_opts.header_path                 = dir + "/api.h";
		api_opts.link                        = false;
		api_opts.checked_exports             = true;
		api_opts.verify_translation          = true;
		api_opts.proof_options.strict_kernel = true;
		const CompileResult api_res = Compiler().Compile(
			R"rhn(
module cabi_ux.api;
import cabi_ux.dep as d;

pub const i32 ERR_OK = 0;
pub const i32 ERR_BAD = -1;
pub const u32 MAGIC = 0x1234u32;
pub const i32 EINVAL = 22;

export c u32 add_two_cfgs(const d.BoxCfg a, const d.BoxCfg b) {
    return d.dep_read_limit(a) + b.offset;
}

export c i32 copy_cfg(const d.BoxCfg src, out d.BoxCfg dst) {
    dst = d.BoxCfg { .limit = src.limit, .offset = src.offset };
    return ERR_OK;
}

// P1-1 regression: unchecked `export c` snapshots `const Struct` on entry so mutating
// an overlapping C buffer `buf` cannot corrupt `c.offset` mid-body.
export c u8 write_then_read_offset(const d.BoxCfg c, u8[] buf)
requires usize(c.offset) < buf.len && buf.len >= 8
{
    buf[0] = 0xFF;
    buf[1] = 0xFF;
    buf[2] = 0xFF;
    buf[3] = 0xFF;
    buf[4] = 0xFF;
    buf[5] = 0xFF;
    buf[6] = 0xFF;
    buf[7] = 0xFF;
    return buf[usize(c.offset)];
}

export c++ u32 cxx_read_offset(const d.BoxCfg c) {
    return c.offset;
}
)rhn",
			api_opts
		);
		ASSERT_FALSE(HasErrors(api_res.diagnostics)) << api_res.diagnostics.front().message;
		ASSERT_TRUE(api_res.object_emitted);
		ASSERT_TRUE(api_res.header_emitted);

		const std::string c_src = dir + "/driver.c";
		{
			std::ofstream out(c_src);
			out << "#include \"api.h\"\n"
			    << "int main(void) {\n"
			    << "    if (RHN_CABI_UX_API_ERR_OK != 0) return 1;\n"
			    << "    if (RHN_CABI_UX_API_ERR_BAD != -1) return 2;\n"
			    << "    if (RHN_CABI_UX_API_MAGIC != 0x1234u) return 3;\n"
			    << "    rhn_7cabi_ux3dep6BoxCfg cfg = { 100u, 25u };\n"
			    << "    rhn_7cabi_ux3dep6BoxCfg dst = { 0u, 0u };\n"
			    << "    uint32_t sum = 0;\n"
			    << "    /* Two read-only const Struct params MAY alias the same object! */\n"
			    << "    if (add_two_cfgs_checked(&cfg, &cfg, &sum) != RHENIUM_CHECKED_OK) return 4;\n"
			    << "    if (sum != 125u) return 5;\n"
			    << "    /* Null const Struct pointer rejected cleanly. */\n"
			    << "    if (add_two_cfgs_checked(NULL, &cfg, &sum) != RHENIUM_CHECKED_ERR_NULL_POINTER) return 6;\n"
			    << "    /* Invariant violation in const Struct rejected cleanly. */\n"
			    << "    rhn_7cabi_ux3dep6BoxCfg bad_inv = { 100u, 200u };\n"
			    << "    if (add_two_cfgs_checked(&bad_inv, &cfg, &sum) != RHENIUM_CHECKED_ERR_REFINEMENT) return 7;\n"
			    << "    /* Overlap between const Struct and out Struct rejected cleanly. */\n"
			    << "    int32_t rc = -99;\n"
			    << "    if (copy_cfg_checked(&cfg, &cfg, &rc) != RHENIUM_CHECKED_ERR_OVERLAP) return 8;\n"
			    << "    /* Disjoint copy succeeds. */\n"
			    << "    if (copy_cfg_checked(&cfg, &dst, &rc) != RHENIUM_CHECKED_OK) return 9;\n"
			    << "    if (rc != RHN_CABI_UX_API_ERR_OK || dst.limit != 100u || dst.offset != 25u) return 10;\n"
			    << "    /* P1-1: Unchecked call with overlapping const Struct and mutable buffer\n"
			    << "       must still use entry snapshot of c.offset (0), not overwritten 0xFFFFFFFF! */\n"
			    << "    rhn_7cabi_ux3dep6BoxCfg overlap_cfg = { 8u, 0u };\n"
			    << "    if (write_then_read_offset(&overlap_cfg, (uint8_t*)&overlap_cfg, sizeof(overlap_cfg)) != 0xFFu) return 11;\n"
			    << "    return 0;\n"
			    << "}\n";
		}
		const std::string exe = dir + "/driver";
		// Link BOTH dep.o and api.o to verify P1-4 cross-module `export c++` symbol parity!
		const std::string cmd =
			"clang -std=c11 -Wall -Wextra -Werror -Wpedantic -I" + dir + " " + c_src + " "
			+ dir + "/api.o " + dir + "/dep.o -o " + exe;
		ASSERT_EQ(std::system(cmd.c_str()), 0) << cmd;
		EXPECT_EQ(RunExecutable(exe), 0);

		// Also verify C++20 strict compilation even AFTER `#include <cerrno>` & `<cstdio>` (P1-6).
		const std::string cxx_cmd =
			"clang++ -std=c++20 -Wall -Wextra -Werror -Wpedantic -x c++ -fsyntax-only -I"
			+ dir
			+ " - <<'EOF'\n#include <cerrno>\n#include <cstdio>\n#include \"api.h\"\n#include \"api.h\"\nEOF";
		EXPECT_EQ(std::system(cxx_cmd.c_str()), 0);

		std::remove(exe.c_str());
		std::remove(c_src.c_str());
		std::remove((dir + "/api.h").c_str());
		std::remove((dir + "/api.o").c_str());
		std::remove((dir + "/dep.o").c_str());
		std::remove((dir + "/cabi_ux.dep.rhi").c_str());
		std::remove((dir + "/cabi_ux.dep.rhidoc").c_str());
		rmdir(dir.c_str());
	}

	TEST(RheniumCompiler, MinimalTcbFarkasTernarySubsliceStructAssignAndAliasedCompoundLoopBounds)
	{
		// Regression tests for P0 `--minimal-tcb` Farkas certificate grounding bugs and
		// P1 compound-term alias materialization across loop updates:
		// 1. Ternary sub-slice bound `const usize n = (raw_n <= buf.len) ? raw_n : buf.len`
		//    passed to two calls (`buf[0..n]`) under `--minimal-tcb`.
		// 2. Whole-struct assignment `info = tmp;` after setting a bounded field `tmp.len`
		//    checked against `ensures usize(info.len) <= src.len - off` under `--minimal-tcb`.
		// 3. Compound inequality `dst.len - wp >= n + 1` surviving `const usize base = wp;`
		//    materialization before `wp = base + n + 1;` inside a loop under `--minimal-tcb`.
		const std::vector<std::pair<std::string, std::string>> cases = {
			{"farkas_ternary_subslice", R"rhn(
module repro.farkas_subslice;
u64 sink1(const u8[] s) { return u64(s.len); }
u64 sink2(const u8[] s) { return u64(s.len); }
pub u64 repro(const u8[] buf, usize raw_n)
requires buf.len <= 1048576
{
    const usize n = (raw_n <= buf.len) ? raw_n : buf.len;
    const u64 a = sink1(buf[0..n]);
    const u64 b = sink2(buf[0..n]);
    wrapping { return a + b; }
}
)rhn"},
			{"farkas_struct_assign_ensures", R"rhn(
module repro.farkas_struct_ensures;
pub struct Info {
    u32 len;
    u8 flag;
}
pub i32 parse(const u8[] src, usize off, out Info info)
requires src.len <= 1048576
requires off <= src.len
ensures usize(info.len) <= src.len - off
modifies info
{
    info.len = 0u32;
    info.flag = 0u8;
    if (src.len - off < 4) { return -1; }
    Info tmp;
    tmp.len = 0u32;
    tmp.flag = src[off];
    usize p = off + 4;
    if (tmp.flag != 0u8) {
        while (p < src.len && src[p] != 0u8)
        invariant p >= off + 4 && p <= src.len
        decreases src.len - p {
            p += 1;
        }
        if (p >= src.len) { return -1; }
        p += 1;
    }
    tmp.len = u32(p - off);
    info = tmp;
    return 0;
}
)rhn"},
			{"aliased_compound_loop_bound", R"rhn(
module repro.slice_len;
pub usize copy_two(noalias u8[] dst, usize n)
requires dst.len <= 1024
modifies dst
{
    usize wp = 0;
    for (usize step = 0; step < 4; step++)
    invariant step <= 4
    invariant wp <= dst.len
    decreases 4 - step {
        if (n > 10 || dst.len - wp < n + 1) { return wp; }
        const usize base = wp;
        for (usize i = 0; i < n; i++)
        invariant i <= n
        decreases n - i {
            dst[base + i] = 0u8;
        }
        dst[base + n] = 1u8;
        wp = base + n + 1;
    }
    return wp;
}
)rhn"},
		};
		for (const auto& [name, src]: cases)
		{
			CompileOptions opts;
			opts.input_name                  = name + ".rhn";
			opts.check_only                  = true;
			opts.proof_options.strict_kernel = true;
			const CompileResult res          = Compiler().Compile(src, opts);
			EXPECT_FALSE(HasErrors(res.diagnostics))
				<< name << ": "
				<< (res.diagnostics.empty() ? "" : res.diagnostics.front().message)
				<< " | " << (res.diagnostics.empty() ? "" : res.diagnostics.front().detail);
		}
	}
}  // namespace
