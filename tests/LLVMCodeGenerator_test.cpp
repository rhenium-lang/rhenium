#include "LLVMCodeGenerator.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>
#include <string_view>

namespace
{
	using namespace Rhenium;

	LLVMCodegenOptions UnoptimizedOptions()
	{
		LLVMCodegenOptions options;
		options.optimize = false;
		return options;
	}

	std::string HostU8Type()
	{
#if defined(__aarch64__) && !defined(__APPLE__)
		return "i8";
#else
		return "zeroext i8";
#endif
	}

	TEST(RheniumLLVMCodeGenerator, EmitsVerifiedIRWithRealAugmentedAssignment)
	{
		const std::string source = R"rhn(
i32 main() {
    i32 value = 1i32;
    value += 2i32;
    return value;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("define i32 @main"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("add nsw i32"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("OpCode"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, RestoresNoWrapFlagsAfterALexicalWrappingBlock)
	{
		const std::string source = R"rhn(
u8 three() {
    u8 value = 1u8;
    wrapping {
        value += 1u8;
    }
    value += 1u8;
    return value;
}

i32 main() {
    return three() == 3u8 ? 0i32 : 1i32;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("add i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("add nuw i8"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, HandlesBuilderFoldedConstantArithmeticBeforeFlagging)
	{
		const std::string source = "i32 main() { return 1i32 + 2i32; }";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("ret i32 3"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, LowersContextualIntegerTreesAtTheirSelectedWidth)
	{
		const std::string source = R"rhn(
u32 sum() { return (1 + 2) + (3 + 4); }
i32 minus_one() { return -1; }
u8 middle_byte(u16 value) { return value.bits[1 + 1..8 + 2]; }
i32 main() { return sum() == 10 && minus_one() == -1 ? 0 : 1; }
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("define internal i32 @sum"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("ret i32 10"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("define internal i32 @minus_one"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("ret i32 -1"), std::string::npos);
		EXPECT_NE(
			generated.llvm_ir.find("define internal " + HostU8Type() + " @middle_byte"),
			std::string::npos
		);
		EXPECT_NE(generated.llvm_ir.find("lshr i16"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("i64 10"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, EmitsProvedGlobalArithmeticAndNegativeConstantsExactly)
	{
		const std::string source = R"rhn(
const u16 sum = 250u16 + 10u16;
const i8 negative = -1i8;
const bool truth = bool(2u8);

i32 main() {
    return sum == 260u16 && negative == -1i8 && truth ? 0i32 : 1i32;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("@sum = internal constant i16 260"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@negative = internal constant i8 -1"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@truth = internal constant i1 true"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, LowersEverySupportedIeeeWidthAndNumericConversion)
	{
		const std::string source = R"rhn(
const float64 negative = -1.25float64;
enum Flag: u8 { clear, set }

float16 half_add(float16 left, float16 right) { return left + right; }
float32 blend(float32 left, float32 right) {
    float32 result = (left + right) * .5;
    result += .25;
    return result;
}
float64 ratio(float64 left, float64 right) { return left / right; }
float128 quad_multiply(float128 left, float128 right) { return left * right; }
float64 widen(float32 value) { return float64(value); }
float32 narrow(float64 value) { return float32(value); }
float64 from_count(u32 value) { return float64(value); }
float64 from_signed(i32 value) { return float64(value); }
float32 from_bool(bool value) { return float32(value); }
float32 from_flag(Flag value) { return float32(value); }
float32 contextual_conversion() { return float32(1.25); }
bool ordered(float64 left, float64 right) { return left < right; }
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("define internal half @half_add"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("define internal float @blend"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("define internal double @ratio"), std::string::npos);
		EXPECT_NE(
			generated.llvm_ir.find("define internal fp128 @quad_multiply"),
			std::string::npos
		);
		EXPECT_NE(generated.llvm_ir.find("fadd float"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fdiv double"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fmul fp128"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fpext float"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fptrunc double"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("uitofp i32"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("sitofp i32"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("uitofp i1"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("uitofp i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fcmp olt double"), std::string::npos);
		EXPECT_NE(
			generated.llvm_ir.find("@negative = internal constant double -1.250000e+00"),
			std::string::npos
		);
	}

	TEST(RheniumLLVMCodeGenerator, LowersSlicesAsPointerLengthArguments)
	{
		const std::string source = R"rhn(
u8 first(noalias const u8[] input)
requires input.len > 0
{
    return input[0usize];
}

export u8 exported_first(noalias const u8[] input)
requires input.len > 0
{
    return input[0usize];
}

const u8[3] data = b"abc";

i32 main() {
    return i32(first(data));
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));

		LLVMCodegenOptions options;
		options.optimize = false;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, options);
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(
			generated.llvm_ir.find(
				"define internal " + HostU8Type() + " @first(ptr noalias readonly"
			),
			std::string::npos
		);
		EXPECT_NE(
			generated.llvm_ir.find(
				"define " + HostU8Type() + " @exported_first(ptr noalias readonly"
			),
			std::string::npos
		);
		EXPECT_EQ(generated.llvm_ir.find("define internal i8 @exported_first"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("i64 %input.len"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("call " + HostU8Type() + " @first"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("icmp"), std::string::npos)
			<< "requires clauses are proof facts, not runtime checks";
	}

	TEST(RheniumLLVMCodeGenerator, EmitsCAndItaniumCxxExportSymbols)
	{
		const std::string source = R"rhn(
module example.math;

export c u32 c_identity(u32 value) { return value; }
export c++ u32 identity(u32 value) { return value; }
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("define i32 @c_identity(i32"), std::string::npos);
		EXPECT_NE(
			generated.llvm_ir.find("define i32 @_ZN7example4math8identityEj(i32"),
			std::string::npos
		);
		EXPECT_EQ(generated.llvm_ir.find("define internal i32 @c_identity"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, RejectsCxxExportsOutsideTheImplementedLp64LinuxAbi)
	{
		ParseResult parsed =
			Parser("export c++ u32 value(u32 input) { return input; }").ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		LLVMCodegenOptions options;
		options.target_triple = "x86_64-pc-windows-gnu";
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, options);
		EXPECT_TRUE(HasErrors(generated.diagnostics));
		ASSERT_FALSE(generated.diagnostics.empty());
		EXPECT_NE(
			generated.diagnostics.front().message.find("LP64"),
			std::string::npos
		);
		EXPECT_TRUE(generated.llvm_ir.empty());

		// Darwin LP64 targets (`arm64-apple-darwin`) support C++ exports with Darwin's
		// `int64_t = long long` ('x') / `uint64_t = unsigned long long` ('y') mangling.
		{
			ParseResult darwin_parsed = Parser(R"rhn(
module fuzz.interop;
enum OpKind : u8 { add = 0 }
export c++ i64 cxx_dispatch(OpKind op, i32 a, i32 b, out i64 diff) {
    diff = 0;
    return 0;
}
export c++ void mixed_ptrs(const u64* a, const usize* b, const u64* c, isize d) {
    _ = a;
    _ = b;
    _ = c;
    _ = d;
}
)rhn")
			                                .ParseModule();
			ASSERT_FALSE(HasErrors(darwin_parsed.diagnostics));
			SemanticModel darwin_sem = TypeChecker().Check(*darwin_parsed.module);
			ASSERT_FALSE(HasErrors(darwin_sem.diagnostics));
			Prover().Prove(*darwin_parsed.module, darwin_sem);
			ASSERT_TRUE(darwin_sem.proof_complete);

			LLVMCodegenOptions darwin_opts = UnoptimizedOptions();
			darwin_opts.target_triple      = "arm64-apple-darwin";
			LLVMCodegenResult darwin_gen =
				LLVMCodeGenerator().Generate(*darwin_parsed.module, darwin_sem, darwin_opts);
			ASSERT_FALSE(HasErrors(darwin_gen.diagnostics))
				<< (darwin_gen.diagnostics.empty() ? "" : darwin_gen.diagnostics.front().detail);
			EXPECT_NE(
				darwin_gen.llvm_ir.find("@_ZN4fuzz7interop12cxx_dispatchENS0_6OpKindEiiPx("),
				std::string::npos
			) << darwin_gen.llvm_ir;
			EXPECT_NE(
				darwin_gen.llvm_ir.find("@_ZN4fuzz7interop10mixed_ptrsEPKyPKmS2_l("),
				std::string::npos
			) << darwin_gen.llvm_ir;
		}
	}

	TEST(RheniumLLVMCodeGenerator, RefusesToRunWithoutACompletedProof)
	{
		ParseResult parsed = Parser("i32 main() { return 0i32; }").ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_TRUE(semantics.type_checked);
		ASSERT_FALSE(semantics.proof_checked);

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		EXPECT_TRUE(HasErrors(generated.diagnostics));
		EXPECT_TRUE(generated.llvm_ir.empty());
		EXPECT_FALSE(generated.object_emitted);
	}

	TEST(RheniumLLVMCodeGenerator, WrappingSignedDivisionHasDefinedMinimumOverflowSemantics)
	{
		const std::string source = R"rhn(
i8 divide(i8 left, i8 right)
requires right != 0i8
{
    wrapping {
        return left / right;
    }
}

i32 main() {
    return i32(divide(6i8, 2i8));
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("icmp eq i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("sdiv i8"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("sdiv i9"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, ZeroExtendsNarrowUnsignedIndexesForGep)
	{
		const std::string source = R"rhn(
i32 select(u8 index) {
    u8[256] data;
    return i32(data[index]);
}

i32 main() {
    return select(200u8);
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("alloca [256 x i8]"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("zext i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("to i64"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, ConvertsProvedShiftCountToTheLeftOperandWidth)
	{
		const std::string source = R"rhn(
u32 shift(u32 value, u8 amount)
requires amount < 32u8
{
    wrapping {
        return value << amount;
    }
}

i32 main() {
    return shift(3u32, 2u8) == 12u32 ? 0i32 : 1i32;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("zext i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("shl i32"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("shl nuw i32"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, GivesRuntimeArraysAutomaticCleanupOnEveryExit)
	{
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
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		auto count_occurrences = [&](std::string_view text)
		{
			std::size_t count  = 0;
			std::size_t offset = 0;
			while ((offset = generated.llvm_ir.find(text, offset)) != std::string::npos)
			{
				++count;
				offset += text.size();
			}
			return count;
		};
		EXPECT_EQ(count_occurrences("call ptr @calloc"), 3u);
		EXPECT_EQ(count_occurrences("call void @free"), 6u);
		EXPECT_EQ(count_occurrences("call void @abort"), 3u);
		EXPECT_NE(
			generated.llvm_ir.find("call void @free(ptr %nested.storage)"),
			std::string::npos
		);
		EXPECT_NE(
			generated.llvm_ir.find("call void @free(ptr %jumped.storage)\n  br label %label.retry"),
			std::string::npos
		) << "a backward goto must end the current automatic-array lifetime";
	}

	TEST(RheniumLLVMCodeGenerator, ConvertsRuntimeArraysToTemporarySliceArguments)
	{
		const std::string source = R"rhn(
u8 first(const u8[] input)
requires input.len > 0usize
{
    return input[0usize];
}

u8 allocate_and_call(usize count)
requires count > 0usize
{
    u8[count] values;
    values[0usize] = 5u8;
    return first(values);
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		const std::size_t call = generated.llvm_ir.find(
			"call " + HostU8Type() + " @first(ptr %values.storage, i64"
		);
		const std::size_t cleanup = generated.llvm_ir.find("call void @free(ptr %values.storage)");
		ASSERT_NE(call, std::string::npos);
		ASSERT_NE(cleanup, std::string::npos);
		EXPECT_LT(call, cleanup) << "the call-bounded slice view must be consumed before cleanup";
	}

	TEST(RheniumLLVMCodeGenerator, RunsLlvmO2MiddleEndPassesAndInlinesAlwaysInlineFunctions)
	{
		const std::string source = R"rhn(
inline u32 add1(u32 value)
requires value < u32.max
{
    return value + 1;
}

export c u32 compute(u32 value)
requires value < u32.max
{
    u32 next = add1(value);
    return next;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenOptions options;
		options.optimize = true;
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, options);
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_EQ(generated.llvm_ir.find("alloca"), std::string::npos)
			<< "O2 mem2reg should promote scalar allocas";
		EXPECT_EQ(generated.llvm_ir.find("call i32 @add1"), std::string::npos)
			<< "O2 pass pipeline should inline `inline` functions";
		EXPECT_NE(generated.llvm_ir.find("add nuw i32"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, EmitsNativeWidthSignedI64DivisionWithoutWideningToI65)
	{
		const std::string source = R"rhn(
export c i64 checked_half(i64 value) {
    return value / 2;
}

export c i64 wrap_div(i64 left, i64 right)
requires right != 0
{
    wrapping {
        return left / right;
    }
}

export c i64 signed_rem(i64 left, i64 right)
requires right != 0
{
    return left % right;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult unoptimized =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(unoptimized.diagnostics));
		EXPECT_EQ(unoptimized.llvm_ir.find("i65"), std::string::npos);
		EXPECT_NE(unoptimized.llvm_ir.find("sdiv i64"), std::string::npos);
		EXPECT_NE(unoptimized.llvm_ir.find("srem i64"), std::string::npos);

		LLVMCodegenOptions optimized_options;
		optimized_options.optimize = true;
		LLVMCodegenResult optimized =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, optimized_options);
		ASSERT_FALSE(HasErrors(optimized.diagnostics));
		EXPECT_EQ(optimized.llvm_ir.find("i65"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, EmitsGlobalConstantsReferencingEarlierSignedFloatAndArrayGlobals)
	{
		const std::string source = R"rhn(
const i32 a = -1;
const i32 b = a;
const u32 c = 10;
const u32 d = c + 5;
const float64 f = 1.25;
const float64 g = -f;
const u8[3] s = b"abc";
const u8[3] t = s;

i32 main() {
    return b == -1 && d == 15 && g == -1.25 && t[1] == b'b' ? 0 : 1;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("@b = internal constant i32 -1"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@d = internal constant i32 15"), std::string::npos);
		EXPECT_NE(
			generated.llvm_ir.find("@g = internal constant double -1.250000e+00"),
			std::string::npos
		);
		EXPECT_NE(
			generated.llvm_ir.find("@t = internal constant [3 x i8] c\"abc\""),
			std::string::npos
		);
	}

	TEST(RheniumLLVMCodeGenerator, EmitsExactFiniteCheckRoundingIntrinsicsAndFPToInt)
	{
		const std::string source = R"rhn(
export c bool check_finite(float64 x) {
    return finite(x);
}

export c i32 round_all(float64 x)
requires x >= -100.0 && x <= 100.0
{
    return i32(trunc(x)) + i32(floor(x)) + i32(ceil(x)) + i32(round(x));
}

export c u8 to_u8(float64 x)
requires x >= 0.0 && x <= 255.0
{
    return u8(round(x));
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("fsub double"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fcmp oeq double"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@llvm.trunc.f64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@llvm.floor.f64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@llvm.ceil.f64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@llvm.round.f64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fptosi double"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("fptoui double"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, EmitsValidDwarfDebugInfoAtO0AndO2)
	{
		const std::string source = R"rhn(
enum Mode : u8 { fast = 1, slow = 2 }

struct Point {
    i32 x;
    i32 y;
}

union MaybeInt {
    void none;
    i32 value;
}

inline i32 add_point(Point p, out i32 sum_out)
requires p.x >= -1000 && p.x <= 1000
requires p.y >= -1000 && p.y <= 1000
ensures result >= -2000 && result <= 2000
{
    const i32 total = p.x + p.y;
    sum_out = total;
    return total;
}

export c i32 inspect_all(const u8[] data, Mode mode)
requires data.len > 0
{
    Point pt = { .x = 3, .y = 4 };
    i32 out_val = 0;
    const i32 s = add_point(pt, out_val);
    MaybeInt m = .value(s);
    i32 result = 0;
    match m {
        .none => { result = 0; }
        .value(v) => {
            if (mode == .fast) {
                const i32 bonus = i32(data[0]);
                result = v + bonus;
            } else {
                result = v;
            }
        }
    }
    return result;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		// Default (debug_info = false): no DWARF metadata emitted.
		LLVMCodegenResult no_dbg =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(no_dbg.diagnostics));
		EXPECT_EQ(no_dbg.llvm_ir.find("!DICompileUnit"), std::string::npos);

		// -O0 with debug_info = true.
		LLVMCodegenOptions o0_dbg = UnoptimizedOptions();
		o0_dbg.source_path        = "/tmp/sample/debug_demo.rhn";
		o0_dbg.debug_info         = true;
		LLVMCodegenResult res_o0 =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, o0_dbg);
		ASSERT_FALSE(HasErrors(res_o0.diagnostics)) << res_o0.diagnostics.front().detail;
		EXPECT_NE(res_o0.llvm_ir.find("!DICompileUnit"), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("filename: \"debug_demo.rhn\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("directory: \"/tmp/sample\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DISubprogram(name: \"inspect_all\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DILocalVariable(name: \"pt\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DILocalVariable(name: \"bonus\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DICompositeType(tag: DW_TAG_structure_type, name: \"Point\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DICompositeType(tag: DW_TAG_enumeration_type, name: \"Mode\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("!DILexicalBlock("), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("\"Dwarf Version\""), std::string::npos);
		EXPECT_NE(res_o0.llvm_ir.find("\"Debug Info Version\""), std::string::npos);

		// -O2 with debug_info = true (verifies inlining preserves valid debug metadata!).
		LLVMCodegenOptions o2_dbg;
		o2_dbg.source_path = "/tmp/sample/debug_demo.rhn";
		o2_dbg.optimize    = true;
		o2_dbg.debug_info  = true;
		LLVMCodegenResult res_o2 =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, o2_dbg);
		ASSERT_FALSE(HasErrors(res_o2.diagnostics)) << res_o2.diagnostics.front().detail;
		EXPECT_NE(res_o2.llvm_ir.find("!DICompileUnit"), std::string::npos);
		EXPECT_NE(res_o2.llvm_ir.find("!DISubprogram(name: \"inspect_all\""), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, LowersFallibleRuntimeArrayWithoutAbort)
	{
		const std::string source = R"rhn(
void mark(out u32 flag) {
    flag = 1;
}

export c i32 try_alloc(usize n, out u32 cleanup_ran)
requires n <= 4096
{
    cleanup_ran = 0;
    defer mark(cleanup_ran);
    u8[n] buf else {
        return -1;
    };
    return buf.len > 0 ? i32(buf[0]) : 0;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		CheckOptions opts;
		opts.forbid_abort_alloc = true;
		SemanticModel semantics = TypeChecker().Check(*parsed.module, {}, opts);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("@calloc"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@free"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("allocation.failed:"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("allocation.ready:"), std::string::npos);
		// Fallible allocation must emit zero references to `@abort`!
		EXPECT_EQ(generated.llvm_ir.find("@abort"), std::string::npos) << generated.llvm_ir;
	}

	TEST(RheniumLLVMCodeGenerator, LowersStructFieldsNamedBitsAndLen)
	{
		const std::string source = R"rhn(
struct BitBuf {
    u32 bits;
    usize len;
    u8[4] bytes;
};

struct ArrayBits {
    u8[4] bits;
};

export c u32 read_struct_bits_and_len(u32 x)
requires x <= 32
{
    BitBuf b = { .bits = x, .len = 4, .bytes = { 1, 2, 3, 4 } };
    ArrayBits a = { .bits = { 10, 20, 30, 40 } };
    const u32 low = u32(x.bits[0..4]);
    return b.bits + u32(b.len) + u32(a.bits[1]) + low;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics)) << semantics.diagnostics.front().message;
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, UnoptimizedOptions());
		ASSERT_FALSE(HasErrors(generated.diagnostics)) << generated.diagnostics.front().detail;
	}

	TEST(RheniumLLVMCodeGenerator, PassesConstStructByReadOnlyPointerWithoutCopy)
	{
		const std::string source = R"rhn(
struct BigTable {
    u16[512] fast;
    u32 tag;
};

u32 lookup_table(const BigTable tbl, usize idx)
requires idx < 512
{
    return u32(tbl.fast[idx]) + (tbl.tag & 1023);
}

void swap_with_copy(const BigTable src, out BigTable dst) {
    dst.tag = 999;
    dst.fast[0] = u16(src.tag & 65535);
}

export c u32 run_const_struct_calls(usize idx)
requires idx < 512
{
    BigTable t;
    for (usize i = 0; i < 512; i++)
    invariant i <= 512
    decreases 512 - i
    {
        t.fast[i] = u16(i);
    }
    t.tag = 42;
    const u32 a = lookup_table(t, idx);
    swap_with_copy(t, t);
    return (a & 65535) + u32(t.fast[0]) + (t.tag & 1023);
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics)) << semantics.diagnostics.front().message;
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		LLVMCodegenOptions opts = UnoptimizedOptions();
		opts.debug_info         = true;
		opts.source_path        = "/tmp/const_struct.rhn";
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, opts);
		ASSERT_FALSE(HasErrors(generated.diagnostics)) << generated.diagnostics.front().detail;

		// `lookup_table` must receive `const BigTable` as a `ptr nonnull readonly`, never by value!
		EXPECT_NE(generated.llvm_ir.find("define internal i32 @lookup_table(ptr nonnull readonly %tbl"), std::string::npos)
			<< generated.llvm_ir;
		// Non-aliased call `lookup_table(t, idx)` must NOT emit a temp copy alloca for `t`!
		EXPECT_NE(generated.llvm_ir.find("call i32 @lookup_table(ptr nonnull readonly %t"), std::string::npos)
			<< generated.llvm_ir;
		// Aliased call `swap_with_copy(t, t)` MUST materialize a temp copy so `dst.tag = 999`
		// cannot clobber `src.tag`!
		EXPECT_NE(generated.llvm_ir.find("%const.struct.arg"), std::string::npos)
			<< generated.llvm_ir;
	}

	TEST(RheniumLLVMCodeGenerator, LowersPortableWideBitAndSimdIntrinsicsAndNativeCpu)
	{
		const std::string source = R"rhn(
export c u64 test_wide_and_bits(const u8[] src, u8[] dst, u64 x, u32 y)
requires src.len >= 32
requires dst.len >= 32
{
    const u32 w32 = load_le32(src, 0);
    const u64 w64 = load_le64(src, 8);
    store_le32(dst, 0, bswap32(w32));
    store_le64(dst, 8, bswap64(w64));
    const u32 mm = simd_mismatch_u8x16(src, 0, dst, 0);
    const u32 c1 = ctz64(x) + clz64(x);
    const u32 c2 = ctz32(y) + clz32(y);
    const u32 rev = bitreverse32(y);
    return u64(mm) + u64(c1) + u64(c2) + u64(rev & 255);
}
)rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics)) << semantics.diagnostics.front().message;
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(semantics.proof_complete);

		// 1. Verify unoptimized IR shapes + native CPU resolution.
		LLVMCodegenOptions opts = UnoptimizedOptions();
		opts.cpu                = "native";
		LLVMCodegenResult generated =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, opts);
		ASSERT_FALSE(HasErrors(generated.diagnostics)) << generated.diagnostics.front().detail;
		EXPECT_NE(generated.llvm_ir.find("load i32, ptr"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("load i64, ptr"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("align 1"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("<16 x i8>"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.cttz.i16"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.cttz.i64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.ctlz.i32"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.bswap.i64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.bitreverse.i32"), std::string::npos);

		// 2. Verify optimized native codegen + AArch64 NEON cross-target codegen!
		LLVMCodegenOptions opt_native;
		opt_native.optimize = true;
		opt_native.cpu      = "native";
		LLVMCodegenResult native_res =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, opt_native);
		ASSERT_FALSE(HasErrors(native_res.diagnostics)) << native_res.diagnostics.front().detail;

		LLVMCodegenOptions arm64;
		arm64.optimize      = true;
		arm64.target_triple = "aarch64-unknown-linux-gnu";
		LLVMCodegenResult arm64_res =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, arm64);
		ASSERT_FALSE(HasErrors(arm64_res.diagnostics)) << arm64_res.diagnostics.front().detail;
	}

	TEST(RheniumLLVMCodeGenerator, EvaluatesAndPrunesCompileTimeCfgFlags)
	{
		const std::string source = R"rhn(
const bool kFast = cfg("fast_mode");
const u32 kLimit = kFast ? 4 : 128;

u32 slow_helper(u32 x) requires x <= 1000 ensures result <= 1100 { return x + 100; }
u32 fast_helper(u32 x) requires x <= 1000 ensures result <= 1007 { return x + 7; }

export c u32 select_mode(u32 x)
requires x <= 1000
{
    if (kFast) {
        return fast_helper(x) + kLimit;
    } else {
        return slow_helper(x) + kLimit;
    }
}
)rhn";
		ParseResult parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		// Default: fast_mode == false -> only slow_helper emitted, zero dead-branch error!
		{
			CheckOptions  chk;
			SemanticModel sem = TypeChecker().Check(*parsed.module, {}, chk);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenResult gen =
				LLVMCodeGenerator().Generate(*parsed.module, sem, UnoptimizedOptions());
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("call i32 @slow_helper"), std::string::npos);
			EXPECT_EQ(gen.llvm_ir.find("call i32 @fast_helper"), std::string::npos);
		}

		// Enabled: --cfg fast_mode=true -> only fast_helper emitted!
		{
			CheckOptions chk;
			chk.cfg_flags["fast_mode"] = true;
			SemanticModel sem = TypeChecker().Check(*parsed.module, {}, chk);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenResult gen =
				LLVMCodeGenerator().Generate(*parsed.module, sem, UnoptimizedOptions());
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("call i32 @fast_helper"), std::string::npos);
			EXPECT_EQ(gen.llvm_ir.find("call i32 @slow_helper"), std::string::npos);
		}
	}

	TEST(RheniumLLVMCodeGenerator, AuditRemediationDwarfCycleUnionAlignmentAndConstStructAliasCopy)
	{
		// 1. Recursive pointer struct under `-g` DWARF does not stack-overflow.
		{
			const std::string src = R"rhn(
struct Node {
    u64 value;
    Node* next;
}
u64 read_node(Node n) { return n.value; }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.debug_info         = true;
			LLVMCodegenResult gen   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("DICompositeType"), std::string::npos);
		}

		// 2. Stack `alloca` for union containing `float128` receives explicit `align 16`.
		{
			const std::string src = R"rhn(
union BigVal {
    u8 small;
    float128 quad;
}
u8 use_big() {
    BigVal v = .small(7);
    match v {
        .small(x) => { return x; }
        .quad(_) => { return 0; }
    }
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenResult gen =
				LLVMCodeGenerator().Generate(*parsed.module, sem, UnoptimizedOptions());
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("align 16"), std::string::npos) << gen.llvm_ir;
		}

		// 3. Large `const` struct passed from a slice element alongside a mutable slice
		//    takes a defensive stack copy so mutating the slice cannot corrupt the by-value param.
		{
			const std::string src = R"rhn(
struct Big {
    u64[8] data;
}
u64 mutate_and_read(const Big b, Big[] arr)
requires arr.len >= 1
{
    arr[0].data[0] = 999;
    return b.data[0];
}
u64 caller(Big[] arr)
requires arr.len >= 1
{
    arr[0].data[0] = 42;
    return mutate_and_read(arr[0], arr);
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenResult gen =
				LLVMCodeGenerator().Generate(*parsed.module, sem, UnoptimizedOptions());
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("const.struct.arg"), std::string::npos) << gen.llvm_ir;
		}
	}

	TEST(RheniumLLVMCodeGenerator, EmitsPass9SimdTargetFeaturesCpuDispatchDualArchAndConstantTimeSelect)
	{
		const std::string src = R"rhn(
target_feature("pclmul") u64x2 x86_clmul(u64x2 a, u64x2 b) {
    return clmul_u64x2(a, b, 0x00);
}
target_feature("pmull") u64x2 arm_clmul(u64x2 a, u64x2 b) {
    return clmul_u64x2(a, b, 0x00);
}
pub target_feature("avx2") u64 avx2_sad(const u8[] data)
requires data.len >= 32
{
    return vsad(vload_bytes(u8x32, data, 0), u8x32(0));
}
export c u64 dispatch_clmul(u64 a, u64 b) {
    const u64x2 va = u64x2{ a, 0 };
    const u64x2 vb = u64x2{ b, 0 };
    if (cpu_has("pclmul")) {
        const u64x2 r = x86_clmul(va, vb);
        return r[0] ^ r[1];
    }
    if (cpu_has("pmull")) {
        const u64x2 r = arm_clmul(va, vb);
        return r[0] ^ r[1];
    }
    u64 hi = 0;
    return clmul_u64(a, b, hi) ^ hi;
}
export c u64 ct_pick(secret u64 a, secret u64 b, secret u64 x, secret u64 y) {
    return declassify(ct_select(a == b, x, y));
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		// 1. x86-64 `--mcpu=generic` + `-g`: emits PCLMULQDQ, AVX2 psad.bw, cpuid+xgetbv helper,
		//    noinline + target-features, vector DWARF debug info, and inline-asm barrier on secret ct_select.
		{
			LLVMCodegenOptions opts;
			opts.target_triple = "x86_64-unknown-linux-gnu";
			opts.cpu           = "generic";
			opts.optimize      = true;
			opts.debug_info    = true;
			LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("llvm.x86.pclmulqdq"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("llvm.x86.avx2.psad.bw"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("__rhenium_cpu_features"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("\"target-features\"=\"+pclmul\""), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("noinline"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("asm sideeffect"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("DIFlagVector"), std::string::npos);
		}

		// 2. AArch64 cross-compile: emits NEON pmull64, getauxval(16), and target-features=+aes,+neon.
		{
			LLVMCodegenOptions opts;
			opts.target_triple = "aarch64-unknown-linux-gnu";
			opts.cpu           = "generic";
			opts.optimize      = true;
			LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("llvm.aarch64.neon.pmull64"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("@getauxval"), std::string::npos);
			EXPECT_NE(gen.llvm_ir.find("+aes"), std::string::npos);
		}

		// 3. Darwin arm64 cross-compile: avoids Linux-only getauxval(16).
		{
			LLVMCodegenOptions opts;
			opts.target_triple = "arm64-apple-darwin";
			opts.cpu           = "generic";
			opts.optimize      = true;
			LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_EQ(gen.llvm_ir.find("@getauxval"), std::string::npos);
		}
	}

	TEST(RheniumLLVMCodeGenerator, Pass10SeparatesAArch64AesFromPmullAndUsesPointerAbiForTargetFeatureVectors)
	{
		// H02: AArch64 `target_feature("aes")` MUST NOT emit `pmull64`; only `target_feature("pmull")` does.
		{
			const std::string src = R"rhn(
target_feature("aes") u64 aes_only_clmul(u64 a, u64 b) {
    u64 hi = 0;
    return clmul_u64(a, b, hi);
}
export c u64 route(u64 a, u64 b) {
    if (cpu_has("aes")) { return aes_only_clmul(a, b); }
    return 0;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenOptions opts;
			opts.target_triple = "aarch64-unknown-linux-gnu";
			opts.cpu           = "generic";
			opts.optimize      = true;
			LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_EQ(gen.llvm_ir.find("llvm.aarch64.neon.pmull64"), std::string::npos)
				<< gen.llvm_ir;
		}

		// C03: Internal `target_feature("avx2")` taking and returning `u32x8` passes via `ptr` / `sret`.
		{
			const std::string src = R"rhn(
target_feature("avx2") u32x8 add_one(u32x8 x) {
    wrapping { return x + u32x8(1); }
}
export c u32 route(u32 n) {
    if (cpu_has("avx2")) {
        const u32x8 r = add_one(u32x8(n));
        return r[7];
    }
    return n;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.cpu                = "generic";
			LLVMCodegenResult gen   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
			EXPECT_NE(gen.llvm_ir.find("define internal void @add_one(ptr"), std::string::npos)
				<< gen.llvm_ir;
		}
	}

	TEST(RheniumLLVMCodeGenerator, Pass12AArch64NarrowIntegerAbiAndCodegenHardening)
	{
		// A15: Exported and imported narrow signed/unsigned scalars carry `signext`/`zeroext`
		// ABI attributes on AArch64 (and x86_64) matching Clang's AAPCS64 calling convention.
		const std::string src = R"rhn(
extern unsafe i8 ext_neg(i8 x);
export c i8 widen_signed(i8 x) { return x; }
export c u8 widen_unsigned(u8 x) { return x; }
export c i16 call_ext(i8 x) {
    i16 r = 0;
    unsafe { r = i16(ext_neg(x)); }
    return r;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		// A15: On AArch64 Linux (AAPCS64), Clang does NOT attach `signext`/`zeroext` to narrow
		// integer args/returns (so callees widen explicitly with `sxtb`/`uxtb`); on x86_64 SysV
		// (and Apple ARM64), `signext`/`zeroext` IS emitted.
		LLVMCodegenOptions arm64;
		arm64.target_triple = "aarch64-unknown-linux-gnu";
		arm64.optimize      = true;
		LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, arm64);
		ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;
		EXPECT_EQ(gen.llvm_ir.find("signext"), std::string::npos) << gen.llvm_ir;
		EXPECT_EQ(gen.llvm_ir.find("zeroext"), std::string::npos) << gen.llvm_ir;
		EXPECT_NE(gen.llvm_ir.find("declare i8 @ext_neg(i8)"), std::string::npos) << gen.llvm_ir;

		LLVMCodegenOptions x64;
		x64.target_triple = "x86_64-unknown-linux-gnu";
		x64.optimize      = true;
		LLVMCodegenResult gen_x64 = LLVMCodeGenerator().Generate(*parsed.module, sem, x64);
		ASSERT_FALSE(HasErrors(gen_x64.diagnostics)) << gen_x64.diagnostics.front().detail;
		EXPECT_NE(gen_x64.llvm_ir.find("define signext i8 @widen_signed("), std::string::npos)
			<< gen_x64.llvm_ir;
		EXPECT_NE(gen_x64.llvm_ir.find("define zeroext i8 @widen_unsigned("), std::string::npos)
			<< gen_x64.llvm_ir;
		EXPECT_NE(gen_x64.llvm_ir.find("declare signext i8 @ext_neg(i8 signext)"), std::string::npos)
			<< gen_x64.llvm_ir;
	}

	TEST(RheniumLLVMCodeGenerator, PublicModuleFunctionsEmitRhnMangledSymbolsWithoutBreakingForeignExports)
	{
		const std::string src = R"rhn(
module math.bounds;

pub const u32 k_limit = 100;
pub u32 clamp(u32 x, u32 hi) { return x > hi ? hi : x; }
export c u32 c_clamp(u32 x, u32 hi) { return x > hi ? hi : x; }
export c++ u32 cxx_clamp(u32 x, u32 hi) { return x > hi ? hi : x; }
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		LLVMCodegenOptions opts = UnoptimizedOptions();
		LLVMCodegenResult  gen  = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
		ASSERT_FALSE(HasErrors(gen.diagnostics)) << gen.diagnostics.front().detail;

		EXPECT_NE(gen.llvm_ir.find("@__rhn_4math6bounds__clamp("), std::string::npos)
			<< gen.llvm_ir;
		EXPECT_NE(gen.llvm_ir.find("@__rhn_4math6bounds__k_limit ="), std::string::npos)
			<< gen.llvm_ir;
		EXPECT_NE(gen.llvm_ir.find("@c_clamp("), std::string::npos) << gen.llvm_ir;
		EXPECT_NE(gen.llvm_ir.find("@_ZN4math6bounds9cxx_clampEjj("), std::string::npos)
			<< gen.llvm_ir;
		EXPECT_EQ(gen.llvm_ir.find("__tn_"), std::string::npos) << gen.llvm_ir;
	}

	TEST(RheniumLLVMCodeGenerator, VerificationDrivenAttributesAndCountedLoopUnsinking)
	{
		const std::string src = R"rhn(
extern unsafe void ext_side_effect();

struct ArrBox { u8[1] a; }

ArrBox mutate_limit(out usize n) {
    n = 0;
    ArrBox b;
    return b;
}

bool reset_measure(out u32 x)
ensures x == 5
ensures result
{
    x = 5;
    return true;
}

u32 internal_sum4(noalias const u8[] buf)
requires buf.len >= 4
{
    u32 acc = 0;
    for (usize i = 0; i < 4; i += 1)
    invariant i <= 4
    decreases 4 - i {
        wrapping { acc += u32(buf[i]); }
    }
    return acc;
}

export c u32 exported_sum4(noalias const u8[] buf)
requires buf.len >= 4
{
    return internal_sum4(buf);
}

export c void copy_framed(noalias u8[] src, noalias u8[] dst)
requires src.len == dst.len
reads src
modifies dst
{
    for (usize i = 0; i < src.len; i += 1)
    invariant i <= src.len
    decreases src.len - i {
        dst[i] = src[i];
    }
}

export c u32 mutated_iv_loop(usize n) {
    u32 acc = 0;
    for (usize i = 0; i < n; i += 1) {
        wrapping { acc += 1; }
        if (i + 1 < n) {
            i += 1;
        }
    }
    return acc;
}

// Regression A1: `out` parameter as loop limit may alias slice storage; must NOT rotate/cache.
export c u32 out_param_limit_loop(out u32 n, u32[] xs)
requires xs.len == 1
{
    u32 cnt = 0;
    n = 3;
    for (u32 i = 0; i < n; i++) {
        xs[0] = 0;
        wrapping { cnt++; }
    }
    return cnt;
}

// Regression A2: side-effecting step expression `mutate_limit(n).a.len` must NOT rotate.
export c usize side_effect_step_loop() {
    usize n = 3;
    usize cnt = 0;
    for (usize i = 0; i < n; i += mutate_limit(n).a.len) {
        wrapping { cnt++; }
    }
    return cnt;
}

// Regression B4: u128 shift step (`1u128 << 64`) must NOT rotate or get willreturn.
export c u32 wide_shift_step_loop() {
    u32 cnt = 0;
    const u128 lim = 5;
    for (u128 i = 0; i < lim; i += (1u128 << 64)) {
        wrapping { cnt += 1; }
    }
    return cnt;
}

export c u32 multi_step_scan(noalias const u8[] src) {
    if (src.len > usize.max - 4) {
        return 0;
    }
    usize i = 0;
    while (i < src.len) {
        const u8 b = src[i];
        if (b < 0x80) {
            i += 1;
        } else if (b < 0xe0) {
            if (i + 1 >= src.len) { return 0; }
            i += 2;
        } else if (b < 0xf0) {
            if (i + 2 >= src.len) { return 0; }
            i += 3;
        } else {
            if (i + 3 >= src.len) { return 0; }
            i += 4;
        }
    }
    return 1;
}

export c u8 raw_ptr_load(const u8* p) {
    u8 v = 0;
    unsafe {
        v = p[1];
    }
    return v;
}

// Regression (raw pointer to array): `&((*p)[1])` must NOT emit `getelementptr inbounds`.
export c u8 raw_array_ptr_elem() {
    u8[64] arr;
    u8 v = 0;
    unsafe {
        const u8[64]* p = &arr;
        const u8* q = &((*p)[1]);
        v = *q;
    }
    return v;
}

export c void calls_extern() {
    unsafe {
        ext_side_effect();
    }
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		auto extract_fn = [](const std::string& ir, const std::string& header_prefix) -> std::string
		{
			const std::size_t pos = ir.find(header_prefix);
			if (pos == std::string::npos)
				return {};
			const std::size_t end = ir.find("\n}\n", pos);
			return end == std::string::npos ? ir.substr(pos) : ir.substr(pos, end - pos + 3);
		};
		auto fn_attr_group = [&](const std::string& ir, const std::string& fn_ir) -> std::string
		{
			const std::size_t nl = fn_ir.find('\n');
			const std::string line = nl == std::string::npos ? fn_ir : fn_ir.substr(0, nl);
			const std::size_t hash = line.rfind(" #");
			if (hash == std::string::npos)
				return {};
			const std::size_t end_num = line.find_first_not_of("0123456789", hash + 2);
			const std::string id      = line.substr(hash + 1, end_num - (hash + 1));
			const std::string key     = "attributes " + id + " = {";
			const std::size_t apos    = ir.find(key);
			if (apos == std::string::npos)
				return {};
			const std::size_t aend = ir.find('}', apos);
			return aend == std::string::npos ? ir.substr(apos) : ir.substr(apos, aend - apos + 1);
		};

		// 1. Pre-O2 IR checks: guarded counted loops, soundness regressions, inbounds vs raw ptr,
		//    per-function nounwind/willreturn/mustprogress, tune-cpu=generic.
		LLVMCodegenOptions o0 = UnoptimizedOptions();
		o0.target_triple      = "x86_64-unknown-linux-gnu";
		o0.cpu                = "x86-64";
		LLVMCodegenResult gen0 = LLVMCodeGenerator().Generate(*parsed.module, sem, o0);
		ASSERT_FALSE(HasErrors(gen0.diagnostics)) << gen0.diagnostics.front().detail;

		// No unsound dereferenceable or frame-derived readonly/writeonly on non-const slices.
		EXPECT_EQ(gen0.llvm_ir.find("dereferenceable("), std::string::npos) << gen0.llvm_ir;
		EXPECT_NE(
			gen0.llvm_ir.find("define void @copy_framed(ptr noalias %src, i64 %src.len, ptr noalias %dst"),
			std::string::npos
		) << gen0.llvm_ir;

		// Valid counted loop rotates; mutated-IV, out-param limit, side-effect step, wrapped cast
		// step, and u128 shift step all stay unrotated (`cfor.cond:`).
		const std::string sum4_fn = extract_fn(gen0.llvm_ir, "define internal i32 @internal_sum4(");
		ASSERT_FALSE(sum4_fn.empty());
		EXPECT_NE(sum4_fn.find("cfor.init.lt"), std::string::npos) << sum4_fn;
		EXPECT_NE(sum4_fn.find("cfor.latch.ne"), std::string::npos) << sum4_fn;
		EXPECT_NE(sum4_fn.find("getelementptr inbounds i8, ptr %buf"), std::string::npos);

		for (const char* non_rotated: {
		         "define i32 @mutated_iv_loop(",
		         "define i32 @out_param_limit_loop(",
		         "define i64 @side_effect_step_loop(",
		         "define i32 @wide_shift_step_loop(",
		     })
		{
			const std::string fn_ir = extract_fn(gen0.llvm_ir, non_rotated);
			ASSERT_FALSE(fn_ir.empty()) << non_rotated;
			EXPECT_NE(fn_ir.find("cfor.cond:"), std::string::npos) << non_rotated << "\n" << fn_ir;
			EXPECT_EQ(fn_ir.find("cfor.latch.ne"), std::string::npos)
				<< non_rotated << "\n"
				<< fn_ir;
		}

		// Raw pointer indexing and raw-pointer-to-array indexing must NOT emit `inbounds`.
		for (const char* raw_hdr: {
		         "define zeroext i8 @raw_ptr_load(",
		         "define zeroext i8 @raw_array_ptr_elem(",
		     })
		{
			const std::string raw_fn = extract_fn(gen0.llvm_ir, raw_hdr);
			ASSERT_FALSE(raw_fn.empty()) << raw_hdr;
			EXPECT_EQ(raw_fn.find("getelementptr inbounds"), std::string::npos) << raw_fn;
			EXPECT_NE(raw_fn.find("getelementptr "), std::string::npos) << raw_fn;
		}

		// Abstract `x86-64` tunes for `generic`, not legacy K8/P4 `x86-64`.
		EXPECT_NE(gen0.llvm_ir.find("\"target-cpu\"=\"x86-64\""), std::string::npos);
		EXPECT_NE(gen0.llvm_ir.find("\"tune-cpu\"=\"generic\""), std::string::npos);

		// Strict per-function attribute checks:
		// - exported_sum4: nounwind + willreturn + mustprogress
		// - side_effect_while_cond, wrapped_cast_step_loop, wide_shift_step_loop, multi_step_scan:
		//   nounwind ONLY (no willreturn / mustprogress)
		// - calls_extern: neither nounwind nor willreturn
		{
			const std::string attrs =
				fn_attr_group(gen0.llvm_ir, extract_fn(gen0.llvm_ir, "define i32 @exported_sum4("));
			EXPECT_NE(attrs.find("nounwind"), std::string::npos) << attrs;
			EXPECT_NE(attrs.find("willreturn"), std::string::npos) << attrs;
			EXPECT_NE(attrs.find("mustprogress"), std::string::npos) << attrs;
		}
		for (const char* no_willret_hdr: {
		         "define i32 @wide_shift_step_loop(",
		         "define i32 @multi_step_scan(",
		     })
		{
			const std::string attrs =
				fn_attr_group(gen0.llvm_ir, extract_fn(gen0.llvm_ir, no_willret_hdr));
			EXPECT_NE(attrs.find("nounwind"), std::string::npos) << no_willret_hdr << ": " << attrs;
			EXPECT_EQ(attrs.find("willreturn"), std::string::npos)
				<< no_willret_hdr << ": " << attrs;
			EXPECT_EQ(attrs.find("mustprogress"), std::string::npos)
				<< no_willret_hdr << ": " << attrs;
		}
		{
			const std::string attrs =
				fn_attr_group(gen0.llvm_ir, extract_fn(gen0.llvm_ir, "define void @calls_extern("));
			EXPECT_EQ(attrs.find("nounwind"), std::string::npos) << attrs;
			EXPECT_EQ(attrs.find("willreturn"), std::string::npos) << attrs;
		}

		// 2. Post-O2 IR + translation validation: multi_step_scan has no sunk constant-step phi,
		//    and exported_sum4 calling internal_sum4 passes translation validation cleanly (B5).
		LLVMCodegenOptions o2;
		o2.target_triple      = "x86_64-unknown-linux-gnu";
		o2.cpu                = "x86-64";
		o2.optimize           = true;
		o2.verify_translation = true;
		LLVMCodegenResult gen2 = LLVMCodeGenerator().Generate(*parsed.module, sem, o2);
		ASSERT_FALSE(HasErrors(gen2.diagnostics)) << gen2.diagnostics.front().detail;
		ASSERT_TRUE(gen2.translation_validation.has_value());
		EXPECT_TRUE(gen2.translation_validation->ok);
		{
			const std::string scan_fn = extract_fn(gen2.llvm_ir, "@multi_step_scan(");
			ASSERT_FALSE(scan_fn.empty());
			EXPECT_EQ(scan_fn.find("%.sink = phi"), std::string::npos) << scan_fn;
			EXPECT_NE(scan_fn.find("%iv.next = phi"), std::string::npos) << scan_fn;
		}

		// 3. Regressions A3 & B1/A7: genuine infinite loops with wrapped truncated step (or
		//    unbounded `while`) must NOT get willreturn/mustprogress or fold away at -O2.
		const std::string inf_src = R"rhn(
export c u32 wrapped_cast_step_loop() {
    wrapping {
        for (u32 i = 0; i < 3; i += (u32(u8(u32(256))) >> 8)) {}
    }
    return 7;
}

export c u32 unbounded_while_loop(u32 n) {
    u32 x = n;
    while (x > 0) {
        if (x == 1) {
            x = 2;
        }
    }
    return 55;
}
)rhn";
		ParseResult inf_parsed = Parser(inf_src).ParseModule();
		ASSERT_FALSE(HasErrors(inf_parsed.diagnostics));
		SemanticModel inf_sem = TypeChecker().Check(*inf_parsed.module);
		ASSERT_FALSE(HasErrors(inf_sem.diagnostics)) << inf_sem.diagnostics.front().message;
		Prover().Prove(*inf_parsed.module, inf_sem);
		ASSERT_TRUE(inf_sem.proof_complete);

		LLVMCodegenResult inf0 = LLVMCodeGenerator().Generate(*inf_parsed.module, inf_sem, o0);
		ASSERT_FALSE(HasErrors(inf0.diagnostics)) << inf0.diagnostics.front().detail;
		{
			const std::string fn_ir = extract_fn(inf0.llvm_ir, "define i32 @wrapped_cast_step_loop(");
			EXPECT_NE(fn_ir.find("cfor.cond:"), std::string::npos) << fn_ir;
			EXPECT_EQ(fn_ir.find("cfor.latch.ne"), std::string::npos) << fn_ir;
			const std::string attrs = fn_attr_group(inf0.llvm_ir, fn_ir);
			EXPECT_EQ(attrs.find("willreturn"), std::string::npos) << attrs;
			EXPECT_EQ(attrs.find("mustprogress"), std::string::npos) << attrs;
		}
		{
			const std::string fn_ir = extract_fn(inf0.llvm_ir, "define i32 @unbounded_while_loop(");
			const std::string attrs = fn_attr_group(inf0.llvm_ir, fn_ir);
			EXPECT_EQ(attrs.find("willreturn"), std::string::npos) << attrs;
			EXPECT_EQ(attrs.find("mustprogress"), std::string::npos) << attrs;
		}
		LLVMCodegenOptions inf_o2;
		inf_o2.target_triple = "x86_64-unknown-linux-gnu";
		inf_o2.cpu           = "x86-64";
		inf_o2.optimize      = true;
		LLVMCodegenResult inf2 = LLVMCodeGenerator().Generate(*inf_parsed.module, inf_sem, inf_o2);
		ASSERT_FALSE(HasErrors(inf2.diagnostics)) << inf2.diagnostics.front().detail;
		{
			const std::string fn_ir = extract_fn(inf2.llvm_ir, "@wrapped_cast_step_loop(");
			EXPECT_EQ(fn_ir.find("unreachable"), std::string::npos) << fn_ir;
			EXPECT_EQ(fn_ir.find("ret i32 7"), std::string::npos) << fn_ir;
		}
		{
			const std::string fn_ir = extract_fn(inf2.llvm_ir, "@unbounded_while_loop(");
			EXPECT_EQ(fn_ir.find("unreachable"), std::string::npos) << fn_ir;
		}

		// Former frontend soundness holes (side-effecting while-decreases condition and n13/n14
		// aliased slice-table frame bypass) are now rejected directly before codegen.
		{
			const std::string side_eff_src = R"rhn(
bool reset_measure(out u32 x)
ensures x == 5
ensures result
{
    x = 5;
    return true;
}

export c u32 side_effect_while_cond() {
    u32 x = 0;
    while (reset_measure(x))
    decreases x {
        x = 0;
    }
    return 55;
}
)rhn";
			ParseResult sp = Parser(side_eff_src).ParseModule();
			ASSERT_FALSE(HasErrors(sp.diagnostics));
			SemanticModel ss = TypeChecker().Check(*sp.module);
			ASSERT_FALSE(HasErrors(ss.diagnostics));
			Prover().Prove(*sp.module, ss);
			EXPECT_FALSE(ss.proof_complete);
		}
		{
			const std::string alias_src = R"rhn(
void alias_write(u8[] p, u8[] q)
requires p.len >= 1
requires q.len >= 1
modifies q
{
    u8[][2] arr = {q, q};
    u8[][] x = arr;
    u8[][] y = arr;
    x[0] = p;
    const usize k = 0;
    u8[] z = y[k];
    if (z.len >= 1) {
        z[0] = 1;
    }
}
)rhn";
			ParseResult ap = Parser(alias_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			EXPECT_TRUE(HasErrors(as.diagnostics));
		}
	}

	TEST(RheniumLLVMCodeGenerator, OptLevelsO1O2O3OsOzPipelineAttributesAndUnsinkingPolicy)
	{
		const std::string src = R"rhn(
export c u32 multi_step_scan(noalias const u8[] src) {
    if (src.len > usize.max - 4) {
        return 0;
    }
    usize i = 0;
    while (i < src.len) {
        const u8 b = src[i];
        if (b < 0x80) {
            i += 1;
        } else if (b < 0xe0) {
            if (i + 1 >= src.len) { return 0; }
            i += 2;
        } else if (b < 0xf0) {
            if (i + 2 >= src.len) { return 0; }
            i += 3;
        } else {
            if (i + 3 >= src.len) { return 0; }
            i += 4;
        }
    }
    return 1;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		auto extract_fn = [](const std::string& ir, const std::string& header_prefix) -> std::string
		{
			const std::size_t pos = ir.find(header_prefix);
			if (pos == std::string::npos)
				return {};
			const std::size_t end = ir.find("\n}\n", pos);
			return end == std::string::npos ? ir.substr(pos) : ir.substr(pos, end - pos + 3);
		};
		auto fn_attr_group = [&](const std::string& ir, const std::string& fn_ir) -> std::string
		{
			const std::size_t nl   = fn_ir.find('\n');
			const std::string line = nl == std::string::npos ? fn_ir : fn_ir.substr(0, nl);
			const std::size_t hash = line.rfind(" #");
			if (hash == std::string::npos)
				return {};
			const std::size_t end_num = line.find_first_not_of("0123456789", hash + 2);
			const std::string id      = line.substr(hash + 1, end_num - (hash + 1));
			const std::string key     = "attributes " + id + " = {";
			const std::size_t apos    = ir.find(key);
			if (apos == std::string::npos)
				return {};
			const std::size_t aend = ir.find('}', apos);
			return aend == std::string::npos ? ir.substr(apos) : ir.substr(apos, aend - apos + 1);
		};

		for (OptLevel level: {OptLevel::O1, OptLevel::O2, OptLevel::O3, OptLevel::Os, OptLevel::Oz})
		{
			LLVMCodegenOptions opts;
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "x86-64";
			opts.opt_level          = level;
			opts.verify_translation = true;

			LLVMCodegenResult gen = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(gen.diagnostics))
				<< "opt_level=" << static_cast<int>(level) << ": "
				<< gen.diagnostics.front().detail;
			ASSERT_TRUE(gen.translation_validation.has_value());
			EXPECT_TRUE(gen.translation_validation->ok);

			const std::string scan_fn = extract_fn(gen.llvm_ir, "@multi_step_scan(");
			ASSERT_FALSE(scan_fn.empty());
			const std::string attrs = fn_attr_group(gen.llvm_ir, scan_fn);

			if (level == OptLevel::O2 || level == OptLevel::O3)
			{
				EXPECT_NE(scan_fn.find("%iv.next = phi"), std::string::npos) << scan_fn;
				EXPECT_EQ(attrs.find("optsize"), std::string::npos) << attrs;
				EXPECT_EQ(attrs.find("minsize"), std::string::npos) << attrs;
			}
			else if (level == OptLevel::Os)
			{
				EXPECT_EQ(scan_fn.find("%iv.next = phi"), std::string::npos) << scan_fn;
				EXPECT_NE(attrs.find("optsize"), std::string::npos) << attrs;
				EXPECT_EQ(attrs.find("minsize"), std::string::npos) << attrs;
			}
			else if (level == OptLevel::Oz)
			{
				EXPECT_EQ(scan_fn.find("%iv.next = phi"), std::string::npos) << scan_fn;
				EXPECT_NE(attrs.find("optsize"), std::string::npos) << attrs;
				EXPECT_NE(attrs.find("minsize"), std::string::npos) << attrs;
			}
			else if (level == OptLevel::O1)
			{
				EXPECT_EQ(scan_fn.find("%iv.next = phi"), std::string::npos) << scan_fn;
				EXPECT_EQ(attrs.find("optsize"), std::string::npos) << attrs;
				EXPECT_EQ(attrs.find("minsize"), std::string::npos) << attrs;
			}
		}
	}

	TEST(LLVMCodeGeneratorTest, EmitsVerifiedRangeMetadataAndExactUDivSoundly)
	{
		const std::string src = R"rhn(
module range_exact_test;

pub type ByteOffset = u32 where self % 12 == 0;
pub type Age = u16 where 0..=4095;
pub type SignedSmall = i8 where -40..=125;
pub type HighEdge = i64 where 0..=9223372036854775807;

const u16[4] kLut = { 12, 24, 36, 48 };

export c u32 div_exact_ref(noalias const ByteOffset[] offsets, usize i)
requires i < offsets.len
{
    return offsets[i] / 12;
}

export c u16 div_exact_lut(usize i)
requires i < 4
{
    return kLut[i] / 12;
}

export c u32 no_exact_on_ternary(bool c, noalias const ByteOffset[] a, noalias const u32[] b)
requires a.len > 0
requires b.len > 0
{
    return (c ? a[0] : b[0]) / 12;
}

export c u32 no_exact_in_wrapping(noalias const ByteOffset[] a)
requires a.len > 0
{
    wrapping {
        return a[0] / 12;
    }
}

export c u16 read_age(noalias const Age[] ages, usize i)
requires i < ages.len
{
    return ages[i];
}

export c i8 read_signed(noalias const SignedSmall[] xs, usize i)
requires i < xs.len
{
    return xs[i];
}

export c i64 read_high_edge(noalias const HighEdge[] xs, usize i)
requires i < xs.len
{
    return xs[i];
}

export c u16 read_secret_age(noalias const secret Age[] ages, usize i)
requires i < ages.len
{
    return declassify(ages[i]);
}

export c u16 read_unsafe_age(noalias const Age[] ages, usize i)
requires i < ages.len
{
    u16 val = 0;
    unsafe {
        const u16* p = raw_ptr(ages);
        val = p[i];
    }
    return val;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		LLVMCodegenOptions opts;
		opts.target_triple = "x86_64-unknown-linux-gnu";
		opts.cpu           = "x86-64";
		opts.optimize      = false;
		LLVMCodegenResult res0 = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
		ASSERT_FALSE(HasErrors(res0.diagnostics)) << res0.diagnostics.front().detail;

		auto extract_fn = [](const std::string& ir, const std::string& needle) -> std::string
		{
			const std::size_t pos = ir.find(needle);
			if (pos == std::string::npos)
				return {};
			const std::size_t end = ir.find("\n}\n", pos);
			return end == std::string::npos ? ir.substr(pos) : ir.substr(pos, end - pos + 3);
		};

		// Exact udiv emitted for refined slice element & const LUT array, suppressed on ternary/wrapping.
		EXPECT_NE(extract_fn(res0.llvm_ir, "@div_exact_ref(").find("udiv exact i32"), std::string::npos);
		EXPECT_NE(extract_fn(res0.llvm_ir, "@div_exact_lut(").find("udiv exact i16"), std::string::npos);
		EXPECT_EQ(extract_fn(res0.llvm_ir, "@no_exact_on_ternary(").find("udiv exact"), std::string::npos);
		EXPECT_EQ(extract_fn(res0.llvm_ir, "@no_exact_in_wrapping(").find("udiv exact"), std::string::npos);

		// !range emitted for safe refined & const LUT loads, suppressed for secret and unsafe loads.
		EXPECT_NE(extract_fn(res0.llvm_ir, "@read_age(").find("!range !"), std::string::npos);
		EXPECT_NE(extract_fn(res0.llvm_ir, "@read_signed(").find("!range !"), std::string::npos);
		EXPECT_NE(extract_fn(res0.llvm_ir, "@read_high_edge(").find("!range !"), std::string::npos);
		EXPECT_NE(extract_fn(res0.llvm_ir, "@div_exact_lut(").find("!range !"), std::string::npos);
		EXPECT_EQ(extract_fn(res0.llvm_ir, "@read_secret_age(").find("!range !"), std::string::npos);
		EXPECT_EQ(extract_fn(res0.llvm_ir, "@read_unsafe_age(").find("!range !"), std::string::npos);

		// Scalar x86-64 functions emit Clang-matching `"min-legal-vector-width"="0"`.
		EXPECT_NE(res0.llvm_ir.find("\"min-legal-vector-width\"=\"0\""), std::string::npos);

		// Full -O2 + --verify-translation passes cleanly.
		LLVMCodegenOptions opts2 = opts;
		opts2.optimize           = true;
		opts2.verify_translation = true;
		LLVMCodegenResult res2   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts2);
		ASSERT_FALSE(HasErrors(res2.diagnostics)) << res2.diagnostics.front().detail;
		ASSERT_TRUE(res2.translation_validation.has_value());
		EXPECT_TRUE(res2.translation_validation->ok);
	}

	TEST(RheniumCodegen, SoundnessGatesBitsTernaryLutAndMask64VectorWidth)
	{
		// 1. `(c ? x : 5).bits / 12` must NOT emit `udiv exact` (literal 5 is not proved % 12 == 0).
		{
			const std::string_view src = R"rhn(
module bits_ternary_test;
pub type ByteOffset = u32 where self % 12 == 0;
export c u32 no_exact_on_bits_ternary(bool c, ByteOffset x) {
    return (c ? x : 5).bits / 12;
}
export c u32 valid_ternary_into_refined(bool c, ByteOffset x) {
    ByteOffset y = c ? x : 12;
    return y / 12;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenOptions opts;
			opts.target_triple = "x86_64-unknown-linux-gnu";
			opts.cpu           = "x86-64";
			opts.optimize      = false;
			LLVMCodegenResult res = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			const std::size_t p1 = res.llvm_ir.find("@no_exact_on_bits_ternary(");
			const std::size_t e1 = res.llvm_ir.find("\n}\n", p1);
			ASSERT_NE(p1, std::string::npos);
			EXPECT_EQ(res.llvm_ir.substr(p1, e1 - p1).find("udiv exact"), std::string::npos);
			const std::size_t p2 = res.llvm_ir.find("@valid_ternary_into_refined(");
			const std::size_t e2 = res.llvm_ir.find("\n}\n", p2);
			ASSERT_NE(p2, std::string::npos);
			EXPECT_NE(res.llvm_ir.substr(p2, e2 - p2).find("udiv exact"), std::string::npos);
		}

		// 2. `lut(...)` into a refined element array must prove default & every entry/range.
		{
			const std::string_view bad_lut_default = R"rhn(
module lut_bad_default;
type A = u32 where self % 12 == 0 && self <= 48;
const A[2] xs = lut(default = 50) { 0 => 12; };
export c u32 f(usize i) requires i < 2 { return xs[i] / 12; }
)rhn";
			ParseResult p1 = Parser(bad_lut_default).ParseModule();
			ASSERT_FALSE(HasErrors(p1.diagnostics));
			SemanticModel s1 = TypeChecker().Check(*p1.module);
			ASSERT_FALSE(HasErrors(s1.diagnostics));
			Prover().Prove(*p1.module, s1);
			EXPECT_FALSE(s1.proof_complete);

			const std::string_view bad_lut_range = R"rhn(
module lut_bad_range;
type A = u32 where self % 12 == 0 && self <= 48;
const A[4] xs = lut(default = 12) { 0..=2 => 12..=14; };
export c u32 f(usize i) requires i < 4 { return xs[i] / 12; }
)rhn";
			ParseResult p2 = Parser(bad_lut_range).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			SemanticModel s2 = TypeChecker().Check(*p2.module);
			ASSERT_FALSE(HasErrors(s2.diagnostics));
			Prover().Prove(*p2.module, s2);
			EXPECT_FALSE(s2.proof_complete);

			const std::string_view good_lut = R"rhn(
module lut_good;
type A = u32 where self <= 48;
const A[4] xs = lut(default = 12) { 0..=2 => 10..=12; };
export c u32 f(usize i) requires i < 4 { return xs[i]; }
)rhn";
			ParseResult p3 = Parser(good_lut).ParseModule();
			ASSERT_FALSE(HasErrors(p3.diagnostics));
			SemanticModel s3 = TypeChecker().Check(*p3.module);
			ASSERT_FALSE(HasErrors(s3.diagnostics));
			Prover().Prove(*p3.module, s3);
			EXPECT_TRUE(s3.proof_complete);

			// Nested aggregate LUT defaults (struct with refined field, nested refined array,
			// and struct invariant) must all be proved; valid struct default must pass.
			const std::string_view bad_lut_struct = R"rhn(
module lut_bad_struct;
pub type ByteOffset = u32 where self % 12 == 0;
pub struct R { ByteOffset a; }
const R[4] T = lut(default = R{ .a = 5 }) { };
export c u32 f(usize i) requires i < 4 { return T[i].a / 12; }
)rhn";
			ParseResult p4 = Parser(bad_lut_struct).ParseModule();
			ASSERT_FALSE(HasErrors(p4.diagnostics));
			SemanticModel s4 = TypeChecker().Check(*p4.module);
			ASSERT_FALSE(HasErrors(s4.diagnostics));
			Prover().Prove(*p4.module, s4);
			EXPECT_FALSE(s4.proof_complete);

			const std::string_view bad_lut_nested_arr = R"rhn(
module lut_bad_nested_arr;
type A = u32 where self % 12 == 0 && self <= 48;
const A[2][1] t = lut(default = {50, 12}) { };
export c bool f(usize i) requires i < 2 { return t[0][i] <= 48; }
)rhn";
			ParseResult p5 = Parser(bad_lut_nested_arr).ParseModule();
			ASSERT_FALSE(HasErrors(p5.diagnostics));
			SemanticModel s5 = TypeChecker().Check(*p5.module);
			ASSERT_FALSE(HasErrors(s5.diagnostics));
			Prover().Prove(*p5.module, s5);
			EXPECT_FALSE(s5.proof_complete);

			const std::string_view bad_lut_struct_inv = R"rhn(
module lut_bad_struct_inv;
pub struct Pair {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
}
const Pair[2] T = lut(default = Pair{ .lo = 10, .hi = 5 }) { };
export c u32 f(usize i) requires i < 2 { return T[i].lo; }
)rhn";
			ParseResult p6 = Parser(bad_lut_struct_inv).ParseModule();
			ASSERT_FALSE(HasErrors(p6.diagnostics));
			SemanticModel s6 = TypeChecker().Check(*p6.module);
			ASSERT_FALSE(HasErrors(s6.diagnostics));
			Prover().Prove(*p6.module, s6);
			EXPECT_FALSE(s6.proof_complete);

			const std::string_view good_lut_struct = R"rhn(
module lut_good_struct;
pub type ByteOffset = u32 where self % 12 == 0;
pub struct R { ByteOffset a; }
const R[4] T = lut(default = R{ .a = 12 }) { };
export c u32 f(usize i) requires i < 4 { return T[i].a / 12; }
)rhn";
			ParseResult p7 = Parser(good_lut_struct).ParseModule();
			ASSERT_FALSE(HasErrors(p7.diagnostics));
			SemanticModel s7 = TypeChecker().Check(*p7.module);
			ASSERT_FALSE(HasErrors(s7.diagnostics));
			Prover().Prove(*p7.module, s7);
			EXPECT_TRUE(s7.proof_complete);
		}

		// 3. `mask64` (direct param or inside struct) must emit `"min-legal-vector-width"="512"`
		// so AVX-512 ABI matches zmm0 calling convention across TUs.
		{
			const std::string_view mask_src = R"rhn(
module mask64_abi_test;
pub struct MaskWrap {
    mask64 m;
}
pub u64 bits64_direct(mask64 m) {
    return vmovemask(m);
}
pub u64 bits64_struct(MaskWrap w) {
    return vmovemask(w.m);
}
)rhn";
			ParseResult parsed = Parser(mask_src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);
			LLVMCodegenOptions opts;
			opts.target_triple = "x86_64-unknown-linux-gnu";
			opts.cpu           = "skylake-avx512";
			opts.optimize      = false;
			LLVMCodegenResult res = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_NE(res.llvm_ir.find("\"min-legal-vector-width\"=\"512\""), std::string::npos);
			EXPECT_EQ(res.llvm_ir.find("\"min-legal-vector-width\"=\"64\""), std::string::npos);
		}
	}

	TEST(RheniumLLVMCodeGenerator, TargetFeatureNoinlineOnlyWhenFeatureExceedsBaselineTarget)
	{
		const std::string src = R"rhn(
module tf_inline_test;

target_feature("avx2") u32 avx2_leaf(u32 x) {
    wrapping { return (x * 3) + 1; }
}

target_feature("ssse3") u32 ssse3_leaf(u32 x) {
    wrapping { return x ^ 7; }
}

target_feature("avx512f") u32 avx512_leaf(u32 x) {
    wrapping { return x + 9; }
}

export c u32 entry(u32 x) {
    u32 r = 0;
    if (cpu_has("avx2")) {
        r = avx2_leaf(x);
    }
    if (cpu_has("ssse3")) {
        const u32 t = ssse3_leaf(x);
        wrapping { r = r + t; }
    }
    if (cpu_has("avx512f")) {
        const u32 t = avx512_leaf(x);
        wrapping { r = r + t; }
    }
    return r;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));
		Prover().Prove(*parsed.module, sem);
		ASSERT_TRUE(sem.proof_complete);

		auto fn_has_noinline = [](const std::string& ir, const std::string& fn_name) -> bool
		{
			const std::string needle = "@" + fn_name + "(";
			const std::size_t pos    = ir.find(needle);
			if (pos == std::string::npos)
				return false;
			const std::size_t eol = ir.find('\n', pos);
			const std::string line = ir.substr(pos, eol == std::string::npos ? std::string::npos : eol - pos);
			const std::size_t hash = line.find('#');
			if (hash == std::string::npos)
				return false;
			std::size_t end = hash + 1;
			while (end < line.size() && line[end] >= '0' && line[end] <= '9')
				++end;
			const std::string attr_group = "attributes " + line.substr(hash, end - hash) + " = {";
			const std::size_t apos       = ir.find(attr_group);
			if (apos == std::string::npos)
				return false;
			const std::size_t aeol = ir.find('\n', apos);
			const std::string aline = ir.substr(apos, aeol == std::string::npos ? std::string::npos : aeol - apos);
			return aline.find("noinline") != std::string::npos;
		};

		// 1. Baseline x86-64 `--mcpu=generic`: ALL three require features beyond baseline -> MUST keep `noinline`.
		{
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "generic";
			LLVMCodegenResult res   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx2_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "ssse3_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx512_leaf")) << res.llvm_ir;
		}

		// 2. `--mcpu=x86-64-v3`: enables AVX2 + SSSE3 (closure), NOT AVX-512F.
		//    `avx2_leaf` and `ssse3_leaf` MUST NOT emit `noinline`; `avx512_leaf` MUST keep `noinline`.
		{
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "x86-64-v3";
			LLVMCodegenResult res   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_FALSE(fn_has_noinline(res.llvm_ir, "avx2_leaf")) << res.llvm_ir;
			EXPECT_FALSE(fn_has_noinline(res.llvm_ir, "ssse3_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx512_leaf")) << res.llvm_ir;
		}

		// 3. `--mcpu=x86-64-v3` with `-O2`: LLVM actually inlines `avx2_leaf` & `ssse3_leaf` while
		//    preserving the `noinline` call to `avx512_leaf`.
		{
			LLVMCodegenOptions opts;
			opts.target_triple = "x86_64-unknown-linux-gnu";
			opts.cpu           = "x86-64-v3";
			opts.optimize      = true;
			LLVMCodegenResult res = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_EQ(res.llvm_ir.find("@avx2_leaf("), std::string::npos) << res.llvm_ir;
			EXPECT_EQ(res.llvm_ir.find("@ssse3_leaf("), std::string::npos) << res.llvm_ir;
			EXPECT_NE(res.llvm_ir.find("@avx512_leaf("), std::string::npos) << res.llvm_ir;
		}

		// 4. Explicit `--mattr=-avx2` on `--mcpu=x86-64-v3` MUST re-enable `noinline` on `avx2_leaf`
		//    (fail-closed), while `ssse3_leaf` remains baseline-enabled.
		{
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "x86-64-v3";
			opts.features           = "-avx2";
			LLVMCodegenResult res   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx2_leaf")) << res.llvm_ir;
			EXPECT_FALSE(fn_has_noinline(res.llvm_ir, "ssse3_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx512_leaf")) << res.llvm_ir;
		}

		// 5. Explicit `--mattr=+avx2` on `--mcpu=generic` enables both `avx2_leaf` and implied `ssse3_leaf`.
		{
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "generic";
			opts.features           = "+avx2";
			LLVMCodegenResult res   = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_FALSE(fn_has_noinline(res.llvm_ir, "avx2_leaf")) << res.llvm_ir;
			EXPECT_FALSE(fn_has_noinline(res.llvm_ir, "ssse3_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx512_leaf")) << res.llvm_ir;
		}

		// 6. AArch64: `neon` is baseline (no `noinline`), `dotprod` requires `--mattr=+dotprod`.
		{
			const std::string arm_src = R"rhn(
module arm_tf_inline_test;
target_feature("neon") u32 neon_leaf(u32 x) { wrapping { return x + 1; } }
target_feature("dotprod") u32 dotprod_leaf(u32 x) { wrapping { return x + 2; } }
export c u32 run(u32 x) {
    u32 r = 0;
    if (cpu_has("neon")) {
        r = neon_leaf(x);
    }
    if (cpu_has("dotprod")) {
        const u32 t = dotprod_leaf(x);
        wrapping { r = r + t; }
    }
    return r;
}
)rhn";
			ParseResult ap = Parser(arm_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			LLVMCodegenOptions generic_arm = UnoptimizedOptions();
			generic_arm.target_triple      = "aarch64-unknown-linux-gnu";
			generic_arm.cpu                = "generic";
			LLVMCodegenResult g_res = LLVMCodeGenerator().Generate(*ap.module, as, generic_arm);
			ASSERT_FALSE(HasErrors(g_res.diagnostics));
			EXPECT_FALSE(fn_has_noinline(g_res.llvm_ir, "neon_leaf")) << g_res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(g_res.llvm_ir, "dotprod_leaf")) << g_res.llvm_ir;

			LLVMCodegenOptions dot_arm = UnoptimizedOptions();
			dot_arm.target_triple      = "aarch64-unknown-linux-gnu";
			dot_arm.cpu                = "generic";
			dot_arm.features           = "+dotprod";
			LLVMCodegenResult d_res = LLVMCodeGenerator().Generate(*ap.module, as, dot_arm);
			ASSERT_FALSE(HasErrors(d_res.diagnostics));
			EXPECT_FALSE(fn_has_noinline(d_res.llvm_ir, "neon_leaf")) << d_res.llvm_ir;
			EXPECT_FALSE(fn_has_noinline(d_res.llvm_ir, "dotprod_leaf")) << d_res.llvm_ir;

			// 6b. AArch64 `-fp-armv8` disables baseline `neon` transitively (`noinline` kept).
			LLVMCodegenOptions no_fp_arm = UnoptimizedOptions();
			no_fp_arm.target_triple      = "aarch64-unknown-linux-gnu";
			no_fp_arm.cpu                = "generic";
			no_fp_arm.features           = "-fp-armv8";
			LLVMCodegenResult nf_res = LLVMCodeGenerator().Generate(*ap.module, as, no_fp_arm);
			ASSERT_FALSE(HasErrors(nf_res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(nf_res.llvm_ir, "neon_leaf")) << nf_res.llvm_ir;
		}

		// 7. Target-feature baseline transitive stripping and CPU implications:
		//    - `--mcpu=haswell --mattr=-sse3` transitively disables `ssse3`..`avx2` (`noinline` kept).
		//    - `--mcpu=broadwell` enables `adx` (no `noinline`), while `--mcpu=haswell` keeps `noinline`.
		//    - AArch64 `--mattr=+aes,-neon` transitively disables `aes` (`noinline` kept).
		{
			LLVMCodegenOptions no_sse3 = UnoptimizedOptions();
			no_sse3.target_triple      = "x86_64-unknown-linux-gnu";
			no_sse3.cpu                = "haswell";
			no_sse3.features           = "-sse3";
			LLVMCodegenResult res      = LLVMCodeGenerator().Generate(*parsed.module, sem, no_sse3);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "avx2_leaf")) << res.llvm_ir;
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "ssse3_leaf")) << res.llvm_ir;
		}
		{
			const std::string adx_src = R"rhn(
module adx_tf_test;
target_feature("adx") u32 adx_leaf(u32 x) { wrapping { return x + 7; } }
export c u32 run(u32 x) {
    if (cpu_has("adx")) { return adx_leaf(x); }
    return x;
}
)rhn";
			ParseResult ap = Parser(adx_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			LLVMCodegenOptions haswell = UnoptimizedOptions();
			haswell.target_triple      = "x86_64-unknown-linux-gnu";
			haswell.cpu                = "haswell";
			LLVMCodegenResult h_res    = LLVMCodeGenerator().Generate(*ap.module, as, haswell);
			ASSERT_FALSE(HasErrors(h_res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(h_res.llvm_ir, "adx_leaf")) << h_res.llvm_ir;

			LLVMCodegenOptions broadwell = UnoptimizedOptions();
			broadwell.target_triple      = "x86_64-unknown-linux-gnu";
			broadwell.cpu                = "broadwell";
			LLVMCodegenResult b_res      = LLVMCodeGenerator().Generate(*ap.module, as, broadwell);
			ASSERT_FALSE(HasErrors(b_res.diagnostics));
			EXPECT_FALSE(fn_has_noinline(b_res.llvm_ir, "adx_leaf")) << b_res.llvm_ir;
		}
		{
			const std::string arm_aes_src = R"rhn(
module arm_aes_tf_test;
target_feature("aes") u32 aes_leaf(u32 x) { wrapping { return x + 5; } }
export c u32 run(u32 x) {
    if (cpu_has("aes")) { return aes_leaf(x); }
    return x;
}
)rhn";
			ParseResult ap = Parser(arm_aes_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "aarch64-unknown-linux-gnu";
			opts.cpu                = "generic";
			opts.features           = "+aes,-neon";
			LLVMCodegenResult res   = LLVMCodeGenerator().Generate(*ap.module, as, opts);
			ASSERT_FALSE(HasErrors(res.diagnostics));
			EXPECT_TRUE(fn_has_noinline(res.llvm_ir, "aes_leaf")) << res.llvm_ir;
		}

		// 8. LLVM CPU table exact alignment:
		//    - `haswell` & `broadwell` do NOT enable `aes` in LLVM -> keep `noinline`;
		//      `skylake` DOES enable `aes` -> omit `noinline`.
		//    - `--mcpu=x86-64-v4 --mattr=-f16c` strips `avx512f` -> keep `noinline`.
		//    - AArch64 `--mattr=+sve,-fullfp16` strips `sve` -> keep `noinline`.
		//    - Non-LLVM alias `--mattr=+bmi1` / AArch64 `--mattr=+pmull` are ignored by LLVM
		//      -> keep `noinline`, while real LLVM `--mattr=+bmi` / `+aes` omit `noinline`.
		{
			const std::string aes_src = R"rhn(
module x86_aes_tf_test;
target_feature("aes") u32 aes_leaf(u32 x) { wrapping { return x + 1; } }
target_feature("bmi1") u32 bmi1_leaf(u32 x) { wrapping { return x + 2; } }
export c u32 run(u32 x) {
    u32 r = x;
    if (cpu_has("aes")) { r = aes_leaf(r); }
    if (cpu_has("bmi1")) { r = bmi1_leaf(r); }
    return r;
}
)rhn";
			ParseResult ap = Parser(aes_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			for (const char* cpu: {"haswell", "broadwell"})
			{
				LLVMCodegenOptions o = UnoptimizedOptions();
				o.target_triple      = "x86_64-unknown-linux-gnu";
				o.cpu                = cpu;
				LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*ap.module, as, o);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_TRUE(fn_has_noinline(r.llvm_ir, "aes_leaf")) << cpu << "\n" << r.llvm_ir;
				EXPECT_FALSE(fn_has_noinline(r.llvm_ir, "bmi1_leaf")) << cpu << "\n" << r.llvm_ir;
			}
			{
				LLVMCodegenOptions sk = UnoptimizedOptions();
				sk.target_triple      = "x86_64-unknown-linux-gnu";
				sk.cpu                = "skylake";
				LLVMCodegenResult r   = LLVMCodeGenerator().Generate(*ap.module, as, sk);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_FALSE(fn_has_noinline(r.llvm_ir, "aes_leaf")) << r.llvm_ir;
			}
			{
				LLVMCodegenOptions bad_bmi = UnoptimizedOptions();
				bad_bmi.target_triple      = "x86_64-unknown-linux-gnu";
				bad_bmi.cpu                = "generic";
				bad_bmi.features           = "+bmi1";
				LLVMCodegenResult r        = LLVMCodeGenerator().Generate(*ap.module, as, bad_bmi);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_TRUE(fn_has_noinline(r.llvm_ir, "bmi1_leaf")) << r.llvm_ir;

				LLVMCodegenOptions good_bmi = UnoptimizedOptions();
				good_bmi.target_triple      = "x86_64-unknown-linux-gnu";
				good_bmi.cpu                = "generic";
				good_bmi.features           = "+bmi";
				LLVMCodegenResult r2        = LLVMCodeGenerator().Generate(*ap.module, as, good_bmi);
				ASSERT_FALSE(HasErrors(r2.diagnostics));
				EXPECT_FALSE(fn_has_noinline(r2.llvm_ir, "bmi1_leaf")) << r2.llvm_ir;
			}
			{
				LLVMCodegenOptions no_f16c = UnoptimizedOptions();
				no_f16c.target_triple      = "x86_64-unknown-linux-gnu";
				no_f16c.cpu                = "x86-64-v4";
				no_f16c.features           = "-f16c";
				LLVMCodegenResult r = LLVMCodeGenerator().Generate(*parsed.module, sem, no_f16c);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_TRUE(fn_has_noinline(r.llvm_ir, "avx512_leaf")) << r.llvm_ir;
				EXPECT_FALSE(fn_has_noinline(r.llvm_ir, "avx2_leaf")) << r.llvm_ir;
			}
		}
		{
			const std::string arm_sve_src = R"rhn(
module arm_sve_pmull_tf_test;
target_feature("sve") u32 sve_leaf(u32 x) { wrapping { return x + 1; } }
target_feature("pmull") u32 pmull_leaf(u32 x) { wrapping { return x + 2; } }
export c u32 run(u32 x) {
    u32 r = x;
    if (cpu_has("sve")) { r = sve_leaf(r); }
    if (cpu_has("pmull")) { r = pmull_leaf(r); }
    return r;
}
)rhn";
			ParseResult ap = Parser(arm_sve_src).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			LLVMCodegenOptions no_fp16 = UnoptimizedOptions();
			no_fp16.target_triple      = "aarch64-unknown-linux-gnu";
			no_fp16.cpu                = "generic";
			no_fp16.features           = "+sve,-fullfp16";
			LLVMCodegenResult r1       = LLVMCodeGenerator().Generate(*ap.module, as, no_fp16);
			ASSERT_FALSE(HasErrors(r1.diagnostics));
			EXPECT_TRUE(fn_has_noinline(r1.llvm_ir, "sve_leaf")) << r1.llvm_ir;

			LLVMCodegenOptions bad_pm = UnoptimizedOptions();
			bad_pm.target_triple      = "aarch64-unknown-linux-gnu";
			bad_pm.cpu                = "generic";
			bad_pm.features           = "+pmull";
			LLVMCodegenResult r2      = LLVMCodeGenerator().Generate(*ap.module, as, bad_pm);
			ASSERT_FALSE(HasErrors(r2.diagnostics));
			EXPECT_TRUE(fn_has_noinline(r2.llvm_ir, "pmull_leaf")) << r2.llvm_ir;

			LLVMCodegenOptions good_pm = UnoptimizedOptions();
			good_pm.target_triple      = "aarch64-unknown-linux-gnu";
			good_pm.cpu                = "generic";
			good_pm.features           = "+aes";
			LLVMCodegenResult r3       = LLVMCodeGenerator().Generate(*ap.module, as, good_pm);
			ASSERT_FALSE(HasErrors(r3.diagnostics));
			EXPECT_FALSE(fn_has_noinline(r3.llvm_ir, "pmull_leaf")) << r3.llvm_ir;
		}

		// 9. `sve` does NOT imply `neon` in LLVM AArch64 baseline:
		//    - Under `+sve` (with baseline `neon`), neither `neon_leaf` nor `sve_leaf` has `noinline`.
		//    - Under BOTH `-neon,+sve` AND `+sve,-neon`, `neon` stays disabled in baseline
		//      (`neon_leaf` keeps `noinline`, `cpu_has("neon")` stays a runtime check) while
		//      `cpu_has("sve")` folds to `true` (and `sve_leaf` conservatively keeps `noinline`
		//      because Rhenium's `target_feature("sve")` feature closure includes `+neon`).
		{
			const std::string arm_sn = R"rhn(
module arm_sve_neon_indep;
target_feature("neon") u32 neon_leaf(u32 x) { wrapping { return x + 1; } }
target_feature("sve") u32 sve_leaf(u32 x) { wrapping { return x + 2; } }
export c u32 run(u32 x) {
    u32 r = x;
    if (cpu_has("neon")) { r = neon_leaf(r); }
    if (cpu_has("sve")) { r = sve_leaf(r); }
    return r;
}
)rhn";
			ParseResult ap = Parser(arm_sn).ParseModule();
			ASSERT_FALSE(HasErrors(ap.diagnostics));
			SemanticModel as = TypeChecker().Check(*ap.module);
			ASSERT_FALSE(HasErrors(as.diagnostics));
			Prover().Prove(*ap.module, as);
			ASSERT_TRUE(as.proof_complete);

			{
				LLVMCodegenOptions o = UnoptimizedOptions();
				o.target_triple      = "aarch64-unknown-linux-gnu";
				o.cpu                = "generic";
				o.features           = "+sve";
				LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*ap.module, as, o);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_FALSE(fn_has_noinline(r.llvm_ir, "neon_leaf")) << r.llvm_ir;
				EXPECT_FALSE(fn_has_noinline(r.llvm_ir, "sve_leaf")) << r.llvm_ir;
			}
			for (const char* mattr: {"-neon,+sve", "+sve,-neon"})
			{
				LLVMCodegenOptions o = UnoptimizedOptions();
				o.target_triple      = "aarch64-unknown-linux-gnu";
				o.cpu                = "generic";
				o.features           = mattr;
				LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*ap.module, as, o);
				ASSERT_FALSE(HasErrors(r.diagnostics));
				EXPECT_TRUE(fn_has_noinline(r.llvm_ir, "neon_leaf")) << mattr << "\n" << r.llvm_ir;
				EXPECT_NE(r.llvm_ir.find("call i64 @__rhenium_cpu_features()"), std::string::npos)
					<< mattr << "\n" << r.llvm_ir;
				EXPECT_NE(r.llvm_ir.find("br i1 true"), std::string::npos)
					<< mattr << "\n" << r.llvm_ir;
				EXPECT_TRUE(fn_has_noinline(r.llvm_ir, "sve_leaf")) << mattr << "\n" << r.llvm_ir;
			}
		}

		// 10. Checked-export wrapper call to kernel MUST carry matching
		//     C-ABI `signext`/`zeroext` attributes on narrow scalar args and return at -O0!
		{
			const std::string narrow_src = R"rhn(
module checked_call_ext_test;
export c u8 narrow_kernel(u8 a, i8 b, bool flag) {
    return flag ? a : u8(b >= 0 ? b : 0);
}
)rhn";
			ParseResult np = Parser(narrow_src).ParseModule();
			ASSERT_FALSE(HasErrors(np.diagnostics));
			SemanticModel ns = TypeChecker().Check(*np.module);
			ASSERT_FALSE(HasErrors(ns.diagnostics));
			Prover().Prove(*np.module, ns);
			ASSERT_TRUE(ns.proof_complete);

			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.checked_exports    = true;
			LLVMCodegenResult r     = LLVMCodeGenerator().Generate(*np.module, ns, opts);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			const std::size_t call_pos = r.llvm_ir.find("call zeroext i8 @narrow_kernel(");
			ASSERT_NE(call_pos, std::string::npos) << r.llvm_ir;
			const std::size_t line_end = r.llvm_ir.find('\n', call_pos);
			const std::string call_line =
				r.llvm_ir.substr(call_pos, line_end == std::string::npos ? std::string::npos
				                                                         : line_end - call_pos);
			EXPECT_NE(call_line.find("i8 zeroext %a"), std::string::npos) << call_line;
			EXPECT_NE(call_line.find("i8 signext %b"), std::string::npos) << call_line;
			EXPECT_NE(call_line.find("i1 zeroext %flag"), std::string::npos) << call_line;
		}
	}
}  // namespace
