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
			generated.llvm_ir.find("define internal zeroext i8 @middle_byte"),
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
			generated.llvm_ir.find("define internal zeroext i8 @first(ptr noalias readonly"),
			std::string::npos
		);
		EXPECT_NE(
			generated.llvm_ir.find("define zeroext i8 @exported_first(ptr noalias readonly"),
			std::string::npos
		);
		EXPECT_EQ(generated.llvm_ir.find("define internal i8 @exported_first"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("i64 %input.len"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("call zeroext i8 @first"), std::string::npos);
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
			generated.diagnostics.front().message.find("64-bit Linux LP64"),
			std::string::npos
		);
		EXPECT_TRUE(generated.llvm_ir.empty());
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
		const std::size_t call =
			generated.llvm_ir.find("call zeroext i8 @first(ptr %values.storage, i64");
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
}  // namespace
