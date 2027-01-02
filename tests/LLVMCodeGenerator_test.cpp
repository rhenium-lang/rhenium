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
		EXPECT_NE(generated.llvm_ir.find("define noundef i32 @c_identity(i32 noundef"), std::string::npos)
			<< generated.llvm_ir;
		EXPECT_NE(
			generated.llvm_ir.find("define noundef i32 @_ZN7example4math8identityEj(i32 noundef"),
			std::string::npos
		) << generated.llvm_ir;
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

		// `lookup_table` must receive `const BigTable` as a `ptr noalias nonnull readonly` with
		// ABI alignment & dereferenceable size, never by value!
		EXPECT_NE(
			generated.llvm_ir.find("define internal i32 @lookup_table(ptr noalias nonnull readonly align 4"),
			std::string::npos
		) << generated.llvm_ir;
		EXPECT_NE(generated.llvm_ir.find("dereferenceable(1028) %tbl"), std::string::npos)
			<< generated.llvm_ir;
		// Non-aliased call `lookup_table(t, idx)` must NOT emit a temp copy alloca for `t`!
		EXPECT_NE(generated.llvm_ir.find("call i32 @lookup_table(ptr nonnull readonly align 4 dereferenceable(1028) %t"), std::string::npos)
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
		// Little-endian AArch64 lowers simd_mismatch_u8x16 via NEON nibble-pack
		// (`simd.shrn` + `llvm.cttz.i64` >> 2); x86-64/other LE targets use `llvm.cttz.i16`.
		const bool has_cttz16 = generated.llvm_ir.find("llvm.cttz.i16") != std::string::npos;
		const bool has_neon_mismatch =
			generated.llvm_ir.find("simd.shrn") != std::string::npos
			&& generated.llvm_ir.find("llvm.cttz.i64") != std::string::npos;
		EXPECT_TRUE(has_cttz16 || has_neon_mismatch) << generated.llvm_ir;
		EXPECT_NE(generated.llvm_ir.find("llvm.cttz.i64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.ctlz.i32"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.bswap.i64"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("llvm.bitreverse.i32"), std::string::npos);

		// Verify both explicit x86-64 and AArch64 unoptimized mismatch lowerings regardless of host.
		LLVMCodegenOptions x86_unopt = UnoptimizedOptions();
		x86_unopt.target_triple      = "x86_64-unknown-linux-gnu";
		LLVMCodegenResult x86_res =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, x86_unopt);
		ASSERT_FALSE(HasErrors(x86_res.diagnostics)) << x86_res.diagnostics.front().detail;
		EXPECT_NE(x86_res.llvm_ir.find("llvm.cttz.i16"), std::string::npos);

		LLVMCodegenOptions arm64_unopt = UnoptimizedOptions();
		arm64_unopt.target_triple      = "aarch64-unknown-linux-gnu";
		LLVMCodegenResult arm64_unopt_res =
			LLVMCodeGenerator().Generate(*parsed.module, semantics, arm64_unopt);
		ASSERT_FALSE(HasErrors(arm64_unopt_res.diagnostics))
			<< arm64_unopt_res.diagnostics.front().detail;
		EXPECT_NE(arm64_unopt_res.llvm_ir.find("simd.shrn"), std::string::npos);
		EXPECT_NE(arm64_unopt_res.llvm_ir.find("llvm.cttz.i64"), std::string::npos);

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
		EXPECT_NE(gen_x64.llvm_ir.find("define noundef signext i8 @widen_signed("), std::string::npos)
			<< gen_x64.llvm_ir;
		EXPECT_NE(gen_x64.llvm_ir.find("define noundef zeroext i8 @widen_unsigned("), std::string::npos)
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

		// No unsound dereferenceable or frame-derived readonly/writeonly on non-const slices;
		// fixed-size `out` params (`mutate_limit`, `out_param_limit_loop`) legitimately carry
		// `nonnull align N dereferenceable(N)`.
		const std::string copy_fn = extract_fn(gen0.llvm_ir, "define void @copy_framed(");
		ASSERT_FALSE(copy_fn.empty());
		EXPECT_EQ(copy_fn.find("dereferenceable("), std::string::npos) << copy_fn;
		EXPECT_EQ(copy_fn.find("readonly"), std::string::npos) << copy_fn;
		EXPECT_EQ(copy_fn.find("writeonly"), std::string::npos) << copy_fn;
			EXPECT_NE(copy_fn.find("ptr noalias"), std::string::npos) << copy_fn;
			{
				const auto        sig_end  = copy_fn.find('\n');
				const std::string sig      = copy_fn.substr(0, sig_end);
				const auto        first_na = sig.find("ptr noalias");
				ASSERT_NE(first_na, std::string::npos) << sig;
				EXPECT_NE(sig.find("ptr noalias", first_na + 11), std::string::npos) << sig;
				EXPECT_NE(sig.find(" %src,"), std::string::npos) << sig;
				EXPECT_NE(sig.find(" %dst,"), std::string::npos) << sig;
			}

		// Valid counted loop rotates; mutated-IV, out-param limit, side-effect step, wrapped cast
		// step, and u128 shift step all stay unrotated (`cfor.cond:`).
		const std::string sum4_fn = extract_fn(gen0.llvm_ir, "define internal i32 @internal_sum4(");
		ASSERT_FALSE(sum4_fn.empty());
		EXPECT_NE(sum4_fn.find("cfor.init.lt"), std::string::npos) << sum4_fn;
		EXPECT_NE(sum4_fn.find("cfor.latch.ne"), std::string::npos) << sum4_fn;
		EXPECT_TRUE(
			sum4_fn.find("getelementptr inbounds nuw i8, ptr %buf") != std::string::npos
			|| sum4_fn.find("getelementptr inbounds i8, ptr %buf") != std::string::npos
		) << sum4_fn;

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

	TEST(RheniumLLVMCodeGenerator, EmitsBranchWeightsNoinlineColdNounrollTargetHasSimd32NeonAndCt128Barrier)
	{
		// 1. Direct `!prof` branch weights (`likely`, `unlikely`, negation, short-circuit `&&`/`||`),
		//    `cold` + `noinline`, `nounroll` on `while` (including `continue`) and `for`,
		//    `simd_mismatch_u8x32` with `min-legal-vector-width=256` + `inbounds`, and `ct_select` 128-bit barrier.
		{
			const std::string src = R"rhn(
module codegen.accel;

cold u32 slow_err(u32 x)
requires x <= 1000
{
    return x + 1;
}

noinline u32 scan32(const u8[] a, const u8[] b)
requires a.len >= 32
requires b.len >= 32
requires a.len <= 100000
requires b.len <= 100000
ensures result <= 32
{
    usize i = 0;
    nounroll while (i + 32 <= a.len && i + 32 <= b.len)
    invariant i <= a.len
    invariant i <= b.len
    {
        const u32 m = simd_mismatch_u8x32(a, i, b, i);
        if (likely(m < 32)) {
            return m;
        }
        i += 32;
        if (unlikely(i == 64)) {
            continue;
        }
    }
    return 0;
}

pub u32 hints_and_loops(const u8[] a, const u8[] b, u32 x, u32 y)
requires a.len >= 32
requires b.len >= 32
requires a.len <= 100000
requires b.len <= 100000
requires x <= 1000
requires y <= 1000
{
    if (unlikely(x > 900 || y > 900)) {
        return slow_err(x);
    }
    u32 acc = 0;
    if (likely(x < 500 && y < 500)) {
        acc = x + y;
    }
    nounroll for (u32 k = 0; likely(k < 4); k += 1)
    invariant k <= 4
    invariant acc <= 2000 + k
    {
        acc += 1;
    }
    return acc + scan32(a, b);
}

pub u128 ct128_sel(secret bool c, secret u128 a, secret u128 b)
{
    return declassify(ct_select(c, a, b));
}

pub u8x16 safe_vload(const u8[] a)
requires a.len >= 16
{
    return vload(u8x16, a, 0);
}

pub unsafe u8x16 unsafe_vload(const u8[] a)
requires a.len >= 16
{
    return vload(u8x16, a, 0);
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);

			// Unoptimized IR checks exact emitted metadata, attributes, and intrinsics.
			LLVMCodegenOptions opts = UnoptimizedOptions();
			opts.target_triple      = "x86_64-unknown-linux-gnu";
			opts.cpu                = "x86-64-v3";
			LLVMCodegenResult r     = LLVMCodeGenerator().Generate(*parsed.module, sem, opts);
			ASSERT_FALSE(HasErrors(r.diagnostics));

			EXPECT_NE(r.llvm_ir.find("!\"branch_weights\", i32 2000, i32 1"), std::string::npos)
				<< r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("!\"branch_weights\", i32 1, i32 2000"), std::string::npos)
				<< r.llvm_ir;
			// Compound `likely(a && b)` and `unlikely(a || b)` lower directly to weighted
			// short-circuit control-flow branches without materializing `phi i1` trampolines.
			EXPECT_NE(r.llvm_ir.find("and.rhs"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("or.rhs"), std::string::npos) << r.llvm_ir;
			EXPECT_EQ(r.llvm_ir.find("logic.end"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("!\"llvm.loop.unroll.disable\""), std::string::npos)
				<< r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("!llvm.loop"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("cold"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("noinline"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("\"min-legal-vector-width\"=\"256\""), std::string::npos)
				<< r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("@llvm.cttz.i32"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("asm sideeffect \"\", \"=r,0\"(i64"), std::string::npos)
				<< r.llvm_ir;
			// Safe vload uses `inbounds`; raw-pointer unsafe_vload does NOT.
			const std::size_t safe_pos   = r.llvm_ir.find("safe_vload");
			const std::size_t unsafe_pos = r.llvm_ir.find("unsafe_vload");
			ASSERT_NE(safe_pos, std::string::npos);
			ASSERT_NE(unsafe_pos, std::string::npos);
			const std::string safe_body = r.llvm_ir.substr(safe_pos, unsafe_pos - safe_pos);
			const std::size_t unsafe_end  = r.llvm_ir.find("\n}\n", unsafe_pos);
			const std::string unsafe_body = unsafe_end == std::string::npos
				? r.llvm_ir.substr(unsafe_pos)
				: r.llvm_ir.substr(unsafe_pos, unsafe_end - unsafe_pos + 3);
			EXPECT_TRUE(
				safe_body.find("getelementptr inbounds nuw i8") != std::string::npos
				|| safe_body.find("getelementptr inbounds i8") != std::string::npos
			) << safe_body;
			EXPECT_EQ(unsafe_body.find("getelementptr inbounds"), std::string::npos)
				<< unsafe_body;

			// AArch64 NEON `shrn` nibble-pack lowering for `simd_mismatch_u8x32`.
			LLVMCodegenOptions arm_opts = UnoptimizedOptions();
			arm_opts.target_triple      = "aarch64-unknown-linux-gnu";
			arm_opts.cpu                = "generic";
			LLVMCodegenResult arm_r     = LLVMCodeGenerator().Generate(*parsed.module, sem, arm_opts);
			ASSERT_FALSE(HasErrors(arm_r.diagnostics));
			EXPECT_NE(arm_r.llvm_ir.find("trunc <8 x i16>"), std::string::npos) << arm_r.llvm_ir;
			EXPECT_NE(arm_r.llvm_ir.find("@llvm.cttz.i64"), std::string::npos) << arm_r.llvm_ir;
		}

		// 2. `target_has("avx2")` statically elides the dead arm BEFORE LLVM IR emission
		//    with zero runtime CPUID helper on both `x86-64` and `x86-64-v3`.
		{
			const std::string src = R"rhn(
module codegen.target_has_test;

target_feature("avx2") u32 avx2_kernel(u32 x)
requires x <= 1000
{
    return x + 42;
}

pub u32 choose(u32 x)
requires x <= 1000
{
    if (target_has("avx2")) {
        return avx2_kernel(x);
    }
    return x + 7;
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);

			LLVMCodegenOptions v1 = UnoptimizedOptions();
			v1.target_triple      = "x86_64-unknown-linux-gnu";
			v1.cpu                = "x86-64";
			LLVMCodegenResult r1  = LLVMCodeGenerator().Generate(*parsed.module, sem, v1);
			ASSERT_FALSE(HasErrors(r1.diagnostics));
			EXPECT_EQ(r1.llvm_ir.find("__rhenium_cpu_features"), std::string::npos) << r1.llvm_ir;
			EXPECT_EQ(r1.llvm_ir.find("call i32 @avx2_kernel"), std::string::npos) << r1.llvm_ir;

			LLVMCodegenOptions v3 = UnoptimizedOptions();
			v3.target_triple      = "x86_64-unknown-linux-gnu";
			v3.cpu                = "x86-64-v3";
			LLVMCodegenResult r3  = LLVMCodeGenerator().Generate(*parsed.module, sem, v3);
			ASSERT_FALSE(HasErrors(r3.diagnostics));
			EXPECT_EQ(r3.llvm_ir.find("__rhenium_cpu_features"), std::string::npos) << r3.llvm_ir;
			EXPECT_NE(r3.llvm_ir.find("call i32 @avx2_kernel"), std::string::npos) << r3.llvm_ir;
		}

		// 3. Audit regressions:
		//    - Secret `simd_mismatch_u8x32` on x86-64 (no BMI) uses nonzero sentinel + cttz.i64(..., true)
		//      and on AArch64 uses inline-asm CT barrier (zero secret-dependent branches across LLVM 19-22).
		//    - Side-effecting LHS in `while (advance(x) || true)` is NEVER skipped by `TryEvalStaticTargetBool`.
		//    - Dead `target_has("avx2")` in `&&` value context and `while (target_has("avx2"))` is elided.
		//    - `--checked-exports` unwraps `likely(...)` in `requires` cleanly.
		{
			const std::string audit_src = R"rhn(
module codegen.audit_reg;

target_feature("avx2") bool avx2_pred(u32 x)
requires x <= 1000
{
    return x > 0;
}

bool advance(out u32 x)
requires x <= 1000
ensures x <= 1000
{
    if (x > 0) {
        x -= 1;
    }
    return false;
}

pub secret u32 secret_mm32(const secret u8[] a, const u8[] b)
requires a.len >= 32
requires b.len >= 32
{
    return simd_mismatch_u8x32(a, 0, b, 0);
}

pub u32 loop_lhs_side_effect(u32 n)
requires n <= 1000
{
    u32 x = n;
    while (advance(x) || true)
    invariant x <= 1000
    {
        if (x == 0) {
            break;
        }
    }
    return x;
}

pub bool short_circuit_and_dead_while(u32 x)
requires x <= 1000
{
    while (target_has("avx2")) {
        if (target_has("avx2") && avx2_pred(x)) {
            break;
        }
    }
    return target_has("avx2") && avx2_pred(x);
}

export c u32 checked_with_likely(u32 x)
requires likely(x <= 100)
{
    return x + 1;
}
)rhn";
			ParseResult parsed = Parser(audit_src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics));
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);

			LLVMCodegenOptions x86_opts = UnoptimizedOptions();
			x86_opts.target_triple      = "x86_64-unknown-linux-gnu";
			x86_opts.cpu                = "x86-64";
			x86_opts.checked_exports    = true;
			LLVMCodegenResult rx = LLVMCodeGenerator().Generate(*parsed.module, sem, x86_opts);
			ASSERT_FALSE(HasErrors(rx.diagnostics));

			// Secret 32B mismatch on x86-64 without BMI uses nonzero sentinel + cttz.i64(true).
			EXPECT_NE(rx.llvm_ir.find("or i64 %simd.m64, 4294967296"), std::string::npos)
				<< rx.llvm_ir;
			EXPECT_NE(rx.llvm_ir.find("@llvm.cttz.i64(i64 %simd.m64.nz, i1 true)"), std::string::npos)
				<< rx.llvm_ir;
			// `while (advance(x) || true)` MUST still call `advance`.
			EXPECT_NE(rx.llvm_ir.find("call zeroext i1 @advance("), std::string::npos)
				<< rx.llvm_ir;
			// Dead `target_has("avx2")` calls in both `while` and value-context `&&` are elided.
			EXPECT_EQ(rx.llvm_ir.find("call zeroext i1 @avx2_pred("), std::string::npos)
				<< rx.llvm_ir;
			// Checked-export wrapper succeeds with `requires likely(x <= 100)`.
			EXPECT_NE(rx.llvm_ir.find("@checked_with_likely_checked("), std::string::npos)
				<< rx.llvm_ir;

			// Secret 32B mismatch on AArch64 uses inline-asm CT barrier.
			LLVMCodegenOptions arm_opts = UnoptimizedOptions();
			arm_opts.target_triple      = "aarch64-unknown-linux-gnu";
			arm_opts.cpu                = "generic";
			LLVMCodegenResult ra = LLVMCodeGenerator().Generate(*parsed.module, sem, arm_opts);
			ASSERT_FALSE(HasErrors(ra.diagnostics));
			EXPECT_NE(ra.llvm_ir.find("asm sideeffect \"\", \"=r,0\"(i32"), std::string::npos)
				<< ra.llvm_ir;
		}

		// 4. Round-2 soundness regressions:
		//    - `if (setit(i) || true)`, `(setit(i) || true) ? ...`, and `if (a[0] == 0 || true)`
		//      MUST NOT fold to `comptime_bool` or skip LHS side effects / bounds obligations!
		//    - A user type alias named `likely` MUST retain its refinement & truncation checks
		//      in both VerificationIR and LLVMCodeGenerator (never treated as branch hint).
		{
			for (const char* must_fail_proof: {
					 "module reg.oob_if;\n"
					 "bool setit(out usize i) ensures i == 1000000 ensures result == false { i = 1000000; return false; }\n"
					 "pub u8 f(const u8[] a) requires a.len == 4 { usize i = 0; if (setit(i) || true) { return a[i]; } return 0; }\n",
					 "module reg.oob_cond;\n"
					 "bool setit(out usize i) ensures i == 1000000 ensures result == false { i = 1000000; return false; }\n"
					 "pub u8 f(const u8[] a) requires a.len == 4 { usize i = 0; const u32 v = (setit(i) || true) ? 1 : 2; return v > 0 ? a[i] : 0; }\n",
					 "module reg.oob_lhs;\n"
					 "pub bool f(const u8[] a) { if (a[0] == 0 || true) { return true; } return false; }\n",
					 "module reg.alias_likely_bad;\n"
					 "type likely = u8 where 1..=12;\n"
					 "pub u8 f(u32 x) { return likely(x); }\n",
				 })
			{
				ParseResult p = Parser(std::string_view(must_fail_proof)).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics)) << must_fail_proof;
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics)) << must_fail_proof;
				Prover().Prove(*p.module, s);
				EXPECT_FALSE(s.proof_complete) << must_fail_proof;
			}

			// Valid conversion through `type likely = u8 where 1..=12;` MUST prove AND emit `trunc i32 to i8`.
			const std::string alias_ok_src = R"rhn(
module reg.alias_likely_ok;
type likely = u8 where 1..=12;
pub u8 narrow_month(u32 x)
requires x >= 1
requires x <= 12
{
    return likely(x);
}
)rhn";
			ParseResult p = Parser(alias_ok_src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics));
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*p.module, s, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_NE(r.llvm_ir.find("trunc i32 "), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find(" to i8"), std::string::npos) << r.llvm_ir;
		}

		// 5. Round-3 regressions:
		//    - Struct sharing a builtin name (`struct cpu_has`, `struct simd_mismatch_u8x16`)
		//      must agree across Semantics, VerificationIR, and LLVMCodeGenerator (keeping
		//      SIMD bounds checks and builtin lowering intact!).
		{
			const std::string struct_bad_bounds = R"rhn(
module reg.struct_simd_bad;
struct simd_mismatch_u8x16 { u32 v; }
pub u32 bad(const u8[] a, const u8[] b) {
    return simd_mismatch_u8x16(a, 0, b, 0);
}
)rhn";
			ParseResult bp = Parser(struct_bad_bounds).ParseModule();
			ASSERT_FALSE(HasErrors(bp.diagnostics));
			SemanticModel bs = TypeChecker().Check(*bp.module);
			ASSERT_FALSE(HasErrors(bs.diagnostics));
			Prover().Prove(*bp.module, bs);
			EXPECT_FALSE(bs.proof_complete);

			const std::string struct_ok = R"rhn(
module reg.struct_builtin_ok;
struct cpu_has { u32 v; }
struct simd_mismatch_u8x16 { u32 v; }
pub u32 ok(const u8[] a, const u8[] b)
requires a.len >= 16
requires b.len >= 16
{
    if (cpu_has("avx2")) {
        return simd_mismatch_u8x16(a, 0, b, 0);
    }
    return 0;
}
)rhn";
			ParseResult gp = Parser(struct_ok).ParseModule();
			ASSERT_FALSE(HasErrors(gp.diagnostics));
			SemanticModel gs = TypeChecker().Check(*gp.module);
			ASSERT_FALSE(HasErrors(gs.diagnostics));
			Prover().Prove(*gp.module, gs);
			ASSERT_TRUE(gs.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			o.cpu                = "x86-64";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*gp.module, gs, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_NE(r.llvm_ir.find("@__rhenium_cpu_features"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("@llvm.cttz.i16"), std::string::npos) << r.llvm_ir;
		}

		// 6. Static codegen edge-case regressions:
		//    - Local `type cfg = bool;` shadowing `cfg(x)` must NOT fold to constant `false` in
		//      VerificationIR or LLVMCodeGenerator (must evaluate `x` and fail `assert !cfg(x)`).
		//    - Shadowing user function `simd_mismatch_u8x32` must NOT bump
		//      `"min-legal-vector-width"` to `"256"`.
		//    - `while (target_has("avx2") && ...)` and `for (...; target_has("avx2") && ...; ...)`
		//      propagate guaranteed target features into the loop body and prune on `x86-64`.
		{
			const std::string cfg_shadow_bad = R"rhn(
module reg.cfg_shadow_bad;
type cfg = bool;
pub bool bad(bool x) {
    assert !cfg(x);
    return cfg(x);
}
)rhn";
			ParseResult cbp = Parser(cfg_shadow_bad).ParseModule();
			ASSERT_FALSE(HasErrors(cbp.diagnostics));
			SemanticModel cbs = TypeChecker().Check(*cbp.module);
			ASSERT_FALSE(HasErrors(cbs.diagnostics));
			Prover().Prove(*cbp.module, cbs);
			EXPECT_FALSE(cbs.proof_complete);

			const std::string cfg_shadow_ok = R"rhn(
module reg.cfg_shadow_ok;
type cfg = bool;
pub bool id_cfg(bool x) {
    return cfg(x);
}
)rhn";
			ParseResult cop = Parser(cfg_shadow_ok).ParseModule();
			ASSERT_FALSE(HasErrors(cop.diagnostics));
			SemanticModel cos = TypeChecker().Check(*cop.module);
			ASSERT_FALSE(HasErrors(cos.diagnostics));
			Prover().Prove(*cop.module, cos);
			ASSERT_TRUE(cos.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			o.cpu                = "x86-64";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*cop.module, cos, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_EQ(r.llvm_ir.find("ret i1 false"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("ret i1 %"), std::string::npos) << r.llvm_ir;
		}
		{
			const std::string simd_shadow = R"rhn(
module reg.simd_shadow_width;
u32 simd_mismatch_u8x32(u32 x) {
    return x;
}
pub u32 call_shadow(u32 x) {
    return simd_mismatch_u8x32(x);
}
)rhn";
			ParseResult sp = Parser(simd_shadow).ParseModule();
			ASSERT_FALSE(HasErrors(sp.diagnostics));
			SemanticModel ss = TypeChecker().Check(*sp.module);
			ASSERT_FALSE(HasErrors(ss.diagnostics));
			Prover().Prove(*sp.module, ss);
			ASSERT_TRUE(ss.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			o.cpu                = "x86-64";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*sp.module, ss, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_EQ(r.llvm_ir.find("\"min-legal-vector-width\"=\"256\""), std::string::npos)
				<< r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("\"min-legal-vector-width\"=\"0\""), std::string::npos)
				<< r.llvm_ir;
		}
		{
			const std::string loop_guard_src = R"rhn(
module reg.loop_target_guard;
target_feature("avx2") u32 avx2_step(u32 x)
{
    wrapping { return x + 1; }
}
pub u32 loop_guard(u32 n)
requires n <= 16
{
    u32 acc = 0;
    u32 i = 0;
    while (target_has("avx2") && i < n)
    invariant i <= n
    decreases n - i
    {
        acc = avx2_step(acc);
        i = i + 1;
    }
    for (u32 j = 0; target_has("avx2") && j < n; j = j + 1)
    invariant j <= n
    decreases n - j
    {
        acc = avx2_step(acc);
    }
    return acc;
}
)rhn";
			ParseResult lp = Parser(loop_guard_src).ParseModule();
			ASSERT_FALSE(HasErrors(lp.diagnostics));
			SemanticModel ls = TypeChecker().Check(*lp.module);
			ASSERT_FALSE(HasErrors(ls.diagnostics)) << ls.diagnostics.front().message;
			Prover().Prove(*lp.module, ls);
			ASSERT_TRUE(ls.proof_complete)
				<< (ls.diagnostics.empty() ? std::string{} : ls.diagnostics.front().message);

			LLVMCodegenOptions base_o = UnoptimizedOptions();
			base_o.target_triple      = "x86_64-unknown-linux-gnu";
			base_o.cpu                = "x86-64";
			LLVMCodegenResult rb      = LLVMCodeGenerator().Generate(*lp.module, ls, base_o);
			ASSERT_FALSE(HasErrors(rb.diagnostics));
			const std::size_t fn_pos = rb.llvm_ir.find("define i32 @__rhn_");
			ASSERT_NE(fn_pos, std::string::npos) << rb.llvm_ir;
			// On baseline x86-64, both guarded loops are statically false -> no call to `avx2_step`.
			EXPECT_EQ(rb.llvm_ir.find("call i32 @avx2_step("), std::string::npos) << rb.llvm_ir;

			LLVMCodegenOptions v3_o = UnoptimizedOptions();
			v3_o.target_triple      = "x86_64-unknown-linux-gnu";
			v3_o.cpu                = "x86-64-v3";
			LLVMCodegenResult rv    = LLVMCodeGenerator().Generate(*lp.module, ls, v3_o);
			ASSERT_FALSE(HasErrors(rv.diagnostics));
			EXPECT_NE(rv.llvm_ir.find("call i32 @avx2_step("), std::string::npos) << rv.llvm_ir;
		}
	}

	TEST(RheniumLLVMCodeGenerator, TailSliceCursorLowersToPointerEndAndHoistedLimitSafely)
	{
		// 1. Dual tail-slice cursors (LZ4/Zlib streaming pattern) lower to `{cur_ptr, end_ptr}`
		//    with hoisted wraparound-safe `limit_ptr`, pointer-only loop PHI, and zero `ptrtoint`
		//    inside the loop body.
		{
			const std::string src = R"rhn(
module tail_slice.lz4_pat;

const usize kInMargin = 32;
const usize kOutMargin = 64;

export c usize copy_chunks(noalias const u8[] src, noalias u8[] dst, usize op_in)
requires op_in <= dst.len
{
    const u8[] sp = src;
    u8[] dp = dst[op_in..dst.len];
    usize op = op_in;
    while (likely(sp.len >= kInMargin))
    invariant op <= dst.len
    decreases dst.len - op
    {
        if (unlikely(dp.len < kOutMargin)) {
            break;
        }
        const u8 b = sp[0];
        dp[0] = b;
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
        dp[0] = sp[0];
        sp = sp[1..sp.len];
        dp = dp[1..dp.len];
        if (dst.len - op >= 2) {
            op = op + 2;
        } else {
            break;
        }
    }
    return sp.len <= src.len ? src.len - sp.len : src.len;
}
)rhn";
			ParseResult p = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics)) << s.diagnostics.front().message;
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete)
				<< (s.diagnostics.empty() ? std::string{} : s.diagnostics.front().message);

			LLVMCodegenOptions o0 = UnoptimizedOptions();
			o0.target_triple      = "x86_64-unknown-linux-gnu";
			o0.cpu                = "x86-64-v3";
			LLVMCodegenResult r0  = LLVMCodeGenerator().Generate(*p.module, s, o0);
			ASSERT_FALSE(HasErrors(r0.diagnostics));
			EXPECT_NE(r0.llvm_ir.find("tail.has_k"), std::string::npos) << r0.llvm_ir;
			EXPECT_NE(r0.llvm_ir.find("tail.limit"), std::string::npos) << r0.llvm_ir;
			EXPECT_NE(r0.llvm_ir.find("tail.next"), std::string::npos) << r0.llvm_ir;
			EXPECT_NE(r0.llvm_ir.find("icmp ult ptr"), std::string::npos) << r0.llvm_ir;
			EXPECT_NE(r0.llvm_ir.find("icmp uge ptr"), std::string::npos) << r0.llvm_ir;

			for (const char* triple: {"x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"})
			{
				LLVMCodegenOptions o3;
				o3.target_triple      = triple;
				o3.cpu                = std::string(triple).find("x86") != std::string::npos
				                            ? "x86-64-v3"
				                            : "generic";
				o3.optimize           = true;
				o3.opt_level          = OptLevel::O3;
				o3.verify_translation = true;
				LLVMCodegenResult r3  = LLVMCodeGenerator().Generate(*p.module, s, o3);
				ASSERT_FALSE(HasErrors(r3.diagnostics)) << triple;
				ASSERT_TRUE(r3.translation_validation.has_value());
				EXPECT_TRUE(r3.translation_validation->ok) << triple;
				// Hot loop carries pointer PHIs and pointer comparisons (no `{ptr, i64}` insertvalue).
				EXPECT_NE(r3.llvm_ir.find("phi ptr"), std::string::npos) << triple << "\n" << r3.llvm_ir;
				EXPECT_EQ(r3.llvm_ir.find("insertvalue { ptr, i64 }"), std::string::npos)
					<< triple << "\n" << r3.llvm_ir;
			}
		}

		// 2. Conservative disqualification cases MUST NOT emit `tail.limit` / `tail.next`:
		//    - `out` parameter mutating `sp`
		//    - non-tail reassignment `sp = src`
		//    - `unsafe` block in function
		//    - `goto` / label in function
		//    - `-g` debug info enabled
		{
			const std::string disq_src = R"rhn(
module tail_slice.disq;

void reset_slice(out const u8[] s, const u8[] other) {
    s = other;
}

export c usize disq_out(const u8[] src) {
    const u8[] sp = src;
    if (sp.len >= 4) {
        sp = sp[1..sp.len];
    }
    reset_slice(sp, src);
    return sp.len;
}

export c usize disq_reassign(const u8[] src) {
    const u8[] sp = src;
    if (sp.len >= 4) {
        sp = sp[1..sp.len];
    }
    sp = src;
    return sp.len;
}

export c usize disq_unsafe(const u8[] src) {
    const u8[] sp = src;
    if (sp.len >= 4) {
        sp = sp[1..sp.len];
    }
    unsafe {
        const u8* p = raw_ptr(sp);
        if (p == null) { return 0; }
    }
    return sp.len;
}

export c usize disq_goto(const u8[] src) {
    const u8[] sp = src;
    if (sp.len >= 4) {
        sp = sp[1..sp.len];
        goto done;
    }
done:
    return sp.len;
}
)rhn";
			ParseResult p = Parser(disq_src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics)) << s.diagnostics.front().message;
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete);

			LLVMCodegenOptions o0 = UnoptimizedOptions();
			o0.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult r0  = LLVMCodeGenerator().Generate(*p.module, s, o0);
			ASSERT_FALSE(HasErrors(r0.diagnostics));
			EXPECT_EQ(r0.llvm_ir.find("tail.limit"), std::string::npos) << r0.llvm_ir;
			EXPECT_EQ(r0.llvm_ir.find("tail.next"), std::string::npos) << r0.llvm_ir;
		}
		{
			const std::string dbg_src = R"rhn(
module tail_slice.dbg;
export c usize step_dbg(const u8[] src) {
    const u8[] sp = src;
    if (sp.len >= 4) { sp = sp[1..sp.len]; }
    return sp.len;
}
)rhn";
			ParseResult p = Parser(dbg_src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics));
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete);

			LLVMCodegenOptions od = UnoptimizedOptions();
			od.target_triple      = "x86_64-unknown-linux-gnu";
			od.debug_info         = true;
			LLVMCodegenResult rd  = LLVMCodeGenerator().Generate(*p.module, s, od);
			ASSERT_FALSE(HasErrors(rd.diagnostics));
			EXPECT_EQ(rd.llvm_ir.find("tail.limit"), std::string::npos) << rd.llvm_ir;
			EXPECT_EQ(rd.llvm_ir.find("tail.next"), std::string::npos) << rd.llvm_ir;
		}

		// 3. Round-5 regressions (Drop 8):
		//    - `type ctz32 = u32;` must NOT be treated as CountTrailingZeros in VerificationIR
		//      (must reject `u8(ctz32(x))` without `x <= 255`, and lower to `trunc` when proved).
		//    - `Sparse(1)` unsuffixed integer literal must NOT bypass enum membership proof!
		//    - `defer` in function disqualifies tail-slice cursor lowering (zero stack corruption).
		//    - Local `const usize kLocalMargin = 24;` optimizes to hoisted `tail.limit`.
		{
			const std::string ctz_bad = R"rhn(
module reg.ctz_alias_bad;
type ctz32 = u32;
pub u8 bad(u32 x) {
    return u8(ctz32(x));
}
)rhn";
			ParseResult p = Parser(ctz_bad).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics));
			Prover().Prove(*p.module, s);
			EXPECT_FALSE(s.proof_complete);

			const std::string ctz_ok = R"rhn(
module reg.ctz_alias_ok;
type ctz32 = u32;
pub u8 ok(u32 x) requires x <= 255 {
    return u8(ctz32(x));
}
)rhn";
			ParseResult p2 = Parser(ctz_ok).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			SemanticModel s2 = TypeChecker().Check(*p2.module);
			ASSERT_FALSE(HasErrors(s2.diagnostics));
			Prover().Prove(*p2.module, s2);
			ASSERT_TRUE(s2.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult r2 = LLVMCodeGenerator().Generate(*p2.module, s2, o);
			ASSERT_FALSE(HasErrors(r2.diagnostics));
			EXPECT_EQ(r2.llvm_ir.find("@llvm.cttz.i32"), std::string::npos) << r2.llvm_ir;
			EXPECT_NE(r2.llvm_ir.find("trunc i32 "), std::string::npos) << r2.llvm_ir;
		}
		{
			const std::string sparse_bad = R"rhn(
module reg.sparse_lit_bad;
pub enum Sparse : u32 { A = 0, B = 100000 }
pub Sparse bad() { return Sparse(1); }
)rhn";
			ParseResult p = Parser(sparse_bad).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics)) << s.diagnostics.front().message;
			Prover().Prove(*p.module, s);
			EXPECT_FALSE(s.proof_complete);

			const std::string sparse_ok = R"rhn(
module reg.sparse_lit_ok;
pub enum Sparse : u32 { A = 0, B = 100000 }
pub Sparse ok_a() { return Sparse(0); }
pub Sparse ok_b() { return Sparse(100000); }
)rhn";
			ParseResult p2 = Parser(sparse_ok).ParseModule();
			ASSERT_FALSE(HasErrors(p2.diagnostics));
			SemanticModel s2 = TypeChecker().Check(*p2.module);
			ASSERT_FALSE(HasErrors(s2.diagnostics));
			Prover().Prove(*p2.module, s2);
			EXPECT_TRUE(s2.proof_complete);
		}
		{
			const std::string defer_disq = R"rhn(
module reg.defer_tail_disq;
export c usize with_defer(const u8[] src, const u8[] other, out usize out_len) {
    const u8[] sp = src;
    defer {
        out_len = sp.len;
    }
    {
        const u8[] sp = other;
        if (sp.len >= 4) {
            sp = sp[1..sp.len];
        }
        return sp.len;
    }
}
)rhn";
			ParseResult p = Parser(defer_disq).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics));
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*p.module, s, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_EQ(r.llvm_ir.find("tail.limit"), std::string::npos) << r.llvm_ir;
			EXPECT_EQ(r.llvm_ir.find("tail.next"), std::string::npos) << r.llvm_ir;
		}
		{
			const std::string local_const_src = R"rhn(
module reg.local_const_tail;
export c usize local_thresh(const u8[] src) {
    const usize kLocalMargin = 24;
    const u8[] sp = src;
    if (sp.len >= kLocalMargin) {
        sp = sp[4..sp.len];
    }
    return sp.len;
}
)rhn";
			ParseResult p = Parser(local_const_src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel s = TypeChecker().Check(*p.module);
			ASSERT_FALSE(HasErrors(s.diagnostics));
			Prover().Prove(*p.module, s);
			ASSERT_TRUE(s.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult r  = LLVMCodeGenerator().Generate(*p.module, s, o);
			ASSERT_FALSE(HasErrors(r.diagnostics));
			EXPECT_NE(r.llvm_ir.find("tail.has_k"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("tail.limit"), std::string::npos) << r.llvm_ir;
			EXPECT_NE(r.llvm_ir.find("icmp ult ptr"), std::string::npos) << r.llvm_ir;
		}
		{
			// Shadowing a hosted I/O name (`type println = u8;`) must enforce conversion bounds
			// in VerificationIR (not emit hosted-IO Call) and lower to `trunc` in LLVM IR.
			const std::string io_bad = R"rhn(
module reg.io_alias_bad;
type println = u8;
pub u8 bad(u32 x) {
    return println(x);
}
)rhn";
			ParseResult bp = Parser(io_bad).ParseModule();
			ASSERT_FALSE(HasErrors(bp.diagnostics));
			SemanticModel bs = TypeChecker().Check(*bp.module);
			ASSERT_FALSE(HasErrors(bs.diagnostics));
			Prover().Prove(*bp.module, bs);
			EXPECT_FALSE(bs.proof_complete);

			const std::string io_ok = R"rhn(
module reg.io_alias_ok;
type println = u8;
pub u8 ok(u32 x) requires x <= 255 {
    return println(x);
}
)rhn";
			ParseResult gp = Parser(io_ok).ParseModule();
			ASSERT_FALSE(HasErrors(gp.diagnostics));
			SemanticModel gs = TypeChecker().Check(*gp.module);
			ASSERT_FALSE(HasErrors(gs.diagnostics));
			Prover().Prove(*gp.module, gs);
			ASSERT_TRUE(gs.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult gr = LLVMCodeGenerator().Generate(*gp.module, gs, o);
			ASSERT_FALSE(HasErrors(gr.diagnostics));
			EXPECT_EQ(gr.llvm_ir.find("@write"), std::string::npos) << gr.llvm_ir;
			EXPECT_NE(gr.llvm_ir.find("trunc i32 "), std::string::npos) << gr.llvm_ir;
		}
		{
			// Combined branch-hint, tail-slice, and SIMD regressions:
			// 1. Contextual enum literal `const Sparse s = 1;` must be rejected at type-checking!
			const std::string bad_ctx_enum = R"rhn(
module reg.bad_ctx_enum;
pub enum Sparse : u32 { A = 0, B = 100000 }
pub Sparse bad() {
    const Sparse s = 1;
    return Sparse(s);
}
)rhn";
			ParseResult ep = Parser(bad_ctx_enum).ParseModule();
			ASSERT_FALSE(HasErrors(ep.diagnostics));
			SemanticModel es = TypeChecker().Check(*ep.module);
			EXPECT_TRUE(HasErrors(es.diagnostics));

			// 1b. Signed `i128` enum negative case `-1` must NOT match unsigned `UINT64_MAX`!
			const std::string bad_i128_enum = R"rhn(
module reg.bad_i128_enum;
pub enum E128 : i128 { Neg = -1, Zero = 0 }
pub E128 bad() {
    const E128 s = 18446744073709551615;
    return E128(s);
}
)rhn";
			ParseResult ep128 = Parser(bad_i128_enum).ParseModule();
			ASSERT_FALSE(HasErrors(ep128.diagnostics));
			SemanticModel es128 = TypeChecker().Check(*ep128.module);
			EXPECT_TRUE(HasErrors(es128.diagnostics));

			// 2. User function `println` shadows hosted I/O cleanly (calls user fn, not @write).
			const std::string fn_println = R"rhn(
module reg.user_println;
u32 println(u32 x) { return x; }
pub u32 run(u32 x) { return println(x); }
)rhn";
			ParseResult pp = Parser(fn_println).ParseModule();
			ASSERT_FALSE(HasErrors(pp.diagnostics));
			SemanticModel ps = TypeChecker().Check(*pp.module);
			ASSERT_FALSE(HasErrors(ps.diagnostics)) << ps.diagnostics.front().message;
			Prover().Prove(*pp.module, ps);
			ASSERT_TRUE(ps.proof_complete);
			LLVMCodegenOptions o = UnoptimizedOptions();
			o.target_triple      = "x86_64-unknown-linux-gnu";
			LLVMCodegenResult pr = LLVMCodeGenerator().Generate(*pp.module, ps, o);
			ASSERT_FALSE(HasErrors(pr.diagnostics));
			EXPECT_EQ(pr.llvm_ir.find("@write"), std::string::npos) << pr.llvm_ir;
			EXPECT_NE(pr.llvm_ir.find("call i32 @println("), std::string::npos) << pr.llvm_ir;

			// 3. Vector alias conversion `type V = u8x16; V(v)`, secret bool alias `B(secret_u32)`,
			//    loop feature expansion (`avx2` implies `avx`), and secret `simd_mismatch_u8x16`
			//    nonzero sentinel (`cttz.i32(..., i1 true)`).
			const std::string combo = R"rhn(
module reg.codegen_combo;
type V = u8x16;
type B = bool;
target_feature("avx") u32 avx_only(u32 x) { return x; }
pub u8x16 vec_id(u8x16 v) { return V(v); }
pub secret bool to_sec_bool(secret u32 x) { return B(x); }
pub u32 loop_implies_avx(u32 n)
requires n <= 8
{
    u32 acc = 0;
    u32 i = 0;
    while (target_has("avx2") && i < n)
    invariant i <= n
    decreases n - i
    {
        acc = avx_only(acc);
        i = i + 1;
    }
    return acc;
}
pub secret u32 sec_mismatch16(const secret u8[] a, const secret u8[] b)
requires a.len >= 16
requires b.len >= 16
{
    return simd_mismatch_u8x16(a, 0, b, 0);
}
)rhn";
			ParseResult cp = Parser(combo).ParseModule();
			ASSERT_FALSE(HasErrors(cp.diagnostics));
			SemanticModel cs = TypeChecker().Check(*cp.module);
			ASSERT_FALSE(HasErrors(cs.diagnostics)) << cs.diagnostics.front().message;
			Prover().Prove(*cp.module, cs);
			ASSERT_TRUE(cs.proof_complete);
			LLVMCodegenResult cr = LLVMCodeGenerator().Generate(*cp.module, cs, o);
			ASSERT_FALSE(HasErrors(cr.diagnostics));
			EXPECT_EQ(cr.llvm_ir.find("vec.splat"), std::string::npos) << cr.llvm_ir;
			EXPECT_NE(cr.llvm_ir.find("icmp ne i32 "), std::string::npos) << cr.llvm_ir;
			EXPECT_NE(cr.llvm_ir.find("@llvm.cttz.i32(i32 %simd.mask32.nz, i1 true)"),
			          std::string::npos)
				<< cr.llvm_ir;
		}
	}

	TEST(RheniumLLVMCodeGenerator, Wave2SoundCodegenLoweringsAndNegativeGates)
	{
			// 1. Positive tests for D1 (preserve_mostcc + tail-call exclusion), D2a (cold call
			//    branch weights), D3 (decreases -> willreturn+mustprogress), D4 (inbounds nuw),
			//    D5c (sound out + internal noalias), D6 (vshuffle splat-insert), D7 (packed u16),
			//    D8 (bzhi32/64 + narrow idx), D9 (nounroll -> vectorize.enable=false), paired
			//    u32 load/store, and D10/D10b (pointer cursor + B2 plain gep on `cur - d`).
			const std::string src = R"rhn(
module reg.wave2_pos;

pub struct FlatOut { u64 a; u64 b; }

cold noinline u32 cold_non_tail(u32 x)
requires x <= 1000
{
    return x + 7;
}

cold noinline u32 cold_tail_helper(u32 x)
requires x <= 1000
{
    return x + 13;
}

inline void copy_back(u8[] dst, usize out0, usize dist, usize n)
requires dst.len <= 1048576
requires out0 <= dst.len
requires dist >= 1 && dist <= out0
requires n <= 64 && out0 + n <= dst.len
modifies dst
{
    const usize src0 = out0 - dist;
    usize k = 0;
    nounroll while (k < n)
    invariant k <= n
    decreases n - k
    {
        dst[out0 + k] = dst[src0 + k];
        k += 1;
    }
}

void internal_disjoint_helper(const u32[] src, u32[] dst, out FlatOut fo)
requires src.len >= 4 && dst.len >= 4
modifies dst, fo
{
    const usize o = 0;
    const u64 pair = u64(src[o]) | (u64(src[o + 1]) << 32u64);
    dst[o] = u32(pair & 0xffffffffu64);
    dst[o + 1] = u32(pair >> 32u64);
    fo.a = pair;
    fo.b = u64(src[2]);
}

pub u32 run_all(
    noalias const u32[] src,
    noalias u32[] dst32,
    noalias u8[] out_buf,
    u32 x,
    u32 n_bits,
    u32 narrow_bits,
    u8 tag,
    u8x16 vec_in,
    out FlatOut fo,
    out u8x16 vec_out,
    out usize cur_out
)
requires src.len >= 8 && dst32.len >= 8
requires out_buf.len >= 128 && out_buf.len <= 1048576
requires x <= 500
requires narrow_bits <= 15u32
modifies dst32, out_buf, fo, vec_out, cur_out
{
    if (x == 499u32) {
        return cold_tail_helper(x);
    }
    u32 acc = 0;
    if (x == 498u32) {
        acc = cold_non_tail(x);
    }
    internal_disjoint_helper(src, dst32, fo);
    // D7 packed u16 load.
    const u32 k = x & 7u32;
    const u32 half = (src[usize(k >> 1u32)] >> ((k & 1u32) << 4u32)) & 0xffffu32;
    // D8 bzhi32/bzhi64 (including narrow_bits <= 15 that exercises dead-branch guard!).
    const u32 b1 = bzhi32(x, n_bits);
    const u32 b2 = bzhi32(x, narrow_bits);
    const u64 b3 = bzhi64(u64(x), u64(n_bits));
    // D6 vshuffle single-lane splat-insert.
    vec_out = vshuffle(vec_in, u8x16(tag), 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14);
    // D10 mutable u8[] pointer cursor with verified invariant + backward lookback `cur - d`.
    usize cur = 4;
    usize lim = out_buf.len - 64;
    if (lim > 1024) {
        lim = 1024;
    }
    out_buf[0] = 1u8;
    out_buf[1] = 2u8;
    out_buf[2] = 3u8;
    out_buf[3] = 4u8;
    while (cur <= lim)
    invariant cur >= 4 && cur <= out_buf.len
    decreases out_buf.len - cur
    {
        out_buf[cur] = out_buf[cur - 2];
        const usize op = cur + 1;
        copy_back(out_buf, op, 2, 4);
        cur = op + 4;
    }
    cur_out = cur;
    wrapping {
        return acc + half + b1 + b2 + u32(b3);
    }
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << sem.diagnostics.front().message;
			Prover().Prove(*parsed.module, sem);
			ASSERT_TRUE(sem.proof_complete);

			// Unoptimized x86-64-v3 IR checks.
			LLVMCodegenOptions v3 = UnoptimizedOptions();
			v3.target_triple      = "x86_64-unknown-linux-gnu";
			v3.cpu                = "x86-64-v3";
			LLVMCodegenResult r_v3 = LLVMCodeGenerator().Generate(*parsed.module, sem, v3);
			ASSERT_FALSE(HasErrors(r_v3.diagnostics)) << r_v3.diagnostics.front().detail;

			// D1: non-tail cold helper gets `preserve_mostcc`; tail-called helper does NOT!
			EXPECT_NE(r_v3.llvm_ir.find("define internal preserve_mostcc i32 @cold_non_tail("),
			          std::string::npos)
				<< r_v3.llvm_ir;
			EXPECT_EQ(r_v3.llvm_ir.find("preserve_mostcc i32 @cold_tail_helper("),
			          std::string::npos)
				<< r_v3.llvm_ir;
			// D2a: cold call arm branch weights.
			EXPECT_NE(r_v3.llvm_ir.find("!\"branch_weights\""), std::string::npos);
			// D3: willreturn + mustprogress.
			EXPECT_NE(r_v3.llvm_ir.find("willreturn"), std::string::npos);
			EXPECT_NE(r_v3.llvm_ir.find("mustprogress"), std::string::npos);
			// D4: inbounds nuw GEPs.
			EXPECT_NE(r_v3.llvm_ir.find("getelementptr inbounds nuw"), std::string::npos);
			// D5c: sound noalias on internal helper's slices + `out` param (NO `writable` on `out`!).
			EXPECT_NE(r_v3.llvm_ir.find("define internal void @internal_disjoint_helper(ptr noalias"),
			          std::string::npos)
				<< r_v3.llvm_ir;
			EXPECT_NE(r_v3.llvm_ir.find("ptr noalias nonnull align 8 captures(none) dereferenceable(16) %fo"),
			          std::string::npos)
				<< r_v3.llvm_ir;
			EXPECT_EQ(r_v3.llvm_ir.find("writable %fo"), std::string::npos);
			// D6: vshuffle splat-insert -> `vshuffle.ins` (not just splat constructor).
			EXPECT_NE(r_v3.llvm_ir.find("%vshuffle.ins = insertelement <16 x i8>"),
			          std::string::npos)
				<< r_v3.llvm_ir;
			// D7: packed u16 load (both generic and decomposed `base + ((k >> 1) & M)`).
			EXPECT_NE(r_v3.llvm_ir.find("load i16, ptr %packed16.ptr, align 2"),
			          std::string::npos);
			// Paired u32 load & store fusion (scoped to `%u32pair.ld.ptr` / `%u32pair.st.ptr`).
			EXPECT_NE(r_v3.llvm_ir.find("load i64, ptr %u32pair.ld.ptr, align 4"),
			          std::string::npos);
			EXPECT_NE(r_v3.llvm_ir.find(", ptr %u32pair.st.ptr, align 4"),
			          std::string::npos);
			// D8: BMI2 bzhi intrinsic on x86-64-v3.
			EXPECT_NE(r_v3.llvm_ir.find("@llvm.x86.bmi.bzhi.32("), std::string::npos);
			EXPECT_NE(r_v3.llvm_ir.find("@llvm.x86.bmi.bzhi.64("), std::string::npos);
			// D9: nounroll disables vectorization too.
			EXPECT_NE(r_v3.llvm_ir.find("!\"llvm.loop.vectorize.enable\", i1 false"),
			          std::string::npos);
			// D10 + B2: pointer cursor cmp emitted, and negative lookback `cur - 2` uses plain
			// `getelementptr i8, ptr %idxcur.dp..., i64 -2` (NO `inbounds` or `nuw`).
			EXPECT_NE(r_v3.llvm_ir.find("%idxcur.lim = getelementptr inbounds nuw i8"),
			          std::string::npos);
			EXPECT_NE(r_v3.llvm_ir.find("icmp ule ptr %idxcur.dp"), std::string::npos);
			{
				const auto lb_pos = r_v3.llvm_ir.find(", i64 -2\n");
				ASSERT_NE(lb_pos, std::string::npos) << r_v3.llvm_ir;
				const auto line_start = r_v3.llvm_ir.rfind('\n', lb_pos);
				const std::string lb_line =
					r_v3.llvm_ir.substr(line_start + 1, lb_pos - line_start + 7);
				EXPECT_NE(lb_line.find("= getelementptr i8, ptr %idxcur.dp"), std::string::npos)
					<< lb_line;
				EXPECT_EQ(lb_line.find("inbounds"), std::string::npos) << lb_line;
				EXPECT_EQ(lb_line.find("nuw"), std::string::npos) << lb_line;
			}

			// D10b: immutable parameter cursor promotion in `copy_back` (`%out0.dp`).
			{
				const auto cb_pos = r_v3.llvm_ir.find("define internal void @copy_back(");
				ASSERT_NE(cb_pos, std::string::npos);
				const auto        cb_end = r_v3.llvm_ir.find("\n}\n", cb_pos);
				const std::string cb_ir  = r_v3.llvm_ir.substr(cb_pos, cb_end - cb_pos + 3);
				EXPECT_NE(cb_ir.find("%out0.dp = getelementptr i8, ptr %dst"), std::string::npos)
					<< cb_ir;
			}
			// Positive D7 decomposition test (`slot = b + usize((k >> 1) & 7)` -> `%packed16.base`).
			const std::string decomp_src = R"rhn(
module reg.wave2_packed16_decomp;
pub u32 load_bucket_half(const u32[] arr, usize b, u32 k_in)
requires arr.len >= 32 && b <= 16
{
    const u32 k = k_in & 15u32;
    const usize slot = b + usize((k >> 1u32) & 7u32);
    return (arr[slot] >> ((k & 1u32) << 4u32)) & 65535u32;
}
)rhn";
			ParseResult dp = Parser(decomp_src).ParseModule();
			ASSERT_FALSE(HasErrors(dp.diagnostics));
			SemanticModel ds = TypeChecker().Check(*dp.module);
			ASSERT_FALSE(HasErrors(ds.diagnostics)) << ds.diagnostics.front().message;
			Prover().Prove(*dp.module, ds);
			ASSERT_TRUE(ds.proof_complete);
			LLVMCodegenResult dr = LLVMCodeGenerator().Generate(*dp.module, ds, v3);
			ASSERT_FALSE(HasErrors(dr.diagnostics)) << dr.diagnostics.front().detail;
			EXPECT_NE(dr.llvm_ir.find("%packed16.base = getelementptr inbounds nuw i32"),
			          std::string::npos)
				<< dr.llvm_ir;
			EXPECT_NE(dr.llvm_ir.find("load i16, ptr %packed16.ptr, align 2"),
			          std::string::npos);

			// D8 baseline x86-64: MUST NOT emit BMI2 intrinsic!
			LLVMCodegenOptions x64 = UnoptimizedOptions();
			x64.target_triple      = "x86_64-unknown-linux-gnu";
			x64.cpu                = "x86-64";
			LLVMCodegenResult r_x64 = LLVMCodeGenerator().Generate(*parsed.module, sem, x64);
			ASSERT_FALSE(HasErrors(r_x64.diagnostics)) << r_x64.diagnostics.front().detail;
			EXPECT_EQ(r_x64.llvm_ir.find("@llvm.x86.bmi.bzhi"), std::string::npos);

			// P1-4: aarch64-unknown-linux-gnu coverage (preserve_mostcc, D10 cursor,
			// portable bzhi, no-builtin-memcpy/memmove, and vshuffle 256-bit gate).
			LLVMCodegenOptions a64 = UnoptimizedOptions();
			a64.target_triple      = "aarch64-unknown-linux-gnu";
			a64.cpu                = "generic";
			LLVMCodegenResult r_a64 = LLVMCodeGenerator().Generate(*parsed.module, sem, a64);
			ASSERT_FALSE(HasErrors(r_a64.diagnostics)) << r_a64.diagnostics.front().detail;
			EXPECT_NE(r_a64.llvm_ir.find("define internal preserve_mostcc i32 @cold_non_tail("),
			          std::string::npos)
				<< r_a64.llvm_ir;
			EXPECT_NE(r_a64.llvm_ir.find("call preserve_mostcc i32 @cold_non_tail("),
			          std::string::npos);
			EXPECT_NE(r_a64.llvm_ir.find("%idxcur.lim = getelementptr inbounds nuw i8"),
			          std::string::npos);
			EXPECT_NE(r_a64.llvm_ir.find("icmp ule ptr %idxcur.dp"), std::string::npos);
			EXPECT_EQ(r_a64.llvm_ir.find("@llvm.x86.bmi.bzhi"), std::string::npos);
			EXPECT_NE(r_a64.llvm_ir.find("\"no-builtin-memcpy\""), std::string::npos);
			EXPECT_NE(r_a64.llvm_ir.find("\"no-builtin-memmove\""), std::string::npos);

			// Verify 256-bit `vshuffle` splat-insert stays plain `shufflevector` on aarch64
			// (`total_bits > 128` gate), while firing on x86-64-v3 (`vshuffle.ins`)!
			const std::string a64_vshuf_src = R"rhn(
module reg.wave2_a64_vshuf;
pub u8x32 shift_insert32(u8x32 v, u8 b)
{
    return vshuffle(v, u8x32(b), 32, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
                    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30);
}
)rhn";
			ParseResult avp = Parser(a64_vshuf_src).ParseModule();
			ASSERT_FALSE(HasErrors(avp.diagnostics));
			SemanticModel avs = TypeChecker().Check(*avp.module);
			ASSERT_FALSE(HasErrors(avs.diagnostics)) << avs.diagnostics.front().message;
			Prover().Prove(*avp.module, avs);
			ASSERT_TRUE(avs.proof_complete);
			LLVMCodegenResult avr = LLVMCodeGenerator().Generate(*avp.module, avs, a64);
			ASSERT_FALSE(HasErrors(avr.diagnostics)) << avr.diagnostics.front().detail;
			EXPECT_EQ(avr.llvm_ir.find("vshuffle.ins"), std::string::npos);
			EXPECT_NE(avr.llvm_ir.find("shufflevector <32 x i8>"), std::string::npos);
			LLVMCodegenResult avr_v3 = LLVMCodeGenerator().Generate(*avp.module, avs, v3);
			ASSERT_FALSE(HasErrors(avr_v3.diagnostics)) << avr_v3.diagnostics.front().detail;
			EXPECT_NE(avr_v3.llvm_ir.find("%vshuffle.ins = insertelement <32 x i8>"),
			          std::string::npos)
				<< avr_v3.llvm_ir;

			// D1 with max_stack_bytes budget: MUST NOT emit `preserve_mostcc`!
			LLVMCodegenOptions stk = v3;
			stk.has_max_stack_budget = true;
			LLVMCodegenResult r_stk  = LLVMCodeGenerator().Generate(*parsed.module, sem, stk);
			ASSERT_FALSE(HasErrors(r_stk.diagnostics));
			EXPECT_EQ(r_stk.llvm_ir.find("preserve_mostcc"), std::string::npos);

			// 2. Negative soundness gates:
			//    (a) `out StructWithSlice` MUST NOT get `noalias` (self-aliasing risk).
			//    (b) Local slice views aliasing same buffer passed to internal helper MUST NOT
			//        get `noalias`.
			//    (c) `export c` with `const Struct*` + `out u64` MUST NOT put `noalias` on `out`.
			//    (d) Non-const by-value struct carrying a slice (`ViewHolder w`) MUST strip
			//        propagated `noalias` and `captures(none)` on internal helpers (P0-4).
			//    (e) Paired u32 load/store inside `wrapping` MUST NOT fuse (P0-1).
			//    (f) Packed u16 load with mutated `base` or inside `wrapping` MUST NOT
			//        re-evaluate `base` or emit `packed16.ptr` (P0-2, P0-3).
			//    (g) Counted `for` loop IV with nested `while` MUST NOT become an index
			//        cursor, and `while` without `invariant cur <= dst.len` MUST NOT emit
			//        `icmp ult ptr %idxcur.dp` (P0-5).
			//    (h) Transitive extern/mutable-global callee MUST snapshot `const BigCfg`
			//        parameter before call (P0-6).
			const std::string neg_src = R"rhn(
module reg.wave2_neg;

extern unsafe void ext_mutate();

pub struct ViewHolder { u8[] view; u8[8] inner; }
pub struct BigCfg { u64 a; u64 b; u64 c; u64 d; }

pub void mutate_holder(out ViewHolder h)
modifies h
{
    h.inner[0] = 42u8;
}

void alias_helper(u8[] a, u8[] b)
requires a.len >= 4 && b.len >= 4
modifies a, b
{
    a[0] = b[0];
}

pub void call_aliasing_views(u8[] buf)
requires buf.len >= 8
modifies buf
{
    u8[] s1 = buf[0..4];
    u8[] s2 = buf[2..6];
    alias_helper(s1, s2);
}

void byval_view_helper(u8[] dst, ViewHolder w)
requires dst.len >= 4 && w.view.len >= 4
modifies dst
{
    dst[0] = w.view[0];
}

pub void call_byval_view(u8[] buf)
requires buf.len >= 8
modifies buf
{
    ViewHolder w = { .view = buf[0..4], .inner = { 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8 } };
    byval_view_helper(buf[0..4], w);
}

export c void export_cfg_out(const BigCfg cfg, out u64 res)
requires cfg.a <= 1000 && cfg.b <= 1000
modifies res
{
    res = cfg.a + cfg.b;
}

pub u64 wrapping_pair_load(const u32[] arr, u8 o)
requires arr.len >= 256
{
    wrapping {
        return u64(arr[o]) | (u64(arr[o + 1u8]) << 32u64);
    }
}

pub void wrapping_pair_store(u32[] arr, u8 o, u64 v)
requires arr.len >= 256
modifies arr
{
    wrapping {
        arr[o] = u32(v);
        arr[o + 1u8] = u32(v >> 32u64);
    }
}

pub u32 packed_u16_mutated_base(const u32[] arr, u32 k_in)
requires arr.len >= 32
{
    const u32 k = k_in & 15u32;
    usize b = 0;
    const usize slot = b + usize((k >> 1u32) & 7u32);
    b = 16;
    assert b == 16;
    return (arr[slot] >> ((k & 1u32) << 4u32)) & 65535u32;
}

pub u32 packed_u16_wrapping(const u32[] arr, u32 k_in, u8 b)
requires arr.len >= 256
{
    const u32 k = k_in & 15u32;
    wrapping {
        const u8 slot = b + u8((k >> 1u32) & 7u32);
        return (arr[slot] >> ((k & 1u32) << 4u32)) & 65535u32;
    }
}

pub void for_iv_with_nested_while(u8[] dst, usize n)
requires dst.len >= 16 && n <= 8
modifies dst
{
    for (usize i = 0; i < n; i += 1)
    decreases n - i
    {
        usize k = 0;
        while (i < dst.len && k < 2)
        invariant i <= dst.len && k <= 2
        decreases 2 - k
        {
            dst[i] = u8(k);
            k += 1;
        }
    }
}

pub void while_missing_invariant(u8[] dst)
requires dst.len >= 8
modifies dst
{
    usize p = 0;
    while (p < dst.len)
    decreases dst.len - p
    {
        dst[p] = 7u8;
        p += 1;
    }
}

u32 replace_word(u32[] arr)
requires arr.len >= 1
modifies arr
{
    arr[0] = 0x33334444u32;
    return 0u32;
}

pub u32 packed_u16_side_effect_k(u32[] arr, usize i)
requires arr.len >= 1 && i == 0
modifies arr
{
    return (arr[i] >> ((replace_word(arr) & 1u32) << 4u32)) & 65535u32;
}

pub u32 packed_u16_builtin_mutated_base(const u32[] arr, u32 k_in, u32 b, u32 x, u32 y)
requires arr.len >= 64 && b <= 16
{
    const u32 k = k_in & 15u32;
    const usize slot = usize(b) + usize((k >> 1u32) & 7u32);
    const u32 lo = mul_wide_u32(x, y, b);
    const u32 half = (arr[slot] >> ((k & 1u32) << 4u32)) & 65535u32;
    return half ^ lo;
}

type V4Alias = u32x4;
pub u32x4 vshuffle_vector_alias_conv(u32x4 a, u32x4 b)
{
    return vshuffle(a, V4Alias(b), 7, 0, 1, 2);
}

bool bump_cap(out usize cap)
modifies cap
{
    cap = 1024;
    return true;
}

pub void impure_clamp_cond(u8[] dst)
requires dst.len >= 64
modifies dst
{
    usize cap = 16;
    usize lim = dst.len;
    if (lim > cap && bump_cap(cap)) {
        lim = cap;
    }
    usize cur = 0;
    while (cur < lim && cur < dst.len)
    invariant cur <= dst.len
    decreases dst.len - cur
    {
        dst[cur] = 0u8;
        cur += 1;
    }
}

pub void impure_literal_clamp_cond(u8[] dst)
requires dst.len >= 64
modifies dst
{
    usize sink = 0;
    usize lim = dst.len;
    if (lim > 32 && bump_cap(sink)) {
        lim = 32;
    }
    usize cur = 0;
    while (cur < lim && cur < dst.len)
    invariant cur <= dst.len
    decreases dst.len - cur
    {
        dst[cur] = 0u8;
        cur += 1;
    }
}

pub u64 d10_builtin_mutated_lim(u8[] dst, u64 x, u64 y)
requires dst.len >= 64
modifies dst
{
    u64 lim = dst.len;
    const u64 lo = mul_wide_u64(x, y, lim);
    usize cur = 0;
    while (cur < lim && cur < dst.len)
    invariant cur <= dst.len
    decreases dst.len - cur
    {
        dst[cur] = 0u8;
        cur += 1;
    }
    return lo;
}

void transitively_touches_extern()
{
    unsafe {
        ext_mutate();
    }
}

u64 reader_calls_extern(const BigCfg c)
{
    transitively_touches_extern();
    return c.a;
}

pub u64 caller_passes_param_to_mutating_callee(const BigCfg c)
{
    return reader_calls_extern(c);
}

inline void copy_with_vec_splat(u8[] dst, usize out0, usize dist, usize n)
requires dst.len <= 1048576 && out0 <= dst.len && dist >= 1 && dist <= out0 && n >= 1 && n <= 256 && out0 + n + 16 <= dst.len
modifies dst
{
    const usize match_start = out0 - dist;
    assert match_start + 16 <= dst.len;
    assert out0 + 16 <= dst.len;
    if (dist == 1) {
        const u8x16 v = u8x16(dst[match_start]);
        vstore(dst, out0, v);
    } else {
        vstore(dst, out0, vload(u8x16, dst, match_start));
    }
}

pub usize caller_uses_copy_with_vec_splat(u8[] dst, usize n)
requires dst.len >= 64 && dst.len <= 1048576 && n <= dst.len - 32
modifies dst
{
    dst[0] = 7u8;
    usize cur = 1;
    while (cur < n)
    invariant cur >= 1 && cur <= dst.len
    decreases dst.len - cur
    {
        copy_with_vec_splat(dst, cur, 1, 1);
        cur += 1;
    }
    return cur;
}
)rhn";
			ParseResult np = Parser(neg_src).ParseModule();
			ASSERT_FALSE(HasErrors(np.diagnostics));
			SemanticModel ns = TypeChecker().Check(*np.module);
			ASSERT_FALSE(HasErrors(ns.diagnostics)) << ns.diagnostics.front().message;
			Prover().Prove(*np.module, ns);
			ASSERT_TRUE(ns.proof_complete);
			LLVMCodegenResult nr = LLVMCodeGenerator().Generate(*np.module, ns, v3);
			ASSERT_FALSE(HasErrors(nr.diagnostics)) << nr.diagnostics.front().detail;

			auto fn_ir_slice = [&](const std::string& sig_substr) -> std::string
			{
				const auto pos = nr.llvm_ir.find(sig_substr);
				if (pos == std::string::npos)
					return {};
				const auto end = nr.llvm_ir.find("\n}\n", pos);
				return end == std::string::npos ? nr.llvm_ir.substr(pos)
				                                : nr.llvm_ir.substr(pos, end - pos + 3);
			};

			// (a) `mutate_holder` takes `out ViewHolder` (contains slice) -> NO `noalias` on `%h`.
			const auto mh_pos = nr.llvm_ir.find("__rhn_3reg9wave2_neg__mutate_holder(");
			ASSERT_NE(mh_pos, std::string::npos);
			const auto mh_end = nr.llvm_ir.find('\n', mh_pos);
			EXPECT_EQ(nr.llvm_ir.substr(mh_pos, mh_end - mh_pos).find("noalias"),
			          std::string::npos)
				<< nr.llvm_ir.substr(mh_pos, mh_end - mh_pos);
			// (b) `alias_helper` called with overlapping local slice views -> NO `noalias`.
			const auto ah_pos = nr.llvm_ir.find("define internal void @alias_helper(");
			ASSERT_NE(ah_pos, std::string::npos);
			const auto ah_end = nr.llvm_ir.find('\n', ah_pos);
			EXPECT_EQ(nr.llvm_ir.substr(ah_pos, ah_end - ah_pos).find("noalias"),
			          std::string::npos)
				<< nr.llvm_ir.substr(ah_pos, ah_end - ah_pos);
			// (c) `export_cfg_out` takes `const BigCfg*` + `out u64` -> NO `noalias` on `%res`.
			const auto ec_pos = nr.llvm_ir.find("define void @export_cfg_out(");
			ASSERT_NE(ec_pos, std::string::npos);
			const auto ec_end = nr.llvm_ir.find('\n', ec_pos);
			EXPECT_EQ(nr.llvm_ir.substr(ec_pos, ec_end - ec_pos).find("noalias"),
			          std::string::npos)
				<< nr.llvm_ir.substr(ec_pos, ec_end - ec_pos);
			// (d) P0-4: `byval_view_helper` takes by-value `ViewHolder` -> NO `noalias` or `captures(none)`.
			const auto bv_pos = nr.llvm_ir.find("define internal void @byval_view_helper(");
			ASSERT_NE(bv_pos, std::string::npos);
			const auto bv_end = nr.llvm_ir.find('\n', bv_pos);
			EXPECT_EQ(nr.llvm_ir.substr(bv_pos, bv_end - bv_pos).find("noalias"),
			          std::string::npos)
				<< nr.llvm_ir.substr(bv_pos, bv_end - bv_pos);
			EXPECT_EQ(nr.llvm_ir.substr(bv_pos, bv_end - bv_pos).find("captures(none)"),
			          std::string::npos)
				<< nr.llvm_ir.substr(bv_pos, bv_end - bv_pos);
			// (e) P0-1: wrapping paired u32 load/store MUST NOT fuse.
			const std::string wpl = fn_ir_slice("__rhn_3reg9wave2_neg__wrapping_pair_load(");
			ASSERT_FALSE(wpl.empty());
			EXPECT_EQ(wpl.find("u32pair.ld.ptr"), std::string::npos) << wpl;
			const std::string wps = fn_ir_slice("__rhn_3reg9wave2_neg__wrapping_pair_store(");
			ASSERT_FALSE(wps.empty());
			EXPECT_EQ(wps.find("u32pair.st.ptr"), std::string::npos) << wps;
			// (f) P0-2 / P0-3: mutated base MUST NOT emit `packed16.base`; wrapping MUST NOT emit `packed16.ptr`.
			const std::string pmb = fn_ir_slice("__rhn_3reg9wave2_neg__packed_u16_mutated_base(");
			ASSERT_FALSE(pmb.empty());
			EXPECT_EQ(pmb.find("packed16.base"), std::string::npos) << pmb;
			const std::string pwr = fn_ir_slice("__rhn_3reg9wave2_neg__packed_u16_wrapping(");
			ASSERT_FALSE(pwr.empty());
			EXPECT_EQ(pwr.find("packed16.ptr"), std::string::npos) << pwr;
			// (g) P0-5: `for` IV `i` MUST NOT become `%i.dp`; missing invariant MUST NOT emit `icmp ult ptr`.
			const std::string fiv = fn_ir_slice("__rhn_3reg9wave2_neg__for_iv_with_nested_while(");
			ASSERT_FALSE(fiv.empty());
			EXPECT_EQ(fiv.find("%i.dp"), std::string::npos) << fiv;
			const std::string wmi = fn_ir_slice("__rhn_3reg9wave2_neg__while_missing_invariant(");
			ASSERT_FALSE(wmi.empty());
			EXPECT_EQ(wmi.find("icmp ult ptr %idxcur.dp"), std::string::npos) << wmi;
			EXPECT_EQ(wmi.find("icmp ule ptr %idxcur.dp"), std::string::npos) << wmi;
			// (h) P0-6: transitive extern callee MUST snapshot-copy `const BigCfg` param before call.
			const std::string cpm =
				fn_ir_slice("__rhn_3reg9wave2_neg__caller_passes_param_to_mutating_callee(");
			ASSERT_FALSE(cpm.empty());
			EXPECT_NE(cpm.find("const.struct.arg"), std::string::npos) << cpm;
			// (i) Packed u16 with side-effecting `k` MUST NOT emit `packed16.ptr` (preserves eval order).
			const std::string pse = fn_ir_slice("__rhn_3reg9wave2_neg__packed_u16_side_effect_k(");
			ASSERT_FALSE(pse.empty());
			EXPECT_EQ(pse.find("packed16.ptr"), std::string::npos) << pse;
			// (j) Packed u16 with `mul_wide_u32` mutating param `b` MUST NOT emit `packed16.base`.
			const std::string pbm =
				fn_ir_slice("__rhn_3reg9wave2_neg__packed_u16_builtin_mutated_base(");
			ASSERT_FALSE(pbm.empty());
			EXPECT_EQ(pbm.find("packed16.base"), std::string::npos) << pbm;
			// (k) `vshuffle(a, V4Alias(b), ...)` vector-alias conversion MUST NOT emit `vshuffle.ins`.
			const std::string vac = fn_ir_slice("__rhn_3reg9wave2_neg__vshuffle_vector_alias_conv(");
			ASSERT_FALSE(vac.empty());
			EXPECT_EQ(vac.find("vshuffle.ins"), std::string::npos) << vac;
			EXPECT_NE(vac.find("shufflevector <4 x i32>"), std::string::npos) << vac;
			// (l) Impure clamp conditions and builtin-mutated limits MUST NOT emit `%idxcur.lim`.
			const std::string icc = fn_ir_slice("__rhn_3reg9wave2_neg__impure_clamp_cond(");
			ASSERT_FALSE(icc.empty());
			EXPECT_EQ(icc.find("%idxcur.lim"), std::string::npos) << icc;
			const std::string ilc = fn_ir_slice("__rhn_3reg9wave2_neg__impure_literal_clamp_cond(");
			ASSERT_FALSE(ilc.empty());
			EXPECT_EQ(ilc.find("%idxcur.lim"), std::string::npos) << ilc;
			const std::string bml = fn_ir_slice("__rhn_3reg9wave2_neg__d10_builtin_mutated_lim(");
			ASSERT_FALSE(bml.empty());
			EXPECT_EQ(bml.find("%idxcur.lim"), std::string::npos) << bml;
			// (m) Pure vector splat `u8x16(dst[match_start])` MUST NOT disqualify `dst` from D10b
			// parameter-cursor promotion in `inline` helpers!
			const std::string cws = fn_ir_slice("define internal void @copy_with_vec_splat(");
			ASSERT_FALSE(cws.empty());
			EXPECT_NE(cws.find("%out0.dp = getelementptr i8"), std::string::npos) << cws;

			// 3. Negative gate: `bzhi32` MUST reject `secret` index operand!
			const std::string sec_bzhi = R"rhn(
module reg.wave2_sec_bzhi;
pub secret u32 bad_bzhi(u32 x, secret u32 idx) {
    return bzhi32(x, idx);
}
)rhn";
			ParseResult sp = Parser(sec_bzhi).ParseModule();
			ASSERT_FALSE(HasErrors(sp.diagnostics));
			SemanticModel ss = TypeChecker().Check(*sp.module);
			EXPECT_TRUE(HasErrors(ss.diagnostics));

			// 4. Negative gate: `extern` declarations and `unsafe` functions MUST NOT
			//    receive `noundef` on scalar parameters (while safe functions do).
			const std::string nd_neg_src = R"rhn(
module reg.wave2_noundef_neg;
extern u32 ext_scalar(u32 x);
export c unsafe u32 unsafe_scalar(u32 x) {
    return ext_scalar(x);
}
export c u32 safe_scalar(u32 x) {
    return x;
}
)rhn";
			ParseResult ndp = Parser(nd_neg_src).ParseModule();
			ASSERT_FALSE(HasErrors(ndp.diagnostics));
			SemanticModel nds = TypeChecker().Check(*ndp.module);
			ASSERT_FALSE(HasErrors(nds.diagnostics)) << nds.diagnostics.front().message;
			Prover().Prove(*ndp.module, nds);
			ASSERT_TRUE(nds.proof_complete);
			LLVMCodegenOptions nd_opts = v3;
			nd_opts.optimize           = false;
			LLVMCodegenResult ndr      = LLVMCodeGenerator().Generate(*ndp.module, nds, nd_opts);
			ASSERT_FALSE(HasErrors(ndr.diagnostics)) << ndr.diagnostics.front().detail;
			auto decl_line = [&](const std::string& needle) -> std::string
			{
				const auto p = ndr.llvm_ir.find(needle);
				if (p == std::string::npos)
					return {};
				const auto e = ndr.llvm_ir.find('\n', p);
				return e == std::string::npos ? ndr.llvm_ir.substr(p) : ndr.llvm_ir.substr(p, e - p);
			};
			const std::string ext_ln  = decl_line("declare i32 @ext_scalar(");
			const std::string uns_ln  = decl_line("define i32 @unsafe_scalar(");
			const std::string safe_ln = decl_line("define i32 @safe_scalar(");
			ASSERT_FALSE(ext_ln.empty()) << ndr.llvm_ir;
			ASSERT_FALSE(uns_ln.empty()) << ndr.llvm_ir;
			ASSERT_FALSE(safe_ln.empty()) << ndr.llvm_ir;
			EXPECT_EQ(ext_ln.find("noundef"), std::string::npos) << ext_ln;
			EXPECT_EQ(uns_ln.find("noundef"), std::string::npos) << uns_ln;
			EXPECT_NE(safe_ln.find("i32 noundef %x"), std::string::npos) << safe_ln;
	}
}  // namespace
