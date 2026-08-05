#include "LLVMCodeGenerator.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumLLVMCodeGenerator, EmitsVerifiedIRWithRealAugmentedAssignment)
	{
		const std::string source = R"rhn(
i32 main() {
    var i32 value = 1i32;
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("define i32 @main"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("add nsw i32"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("OpCode"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, RestoresNoWrapFlagsAfterALexicalWrappingBlock)
	{
		const std::string source = R"rhn(
u8 three() {
    var u8 value = 1u8;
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("@sum = internal constant i16 260"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@negative = internal constant i8 -1"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("@truth = internal constant i1 true"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, LowersSlicesAsPointerLengthArguments)
	{
		const std::string source = R"rhn(
u8 first(noalias const u8[] input)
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(
			generated.llvm_ir.find("define i8 @first(ptr noalias readonly"),
			std::string::npos
		);
		EXPECT_NE(generated.llvm_ir.find("i64 %input.len"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("icmp"), std::string::npos)
			<< "requires clauses are proof facts, not runtime checks";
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("sext i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("sdiv i9"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("trunc i9"), std::string::npos);
	}

	TEST(RheniumLLVMCodeGenerator, ZeroExtendsNarrowUnsignedIndexesForGep)
	{
		const std::string source = R"rhn(
i32 select(u8 index) {
    var u8[256] data;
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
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

		LLVMCodegenResult generated = LLVMCodeGenerator().Generate(*parsed.module, semantics, {});
		ASSERT_FALSE(HasErrors(generated.diagnostics));
		EXPECT_NE(generated.llvm_ir.find("zext i8"), std::string::npos);
		EXPECT_NE(generated.llvm_ir.find("shl i32"), std::string::npos);
		EXPECT_EQ(generated.llvm_ir.find("shl nuw i32"), std::string::npos);
	}
}  // namespace
