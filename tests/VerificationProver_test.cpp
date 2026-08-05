#include "Parser.h"
#include "Semantics.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>

#include <string>
#include <utility>

namespace
{
	using namespace Rhenium;

	struct ProvedSource
	{
		std::string             source;
		ParseResult             parsed;
		SemanticModel           semantics;
		VerificationBuildResult verification;
		VerificationProofResult proof;
	};

	ProvedSource Prove(std::string source)
	{
		ProvedSource result;
		result.source = std::move(source);
		result.parsed = Parser(result.source).ParseModule();
		if (!result.parsed.module || HasErrors(result.parsed.diagnostics))
			return result;
		result.semantics = TypeChecker().Check(*result.parsed.module);
		if (HasErrors(result.semantics.diagnostics))
			return result;
		result.verification = BuildVerificationIR(*result.parsed.module, result.semantics);
		if (!HasErrors(result.verification.diagnostics))
			result.proof = ProveVerificationIR(result.verification.module);
		return result;
	}

	bool HasProofMessage(const VerificationProofResult& proof, const std::string& text)
	{
		for (const Diagnostic& diagnostic: proof.diagnostics)
			if (diagnostic.message.find(text) != std::string::npos)
				return true;
		return false;
	}

	TEST(RheniumVerificationProver, ProvesStraightLineRequiresAndBounds)
	{
		ProvedSource proved = Prove(R"rhn(
u8 select(const u8[] bytes, usize index)
requires index < bytes.len
{
    return bytes[index];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		ASSERT_TRUE(proved.verification.diagnostics.empty());
		EXPECT_TRUE(proved.proof.checked);
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
		EXPECT_EQ(proved.proof.unresolved_count, 0u);
	}

	TEST(RheniumVerificationProver, RejectsUnprovedCheckedOperations)
	{
		ProvedSource proved = Prove(R"rhn(
u8 unsafe(u8 value, u8 divisor, u8 shift) {
    var u8 sum = value + 1u8;
    var u8 quotient = sum / divisor;
    return quotient << shift;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.checked);
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "does not overflow"));
		EXPECT_TRUE(HasProofMessage(proved.proof, "divisor is nonzero"));
		EXPECT_TRUE(HasProofMessage(proved.proof, "shift count"));
	}

	TEST(RheniumVerificationProver, UsesTerminatingBranchesAsFacts)
	{
		ProvedSource proved = Prove(R"rhn(
u8 select(const u8[] bytes, usize index) {
    if (index >= bytes.len) { return 0u8; }
    return bytes[index];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
	}

	TEST(RheniumVerificationProver, KeepsWrappingArithmeticFreeOfFitObligations)
	{
		ProvedSource proved = Prove(R"rhn(
u8 hash(u8 value) {
    wrapping {
        value += 17u8;
        value *= 3u8;
    }
    return value;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
		for (const VerificationObligationOutcome& outcome: proved.proof.outcomes)
			EXPECT_NE(outcome.kind, VerificationObligationKind::ArithmeticFits);
	}

	TEST(RheniumVerificationProver, PropagatesSimpleHelperResultRelations)
	{
		ProvedSource proved = Prove(R"rhn(
u32 minimum(u32 left, u32 right) {
    if (left < right) { return left; }
    return right;
}

u32 choose(u32 count, u32 offset)
requires offset <= count
requires count < u32.max
{
    var u32 selected = minimum(offset, count - offset);
    return selected + 1u32;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
	}

	TEST(RheniumVerificationProver, CarriesLoopConditionFactsToCForIteration)
	{
		ProvedSource proved = Prove(R"rhn(
void clear(u8[] output) {
    for (var usize index = 0usize; index < output.len; index += 1usize) {
        output[index] = 0u8;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
	}

	TEST(RheniumVerificationProver, ReusesOneDeclarationSummaryAcrossManyCalls)
	{
		constexpr std::size_t CallCount = 512;
		std::string source = R"rhn(
u8 identity(u8 value) { return value; }
u8 many_calls(u8 value) {
    var u8 result = value;
)rhn";
		for (std::size_t call = 0; call < CallCount; ++call)
			source += "    result = identity(result);\n";
		source += R"rhn(
    return result;
}
)rhn";

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		ASSERT_TRUE(proved.verification.diagnostics.empty());
		EXPECT_TRUE(proved.proof.complete);
		EXPECT_EQ(proved.proof.statistics.function_summaries_computed, 2u);
		EXPECT_LE(proved.proof.statistics.block_transfers, 8u);
		EXPECT_LE(proved.proof.statistics.call_transfers, CallCount * 3u);
		EXPECT_EQ(proved.proof.statistics.fixed_point_budget_exhaustions, 0u);
	}
}  // namespace
