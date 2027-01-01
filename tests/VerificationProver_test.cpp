#include "ModuleInterface.h"
#include "Parser.h"
#include "ProofKernel.h"
#include "Semantics.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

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

	const Diagnostic* FindProofMessage(
		const VerificationProofResult& proof,
		const std::string&             text
	)
	{
		for (const Diagnostic& diagnostic: proof.diagnostics)
			if (diagnostic.message == text)
				return &diagnostic;
		return nullptr;
	}

	std::string ProofMessages(const ProvedSource& proved)
	{
		std::string result;
		for (const Diagnostic& diagnostic: proved.proof.diagnostics)
			result += FormatDiagnostic(diagnostic, "test.rhn", proved.source) + "\n";
		return result;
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

	TEST(RheniumVerificationProver, ChecksShortCircuitContractsAtCalls)
	{
		const std::string declaration = R"rhn(
void accept_date(u32 year, u8 month, u8 day)
requires month != 2u8 || day <= 28u8 || day == 29u8 &&
    (year % 400u32 == 0u32 || year % 4u32 == 0u32 && year % 100u32 != 0u32)
{
}
)rhn";
		ProvedSource accepted = Prove(
			declaration + "void caller() { accept_date(2024u32, 2u8, 29u8); }\n"
		);
		ASSERT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.proof.supported);
		EXPECT_TRUE(accepted.proof.complete) << DumpVerificationIR(accepted.verification.module);

		ProvedSource rejected = Prove(
			declaration + "void caller() { accept_date(2023u32, 2u8, 29u8); }\n"
		);
		ASSERT_FALSE(HasErrors(rejected.semantics.diagnostics));
		EXPECT_TRUE(rejected.proof.supported);
		EXPECT_FALSE(rejected.proof.complete);
		EXPECT_TRUE(HasProofMessage(rejected.proof, "cannot establish contract"));
	}

	TEST(RheniumVerificationProver, SpecializesGuardedPureTotalHelpersAtCalls)
	{
		const std::string declarations = R"rhn(
bool is_leap_year(u32 year) {
    return year % 400u32 == 0u32 ||
           year % 4u32 == 0u32 && year % 100u32 != 0u32;
}

u8 days_in_month(u32 year, u8 month)
requires month >= 1u8
requires month <= 12u8
{
    if (month == 2u8) {
        return is_leap_year(year) ? 29u8 : 28u8;
    }
    if (month == 4u8 || month == 6u8 || month == 9u8 || month == 11u8) {
        return 30u8;
    }
    return 31u8;
}

void accept_date(u32 year, u8 month, u8 day)
requires month >= 1u8
requires month <= 12u8
requires day >= 1u8
requires day <= days_in_month(year, month)
{
}
)rhn";

		ProvedSource accepted = Prove(
			declarations + "void caller() { accept_date(2024u32, 2u8, 29u8); }\n"
		);
		ASSERT_FALSE(HasErrors(accepted.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.proof.supported);
		EXPECT_TRUE(accepted.proof.complete) << DumpVerificationIR(accepted.verification.module);
		EXPECT_GT(accepted.proof.statistics.guarded_summaries_computed, 0u);
		EXPECT_GE(accepted.proof.statistics.guarded_summary_cases, 4u)
			<< "fallbacks=" << accepted.proof.statistics.guarded_summary_budget_fallbacks;

		ProvedSource rejected = Prove(
			declarations + "void caller() { accept_date(2023u32, 2u8, 29u8); }\n"
		);
		ASSERT_FALSE(HasErrors(rejected.semantics.diagnostics));
		EXPECT_TRUE(rejected.proof.supported);
		EXPECT_FALSE(rejected.proof.complete);
		EXPECT_TRUE(HasProofMessage(rejected.proof, "cannot establish contract"));
	}

	TEST(RheniumVerificationProver, PreservesGuardedCallResultsAcrossAssignmentsAndIfs)
	{
		ProvedSource proved = Prove(R"rhn(
u8 boundary(bool lower) {
    if (lower) { return 254u8; }
    return 255u8;
}

u8 increment_lower(bool lower) {
    const u8 selected = boundary(lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete)
			<< ProofMessages(proved) << DumpVerificationIR(proved.verification.module);
		EXPECT_EQ(proved.proof.statistics.guarded_summaries_computed, 1u);
		EXPECT_EQ(proved.proof.statistics.guarded_summary_cases, 2u)
			<< "fallbacks=" << proved.proof.statistics.guarded_summary_budget_fallbacks;

		ProvedSource rejected = Prove(R"rhn(
u8 boundary(bool lower) {
    if (lower) { return 254u8; }
    return 255u8;
}

u8 mismatched_branch(bool lower) {
    const u8 selected = boundary(!lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(rejected.semantics.diagnostics));
		EXPECT_FALSE(rejected.proof.complete);
		EXPECT_TRUE(HasProofMessage(rejected.proof, "does not overflow"));
	}

	TEST(RheniumVerificationProver, RejectsOutWritesLoopsAllocationAndRecursion)
	{
		ProvedSource out_write = Prove(R"rhn(
u8 with_write(bool lower, out u8 observed) {
    if (lower) {
        observed = 1u8;
        return 254u8;
    }
    observed = 2u8;
    return 255u8;
}

u8 use_write(bool lower) {
    u8 observed = 0u8;
    const u8 selected = with_write(lower, observed);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(out_write.semantics.diagnostics));
		EXPECT_FALSE(out_write.proof.complete);
		EXPECT_TRUE(HasProofMessage(out_write.proof, "does not overflow"));

		ProvedSource loop = Prove(R"rhn(
u8 with_loop(bool lower) {
    while (lower) { return 254u8; }
    return 255u8;
}

u8 use_loop(bool lower) {
    const u8 selected = with_loop(lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(loop.semantics.diagnostics));
		EXPECT_FALSE(loop.proof.complete);
		EXPECT_TRUE(HasProofMessage(loop.proof, "does not overflow"));

		ProvedSource allocation = Prove(R"rhn(
u8 with_allocation(bool lower, u8 count) {
    u8[count] scratch;
    if (lower) { return 254u8; }
    return 255u8;
}

u8 use_allocation(bool lower) {
    const u8 selected = with_allocation(lower, 1u8);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(allocation.semantics.diagnostics));
		EXPECT_FALSE(allocation.proof.complete);
		EXPECT_TRUE(HasProofMessage(allocation.proof, "does not overflow"));

		ProvedSource recursion = Prove(R"rhn(
u8 recursive_choice(bool lower) {
    if (lower) { return 254u8; }
    return recursive_choice(true);
}

u8 use_recursion(bool lower) {
    const u8 selected = recursive_choice(lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(recursion.semantics.diagnostics));
		EXPECT_FALSE(recursion.proof.complete);
		EXPECT_TRUE(HasProofMessage(recursion.proof, "does not overflow"));
	}

	TEST(RheniumVerificationProver, FallsBackWhenGuardedSummaryCaseBudgetIsExceeded)
	{
		ProvedSource proved = Prove(R"rhn(
u8 many_results(u8 selector) {
    if (selector == 0u8) { return 0u8; }
    if (selector == 1u8) { return 1u8; }
    if (selector == 2u8) { return 2u8; }
    if (selector == 3u8) { return 3u8; }
    if (selector == 4u8) { return 4u8; }
    if (selector == 5u8) { return 5u8; }
    if (selector == 6u8) { return 6u8; }
    if (selector == 7u8) { return 7u8; }
    if (selector == 8u8) { return 8u8; }
    return 255u8;
}

u8 use_many() {
    return many_results(0u8) + 1u8;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "does not overflow"));
		EXPECT_GT(proved.proof.statistics.guarded_summary_budget_fallbacks, 0u);
	}

	TEST(RheniumVerificationProver, FallsBackWhenGuardedSummaryCfgBudgetIsExceeded)
	{
		std::string source = R"rhn(
u8 large_cfg(bool lower, u8 selector) {
)rhn";
		for (std::size_t branch = 0; branch < 65; ++branch)
			source += "    if (selector == " + std::to_string(branch)
			       + "u8) { if (lower) { return 254u8; } return 255u8; }\n";
		source += R"rhn(
    if (lower) { return 254u8; }
    return 255u8;
}

u8 use_large_cfg(bool lower) {
    const u8 selected = large_cfg(lower, 0u8);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn";

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "does not overflow"));
		EXPECT_GT(proved.proof.statistics.guarded_summary_budget_fallbacks, 0u);
	}

	TEST(RheniumVerificationProver, FallsBackWhenGuardedSummaryTermBudgetIsExceeded)
	{
		std::string source = R"rhn(
u8 large_result(bool lower, u8 value) {
    if (lower) {
        return (value
)rhn";
		for (std::size_t term = 1; term <= 70; ++term)
			source += " ^ " + std::to_string(term) + "u8";
		source += R"rhn() & 127u8;
    }
    return 255u8;
}

u8 use_large_result(bool lower, u8 value) {
    const u8 selected = large_result(lower, value);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn";

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "does not overflow"));
		EXPECT_GT(proved.proof.statistics.guarded_summary_budget_fallbacks, 0u);
	}

	TEST(RheniumVerificationProver, RejectsGuardedSummariesForLocalStoresAndExternalCalls)
	{
		ProvedSource local_store = Prove(R"rhn(
u8 with_local_store(bool lower) {
    const u8 marker = 0u8;
    if (lower) { return 254u8; }
    return marker == 0u8 ? 255u8 : marker;
}

u8 use_local_store(bool lower) {
    const u8 selected = with_local_store(lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(local_store.semantics.diagnostics));
		EXPECT_FALSE(local_store.proof.complete);
		EXPECT_TRUE(HasProofMessage(local_store.proof, "does not overflow"));

		ProvedSource external_call = Prove(R"rhn(
extern u8 external_choice(bool lower);

u8 forwards_external(bool lower) {
    if (lower) { return 254u8; }
    return external_choice(lower);
}

u8 use_external(bool lower) {
    const u8 selected = forwards_external(lower);
    if (lower) { return selected + 1u8; }
    return selected;
}
)rhn");
		ASSERT_FALSE(HasErrors(external_call.semantics.diagnostics));
		EXPECT_FALSE(external_call.proof.complete);
		EXPECT_TRUE(HasProofMessage(external_call.proof, "does not overflow"));
	}

	TEST(RheniumVerificationProver, CachesOneGuardedSummaryAcrossManyCalls)
	{
		constexpr std::size_t CallCount = 64;
		std::string source = R"rhn(
u8 boundary(bool lower) {
    if (lower) { return 254u8; }
    return 255u8;
}

u8 many_guarded_calls() {
    u8 result = 0u8;
)rhn";
		for (std::size_t call = 0; call < CallCount; ++call)
			source += "    result = boundary(false);\n";
		source += R"rhn(
    return result;
}
)rhn";

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);
		EXPECT_EQ(proved.proof.statistics.function_summaries_computed, 2u);
		EXPECT_EQ(proved.proof.statistics.guarded_summaries_computed, 1u);
		EXPECT_EQ(proved.proof.statistics.guarded_summary_cases, 2u);
		EXPECT_EQ(proved.proof.statistics.guarded_summary_budget_fallbacks, 0u);
		EXPECT_GE(proved.proof.statistics.call_transfers, CallCount);
	}

	TEST(RheniumVerificationProver, UncertifiedReturnRangesDoNotPruneCallerBlocks)
	{
		ProvedSource proved = Prove(R"rhn(
u64 calendar_offset(u32 year, u8 month, u8 day)
requires year >= 1u32
requires month >= 1u8
requires month <= 12u8
{
    const u64 shifted_year = u64(year) + (month > 2u8 ? 4800u64 : 4799u64);
    const u64 shifted_month = month > 2u8 ? u64(month) - 3u64 : u64(month) + 9u64;
    const u64 era = shifted_year / 400u64;
    const u64 year_in_era = shifted_year % 400u64;
    const u64 century_in_era = year_in_era / 100u64;
    const u64 year_in_century = year_in_era % 100u64;
    const u64 days_before_year = era * 146097u64 + century_in_era * 36524u64 +
                                 year_in_century * 365u64 + year_in_century / 4u64;
    const u64 days_before_month = (153u64 * shifted_month + 2u64) / 5u64;
    return days_before_year - 32045u64 + days_before_month + u64(day);
}

void accept_positive(u8 value)
requires value > 0u8
{
}

void caller() {
    if (calendar_offset(1u32, 1u8, 1u8) != 1721426u64) {
        return;
    }
    accept_positive(0u8);
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "cannot establish contract"));
	}

	TEST(RheniumVerificationProver, RejectsUnprovedCheckedOperations)
	{
		ProvedSource proved = Prove(R"rhn(
u8 unchecked_arith(u8 value, u8 divisor, u8 shift) {
    u8 sum = value + 1u8;
    u8 quotient = sum / divisor;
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

	TEST(RheniumVerificationProver, DoesNotApplyIntegerSafetyObligationsToIeeeArithmetic)
	{
		ProvedSource proved = Prove(R"rhn(
float32 add(float32 left, float32 right) { return left + right; }
float64 divide(float64 left, float64 right) { return left / right; }
bool compare(float64 left, float64 right) { return left >= right; }
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		ASSERT_TRUE(proved.verification.diagnostics.empty());
		EXPECT_TRUE(proved.proof.checked);
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);
		EXPECT_EQ(proved.proof.unresolved_count, 0u);
		for (const VerificationObligationOutcome& outcome: proved.proof.outcomes)
		{
			EXPECT_NE(outcome.kind, VerificationObligationKind::ArithmeticFits);
			EXPECT_NE(outcome.kind, VerificationObligationKind::DivisorNonzero);
		}
	}

	TEST(RheniumVerificationProver, UsesFloatingElementSizeForAutomaticArraysAndBounds)
	{
		ProvedSource proved = Prove(R"rhn(
float32 first(usize count)
requires count > 0usize
requires count <= usize.max / 4usize
{
    float32[count] values;
    values[0usize] = 1.0;
    return values[0usize];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		ASSERT_TRUE(proved.verification.diagnostics.empty());
		EXPECT_TRUE(proved.proof.checked);
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);
		EXPECT_EQ(proved.proof.unresolved_count, 0u);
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
{
    u32 selected = minimum(offset, count - offset);
    return selected + 1u32;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
	}

	TEST(RheniumVerificationProver, BoundsArbitraryWidthIntegersFromContracts)
	{
		ProvedSource proved = Prove(R"rhn(
u65 increment(u65 value)
requires value <= 18446744073709551615u65
{
    return value + 1u65;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
	}

	TEST(RheniumVerificationProver, UsesKnownBitsToRejectImpossibleComparisons)
	{
		ProvedSource proved = Prove(R"rhn(
void impossible(u8 value) {
    if ((value | 0x80u8) < 0x80u8) {
        return;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "condition term is provably always false"));
	}

	TEST(RheniumVerificationProver, UsesKnownBitsToProveMaskedArrayIndexes)
	{
		ProvedSource proved = Prove(R"rhn(
u8 select_masked(u8 value) {
    u8[64] table;
    return table[value & 0x3fu8];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
	}

	TEST(RheniumVerificationProver, PropagatesOneSharedRangeForAutomaticArrayRegions)
	{
		ProvedSource proved = Prove(R"rhn(
u8 bounded(bool alternate, u8 index)
requires index < 4
{
    u8[4] values;
    values[0] = 7;
    if (alternate) {
        values[1] = 9;
    } else {
        values[2] = 8;
    }
    return values[index] + 246;
}

u8 runtime_zero(usize count)
requires count > 0
requires count <= usize.max / 4
{
    u32[count] values;
    return u8(values[0] + 255);
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);
		EXPECT_GT(proved.proof.statistics.region_range_updates, 0u);
	}

	TEST(RheniumVerificationProver, InvalidatesSharedArrayRangesAcrossWritingCalls)
	{
		ProvedSource proved = Prove(R"rhn(
void replace_first(u8[] values)
requires values.len > 0
{
    values[0] = 255;
}

u8 changed(u8 index)
requires index < 4
{
    u8[4] values;
    values[0] = 1;
    replace_first(values);
    return values[index] + 1;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "does not overflow"));
	}

	TEST(RheniumVerificationProver, EvaluatesPureSpecFunctionsAndFailsClosedOnBudgetOrMismatch)
	{
		const std::string spec_defs = R"rhn(
spec u64 sat_add(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures result <= cap
{
    if (a > cap - b) {
        return cap;
    }
    return a + b;
}

spec u64 choose_bounded(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures result <= cap
decreases n
{
    if (k == 0 || k == n) {
        return 1;
    }
    return sat_add(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        cap
    );
}

u32 require_fits(u32 n, u32 k)
requires k <= n
requires choose_bounded(n, k, u64(u32.max) + 1) <= u64(u32.max)
{
    return 0;
}
)rhn";

		ProvedSource accepted = Prove(spec_defs + R"rhn(
u32 ok_caller() {
    assert choose_bounded(10, 3, u64(u32.max) + 1) == 120;
    return require_fits(10, 3);
}
)rhn");
		ASSERT_FALSE(HasErrors(accepted.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.proof.supported);
		EXPECT_TRUE(accepted.proof.complete) << ProofMessages(accepted);

		ProvedSource overflow_rejected = Prove(spec_defs + R"rhn(
u32 bad_caller() {
    return require_fits(35, 17);
}
)rhn");
		ASSERT_FALSE(HasErrors(overflow_rejected.semantics.diagnostics));
		EXPECT_FALSE(overflow_rejected.proof.complete);
		EXPECT_TRUE(HasProofMessage(overflow_rejected.proof, "cannot establish contract"));

		ProvedSource domain_rejected = Prove(spec_defs + R"rhn(
u32 domain_caller() {
    return require_fits(2, 3);
}
)rhn");
		ASSERT_FALSE(HasErrors(domain_rejected.semantics.diagnostics));
		EXPECT_FALSE(domain_rejected.proof.complete);
		EXPECT_TRUE(HasProofMessage(domain_rejected.proof, "cannot establish contract"));

		// Step-budget fail-closed: deep concrete recursion beyond 65536 steps must not claim proof.
		ProvedSource budget_fail_closed = Prove(R"rhn(
spec u32 count_down(u32 n)
decreases n
{
    if (n == 0) {
        return 0;
    }
    return count_down(n - 1);
}

void deep_check() {
    assert count_down(100000) == 0;
}
)rhn");
		ASSERT_FALSE(HasErrors(budget_fail_closed.semantics.diagnostics));
		EXPECT_FALSE(budget_fail_closed.proof.complete);
		EXPECT_TRUE(HasProofMessage(budget_fail_closed.proof, "cannot establish `assert`"));
	}

	TEST(RheniumVerificationProver, ProvesInductiveLemmasWithSymbolicSpecUnfolding)
	{
		ProvedSource proved = Prove(R"rhn(
spec u64 sat_add(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures result <= cap
{
    if (a > cap - b) {
        return cap;
    }
    return a + b;
}

lemma sat_add_comm(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures sat_add(a, b, cap) == sat_add(b, a, cap)
{
    if (a > cap - b) {
        return;
    }
}

spec u64 choose_bounded(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures result <= cap
decreases n
{
    if (k == 0 || k == n) {
        return 1;
    }
    return sat_add(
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
    if (k == 0) {
        return;
    }
    if (k == n) {
        return;
    }
    choose_symmetry(n - 1, k - 1, cap);
    choose_symmetry(n - 1, k, cap);
    sat_add_comm(
        choose_bounded(n - 1, k - 1, cap),
        choose_bounded(n - 1, k, cap),
        cap
    );
}

void caller(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
{
    choose_symmetry(n, k, cap);
    assert choose_bounded(n, k, cap) == choose_bounded(n, n - k, cap);
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);

		// A lemma with a false postcondition must be rejected.
		ProvedSource bad_lemma = Prove(R"rhn(
spec u32 bump(u32 x)
requires x < u32.max
{
    return x + 1;
}

lemma wrong_lemma(u32 x)
requires x < u32.max
ensures bump(x) == x
{
}
)rhn");
		ASSERT_FALSE(HasErrors(bad_lemma.semantics.diagnostics));
		EXPECT_FALSE(bad_lemma.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_lemma.proof, "cannot establish `ensures`"));
	}

	TEST(RheniumVerificationProver, ProvesBoundedForallInvariantsAcrossArrayUpdates)
	{
		ProvedSource proved = Prove(R"rhn(
u32 fill_and_read(u32 n)
requires n > 0
requires n < 1000
ensures result == 7
{
    u32[n] buf;
    assert forall (u32 i in 0..n) buf[i] == 0;
    for (u32 i = 0; i < n; i += 1)
    invariant i <= n
    invariant forall (u32 j in 0..i) buf[j] == 7
    decreases n - i
    {
        buf[i] = 7;
    }
    assert forall (u32 j in 0..n) buf[j] == 7;
    return buf[n - 1];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);

		// Writing a wrong element must fail the forall invariant.
		ProvedSource broken = Prove(R"rhn(
void broken_fill(u32 n)
requires n > 0
requires n < 1000
{
    u32[n] buf;
    for (u32 i = 0; i < n; i += 1)
    invariant i <= n
    invariant forall (u32 j in 0..i) buf[j] == 7
    decreases n - i
    {
        buf[i] = 8;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(broken.semantics.diagnostics));
		EXPECT_FALSE(broken.proof.complete);
		EXPECT_TRUE(HasProofMessage(broken.proof, "cannot establish loop invariant"));
	}

	TEST(RheniumVerificationProver, ProvesUserLevelBinomialDpWithSpecLemmaAndForall)
	{
		ProvedSource proved = Prove(R"rhn(
spec u64 sat_add(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures result <= cap
{
    if (a > cap - b) {
        return cap;
    }
    return a + b;
}

spec u64 choose_bounded(u32 n, u32 k, u64 cap)
requires k <= n
requires cap >= 1
ensures result <= cap
decreases n
{
    if (k == 0 || k == n) {
        return 1;
    }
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

u32 n_choose_k(u32 n, u32 k)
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

u32 caller() {
    const u32 r = n_choose_k(10, 3);
    assert r == 120;
    return r;
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << ProofMessages(proved);
	}

	TEST(RheniumVerificationProver, PreservesCongruencesAcrossLoopRecurrences)
	{
		ProvedSource proved = Prove(R"rhn(
void touch_even_slots() {
    u8[1] slot;
    u8 index = 0u8;
    while (index < 20u8) {
        slot[index % 2u8] = 1u8;
        index += 2u8;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
		EXPECT_GT(proved.proof.statistics.narrowing_rounds, 0u);
	}

	TEST(RheniumVerificationProver, InfersScaledCursorRecurrencesAndRoundedCapacities)
	{
		ProvedSource proved = Prove(R"rhn(
usize encoded_capacity(usize count)
requires count <= 3usize * (usize.max / 4usize)
{
    return ((count + 2usize) / 3usize) * 4usize;
}

usize decoded_capacity(usize count) {
    return (count / 4usize) * 3usize;
}

void encode_shape(const u8[] source, u8[] destination)
requires source.len <= 3usize * (usize.max / 4usize)
requires destination.len >= encoded_capacity(source.len)
requires destination.len <= usize.max - 3usize
{
    usize source_position = 0usize;
    usize destination_position = 0usize;
    while (source_position < source.len && source_position + 2usize < source.len) {
        destination[destination_position + 3usize] = source[source_position + 2usize];
        source_position += 3usize;
        destination_position += 4usize;
    }
    if (source_position < source.len) {
        destination[destination_position + 3usize] = source[source_position];
    }
}

void decode_shape(const u8[] source, u8[] destination)
requires source.len <= usize.max - 3usize
requires destination.len >= decoded_capacity(source.len)
requires destination.len <= usize.max - 2usize
{
    if (source.len % 4usize != 0usize) { return; }
    usize source_position = 0usize;
    usize destination_position = 0usize;
    while (source_position < source.len) {
        destination[destination_position + 2usize] = source[source_position + 3usize];
        source_position += 4usize;
        destination_position += 3usize;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
		EXPECT_GT(proved.proof.statistics.narrowing_rounds, 0u);
	}

	TEST(RheniumVerificationProver, RejectsNonuniformCursorUpdates)
	{
		ProvedSource proved = Prove(R"rhn(
void uneven(bool short_step, const u8[] source, u8[] destination)
requires destination.len >= source.len
{
    usize source_position = 0usize;
    usize destination_position = 0usize;
    while (source_position + 1usize < source.len) {
        if (short_step) {
            destination_position += 1usize;
        } else {
            destination_position += 2usize;
        }
        destination[destination_position] = source[source_position];
        source_position += 2usize;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "index is in bounds"));
	}

	TEST(RheniumVerificationProver, CarriesLoopConditionFactsToCForIteration)
	{
		ProvedSource proved = Prove(R"rhn(
void clear(u8[] output) {
    for (usize index = 0usize; index < output.len; index += 1usize) {
        output[index] = 0u8;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
	}

	TEST(RheniumVerificationProver, InvalidatesFactsForOutParameterEffects)
	{
		ProvedSource proved = Prove(R"rhn(
void replace(out usize value) {
    value = 7usize;
}

u8 select(const u8[] values, usize index)
requires index < values.len
{
    usize position = index;
    replace(position);
    return values[position];
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_FALSE(proved.proof.complete);
		EXPECT_TRUE(HasProofMessage(proved.proof, "index is in bounds"));
	}

	TEST(RheniumVerificationProver, PropagatesFalseShortCircuitFactsPastATerminatingBranch)
	{
		ProvedSource proved = Prove(R"rhn(
u32 append_digit(u32 result, u32 digit)
requires digit <= 9u32
{
    const u32 limit = u32.max / 10u32;
    if (result >= limit) {
        if (result > limit || digit > u32.max % 10u32) {
            return 0u32;
        }
        return result * 10u32 + digit;
    }
    return 0u32;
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
    u8 result = value;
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
		EXPECT_LE(proved.proof.statistics.terms_interned, CallCount * 4u + 128u);
		EXPECT_LE(proved.proof.statistics.peak_fact_chunks, 64u);
		EXPECT_LE(proved.proof.statistics.fact_arena_pages, 6u);
	}

	TEST(RheniumVerificationProver, PreservesExactAugmentedAssignmentDiagnosticOrigins)
	{
		ProvedSource proved = Prove(R"rhn(
void unchecked_ops(u8 value, u8 divisor, u8 amount) {
    wrapping {
        value /= divisor;
        value %= divisor;
        value <<= amount;
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		const Diagnostic* division = FindProofMessage(
			proved.proof,
			"cannot establish that augmented-assignment divisor is nonzero"
		);
		ASSERT_NE(division, nullptr);
		const std::size_t first_assignment = proved.source.find("value /= divisor");
		const std::size_t first_divisor = proved.source.find("divisor", first_assignment);
		EXPECT_EQ(division->span.begin.offset, first_divisor);
		EXPECT_EQ(division->span.end.offset, first_divisor + std::string_view("divisor").size());

		const Diagnostic* shift = FindProofMessage(
			proved.proof,
			"cannot establish that augmented-assignment shift count is below the target width"
		);
		ASSERT_NE(shift, nullptr);
		const std::size_t shift_assignment = proved.source.find("value <<= amount");
		const std::size_t amount = proved.source.find("amount", shift_assignment);
		EXPECT_EQ(shift->span.begin.offset, amount);
		EXPECT_EQ(shift->span.end.offset, amount + std::string_view("amount").size());
	}

	TEST(RheniumVerificationProver, DistinguishesLoopInvariantEdgeDiagnostics)
	{
		auto expect_span = [](const ProvedSource& proved, const std::string& message, std::string_view text)
		{
			const Diagnostic* diagnostic = FindProofMessage(proved.proof, message);
			ASSERT_NE(diagnostic, nullptr);
			const std::size_t search_begin = text == "continue;"
			                               ? 0
			                               : proved.source.find("invariant ");
			const std::size_t begin = proved.source.find(text, search_begin);
			ASSERT_NE(begin, std::string::npos);
			EXPECT_EQ(diagnostic->span.begin.offset, begin);
			EXPECT_EQ(diagnostic->span.end.offset, begin + text.size());
		};

		ProvedSource entry = Prove(R"rhn(
void entry_failure(u8 index) {
    while (index < 2u8)
    invariant index < 2u8
    { return; }
}
)rhn");
		expect_span(
			entry,
			"cannot establish loop invariant before the first iteration",
			"index < 2u8"
		);

		ProvedSource back_edge = Prove(R"rhn(
void back_edge_failure() {
    u8 index = 0u8;
    while (index < 2u8)
    invariant index < 2u8
    { index = 2u8; }
}
)rhn");
		expect_span(
			back_edge,
			"cannot establish loop invariant on the back edge",
			"index < 2u8"
		);

		ProvedSource continue_edge = Prove(R"rhn(
void continue_failure(bool take_edge) {
    u8 index = 0u8;
    while (index < 2u8)
    invariant index < 2u8
    {
        if (take_edge) {
            index = 2u8;
            continue;
        }
        return;
    }
}
)rhn");
		expect_span(
			continue_edge,
			"cannot establish loop invariant on `continue` edge",
			"continue;"
		);
	}

	TEST(RheniumVerificationProver, MatchesExhaustiveTinyWidthArithmetic)
	{
		std::string       source;
		std::vector<bool> expected;
		std::size_t       function_index = 0;
		for (std::uint32_t width = 1; width <= 3; ++width)
		{
			const std::uint64_t maximum = (std::uint64_t{1} << width) - 1;
			const std::string type = "u" + std::to_string(width);
			for (std::uint64_t left_bound = 0; left_bound <= maximum; ++left_bound)
				for (std::uint64_t right_bound = 0; right_bound <= maximum; ++right_bound)
					for (const char operation: std::string("+-*"))
					{
						source += type + " tiny_" + std::to_string(function_index++) + "(" + type
						        + " left, " + type + " right)";
						if (left_bound < maximum)
							source += " requires left <= " + std::to_string(left_bound) + type;
						if (right_bound < maximum)
							source += " requires right <= " + std::to_string(right_bound) + type;
						source += " { return left ";
						source.push_back(operation);
						source += " right; }\n";

						bool fits = false;
						if (operation == '+')
							fits = left_bound <= maximum - right_bound;
						else if (operation == '-')
							fits = right_bound == 0;
						else
							fits = right_bound == 0 || left_bound <= maximum / right_bound;
						expected.push_back(fits);
					}
		}

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		std::vector<bool> actual;
		for (const VerificationObligationOutcome& outcome: proved.proof.outcomes)
			if (outcome.kind == VerificationObligationKind::ArithmeticFits)
				actual.push_back(outcome.proved);
		EXPECT_EQ(actual, expected);
		EXPECT_EQ(proved.proof.statistics.fixed_point_budget_exhaustions, 0u);
	}

	TEST(RheniumVerificationProver, ProvesSignedArithmeticDivisionsNegationsConversionsAndMatches)
	{
		ProvedSource proved = Prove(R"rhn(
i64 div_pos(i64 a, i64 b)
requires a >= 0
requires b > 0
{
    return a / b;
}

i64 div_pos_swapped(i64 a, i64 b)
requires 0 <= a
requires 0 < b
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

i32 neg_without_min(i32 a)
requires a != i32.min
{
    return -a;
}

i32 div_without_neg_one(i32 a, i32 b)
requires b != 0
requires b != -1
{
    return a / b;
}

i32 div_without_min(i32 a, i32 b)
requires a != -2147483648
requires b != 0
{
    return a / b;
}

u32 signed_to_unsigned(i32 a)
requires a >= 0
{
    return u32(a);
}

i8 narrow_signed(i32 a)
requires a >= -128
requires a <= 127
{
    return i8(a);
}

i32 bounded_signed_math(i32 a, i32 b)
requires a >= -100
requires a <= 100
requires b >= -50
requires b <= 50
{
    const i32 sum = a + b;
    const i32 diff = a - b;
    const i32 prod = a * b;
    return (sum + diff) + prod;
}

i32 signed_shift(i8 x)
requires x >= -16
requires x <= 15
{
    return i32(x << 3u8) + i32(x >> 2u8);
}

i32 abs_i8(i8 x) {
    match x {
        -128..=-1 => { return -i32(x); }
        0 => { return 0; }
        1..=127 => { return i32(x); }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete) << DumpVerificationIR(proved.verification.module);
	}

	TEST(RheniumVerificationProver, RejectsUnsafeSignedOverflowUnderflowDivisionAndConversions)
	{
		ProvedSource neg_min = Prove("i32 f(i32 a) { return -a; }");
		EXPECT_FALSE(neg_min.proof.complete);
		EXPECT_TRUE(HasProofMessage(neg_min.proof, "unary `-` does not overflow"));

		ProvedSource div_min = Prove("i32 f(i32 a, i32 b) requires b != 0 { return a / b; }");
		EXPECT_FALSE(div_min.proof.complete);
		EXPECT_TRUE(HasProofMessage(div_min.proof, "signed division does not overflow"));

		ProvedSource sub_overflow =
			Prove("i64 f(i64 a, i64 b) requires b <= a { return a - b; }");
		EXPECT_FALSE(sub_overflow.proof.complete);
		EXPECT_TRUE(HasProofMessage(sub_overflow.proof, "`-` does not overflow"));

		ProvedSource add_underflow =
			Prove("i32 f(i32 a, i32 b) requires a <= 0 requires b <= 0 { return a + b; }");
		EXPECT_FALSE(add_underflow.proof.complete);
		EXPECT_TRUE(HasProofMessage(add_underflow.proof, "`+` does not overflow"));

		ProvedSource neg_to_unsigned = Prove("u32 f(i32 a) { return u32(a); }");
		EXPECT_FALSE(neg_to_unsigned.proof.complete);
		EXPECT_TRUE(HasProofMessage(neg_to_unsigned.proof, "conversion to `u32` preserves"));

		ProvedSource narrow_oob =
			Prove("i8 f(i32 a) requires a >= -129 requires a <= 127 { return i8(a); }");
		EXPECT_FALSE(narrow_oob.proof.complete);
		EXPECT_TRUE(HasProofMessage(narrow_oob.proof, "conversion to `i8` preserves"));
	}

	TEST(RheniumVerificationProver, MatchesExhaustiveTinyWidthSignedArithmeticAndDivision)
	{
		std::string       source;
		std::vector<bool> expected_arith;
		std::vector<bool> expected_div;
		std::size_t       function_index = 0;

		// Exhaustively check i2 ([-2, 1]) and i3 ([-4, 3]) across all sub-intervals
		// [l_lo, l_hi] x [r_lo, r_hi] for +, -, *, unary -, and signed division.
		for (std::uint32_t width = 2; width <= 3; ++width)
		{
			const std::int64_t minimum = -(std::int64_t{1} << (width - 1));
			const std::int64_t maximum = (std::int64_t{1} << (width - 1)) - 1;
			const std::string  type    = "i" + std::to_string(width);

			for (std::int64_t lo = minimum; lo <= maximum; ++lo)
				for (std::int64_t hi = lo; hi <= maximum; ++hi)
				{
					source += type + " neg_" + std::to_string(function_index++) + "(" + type
					        + " x)";
					if (lo > minimum)
						source += " requires x >= " + std::to_string(lo) + type;
					if (hi < maximum)
						source += " requires x <= " + std::to_string(hi) + type;
					source += " { return -x; }\n";
					expected_arith.push_back(lo > minimum);
				}

			for (std::int64_t l_lo = minimum; l_lo <= maximum; ++l_lo)
				for (std::int64_t l_hi = l_lo; l_hi <= maximum; ++l_hi)
					for (std::int64_t r_lo = minimum; r_lo <= maximum; ++r_lo)
						for (std::int64_t r_hi = r_lo; r_hi <= maximum; ++r_hi)
						{
							// Restrict to binary ops on i2 (all 10x10 intervals) and
							// representative bounds on i3 so the test stays fast (<200 ms).
							if (width == 3 && ((l_lo != minimum && l_lo != 0 && l_lo != l_hi)
							                   || (r_lo != minimum && r_lo != 0 && r_lo != r_hi)))
								continue;
							auto emit_requires = [&](std::string& out)
							{
								if (l_lo > minimum)
									out += " requires a >= " + std::to_string(l_lo) + type;
								if (l_hi < maximum)
									out += " requires a <= " + std::to_string(l_hi) + type;
								if (r_lo > minimum)
									out += " requires b >= " + std::to_string(r_lo) + type;
								if (r_hi < maximum)
									out += " requires b <= " + std::to_string(r_hi) + type;
							};
							for (const char op: std::string("+-*"))
							{
								source += type + " bin_" + std::to_string(function_index++) + "("
								        + type + " a, " + type + " b)";
								emit_requires(source);
								source += " { return a ";
								source.push_back(op);
								source += " b; }\n";

								bool all_fit = true;
								for (std::int64_t a = l_lo; a <= l_hi && all_fit; ++a)
									for (std::int64_t b = r_lo; b <= r_hi && all_fit; ++b)
									{
										const std::int64_t r = op == '+' ? a + b
										                     : op == '-' ? a - b
										                                 : a * b;
										if (r < minimum || r > maximum)
											all_fit = false;
									}
								expected_arith.push_back(all_fit);
							}
							if (r_lo > 0 || r_hi < 0)
							{
								source += type + " div_" + std::to_string(function_index++) + "("
								        + type + " a, " + type + " b)";
								emit_requires(source);
								source += " { return a / b; }\n";
								const bool has_min_div_neg1 =
									(l_lo <= minimum && minimum <= l_hi)
									&& (r_lo <= -1 && -1 <= r_hi);
								expected_div.push_back(!has_min_div_neg1);
							}
						}
		}

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		std::vector<bool> actual_arith;
		std::vector<bool> actual_div;
		for (const VerificationObligationOutcome& outcome: proved.proof.outcomes)
		{
			if (outcome.kind == VerificationObligationKind::ArithmeticFits)
				actual_arith.push_back(outcome.proved);
			else if (outcome.kind == VerificationObligationKind::SignedDivisionFits)
				actual_div.push_back(outcome.proved);
		}
		EXPECT_EQ(actual_arith, expected_arith);
		EXPECT_EQ(actual_div, expected_div);
		EXPECT_EQ(proved.proof.statistics.fixed_point_budget_exhaustions, 0u);
	}

	TEST(RheniumVerificationProver, ProvesLongLocalAliasChainsInLinearTimeAndBoundedMemory)
	{
		constexpr std::size_t AliasCount = 512;
		std::string           source;
		source += "u32 arithmetic_aliases(u32 x) requires x <= 100 {\n";
		source += "    const u32 v0 = x;\n";
		for (std::size_t i = 1; i < AliasCount; ++i)
			source += "    const u32 v" + std::to_string(i) + " = v" + std::to_string(i - 1) + ";\n";
		source += "    return v" + std::to_string(AliasCount - 1) + " + 1;\n";
		source += "}\n\n";

		source += "u8 slice_aliases(const u8[] data, usize index) requires index < data.len {\n";
		source += "    const usize i0 = index;\n";
		for (std::size_t i = 1; i < AliasCount; ++i)
			source += "    const usize i" + std::to_string(i) + " = i" + std::to_string(i - 1)
			        + ";\n";
		source += "    return data[i" + std::to_string(AliasCount - 1) + "];\n";
		source += "}\n\n";

		source += "u32 mutate_after_alias(u32 x, bool take) requires x <= 100 {\n";
		source += "    const u32 a0 = x;\n";
		source += "    const u32 a1 = a0;\n";
		source += "    u32 joined = 5;\n";
		source += "    if (take) { joined = a1; }\n";
		source += "    x = 1000000;\n";
		source += "    return a1 + joined;\n";
		source += "}\n";

		ProvedSource proved = Prove(std::move(source));
		ASSERT_FALSE(HasErrors(proved.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(proved.semantics.diagnostics));
		ASSERT_TRUE(proved.verification.diagnostics.empty());
		EXPECT_TRUE(proved.proof.supported);
		EXPECT_TRUE(proved.proof.complete);
		EXPECT_EQ(proved.proof.statistics.fixed_point_budget_exhaustions, 0u);
		EXPECT_LE(proved.proof.statistics.peak_fact_chunks, 256u);
	}

	TEST(RheniumVerificationProver, ProvesStatementIncrementDecrementAndBitwisePrecedence)
	{
		ProvedSource ok = Prove(R"rhn(
u32 count_even(const u8[] data)
requires data.len <= usize(u32.max)
{
    u32 count = 0;
    for (usize i = 0; i < data.len; i++) {
        if (data[i] & 1 == 0 && count < u32.max) {
            count++;
        }
    }
    usize left = data.len;
    while (left > 0) {
        left--;
    }
    u8 byte = 255;
    wrapping {
        byte++;
    }
    return count;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource overflow = Prove("u8 bad(u8 x) { x++; return x; }");
		EXPECT_FALSE(overflow.proof.complete);
		EXPECT_TRUE(HasProofMessage(overflow.proof, "does not overflow"));
	}

	TEST(RheniumVerificationProver, ProvesStructFieldsCopiesContractsAndInvariants)
	{
		ProvedSource ok = Prove(R"rhn(
struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
    invariant day >= 1 && day <= 31;
}

struct Range {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
}

const Date k_epoch = { .year = 1970, .month = 1, .day = 1 };

u8 months_left(Date d) {
    return 12 - d.month;
}

u32 span(Range r) {
    return r.hi - r.lo;
}

u32 ordered_diff(Range r)
requires r.hi <= 100
{
    return r.hi - r.lo;
}

u64 use_structs(u8 m) {
    if (m < 1 || m > 12) {
        return 0;
    }
    Date d = { .year = 2026, .month = m, .day = 15 };
    Date copy = d;
    if (copy.month < 12) {
        copy.month++;
    }
    Range r = { .lo = 10, .hi = 50 };
    const u32 d1 = ordered_diff(r);
    const u32 d2 = ordered_diff(Range{ .lo = 5, .hi = 25 });
    return u64(months_left(copy)) + u64(span(r)) + u64(d1) + u64(d2);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_ctor = Prove(R"rhn(
struct Date { u8 month; invariant month >= 1 && month <= 12; }
Date bad() { return { .month = 13 }; }
)rhn");
		EXPECT_FALSE(bad_ctor.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_ctor.proof, "cannot establish struct invariant for `Date`"));

		ProvedSource bad_mutate = Prove(R"rhn(
struct Date { u8 month; invariant month >= 1 && month <= 12; }
Date bad(Date d, u8 next) {
    d.month = next;
    return d;
}
)rhn");
		EXPECT_FALSE(bad_mutate.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_mutate.proof, "cannot establish struct invariant for `Date`"));

		ProvedSource bad_global = Prove(R"rhn(
struct Date { u8 month; invariant month >= 1 && month <= 12; }
const Date k_bad = { .month = 0 };
)rhn");
		EXPECT_FALSE(bad_global.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_global.proof, "cannot establish struct invariant for `Date`"));

		ProvedSource bad_out_field = Prove(R"rhn(
struct Date { u8 month; invariant month >= 1 && month <= 12; }
void smash(out u8 x) { x = 0; }
Date bad(Date d) {
    smash(d.month);
    return d;
}
)rhn");
		EXPECT_FALSE(bad_out_field.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_out_field.proof, "cannot establish struct invariant for `Date`"));
	}

	TEST(RheniumVerificationProver, ProvesTaggedUnionPayloadsAndStructInvariantsAcrossMatch)
	{
		ProvedSource ok = Prove(R"rhn(
struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
    invariant day >= 1 && day <= 31;
}

union MaybeDate {
    void none;
    Date some;
}

union MaybeU32 {
    void none;
    u32 some;
}

u8 remaining_or_zero(MaybeDate m) {
    match m {
        .none => { return 0; }
        .some(d) => { return 12 - d.month; }
    }
}

u32 known_payload() {
    MaybeU32 v = MaybeU32.some(42);
    match v {
        .none => { return 0; }
        .some(n) => { return 100 - n; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_inv = Prove(R"rhn(
struct Date { u8 month; invariant month >= 1 && month <= 12; }
union MaybeDate { void none; Date some; }
MaybeDate bad() {
    return MaybeDate.some({ .month = 99 });
}
)rhn");
		EXPECT_FALSE(bad_inv.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_inv.proof, "cannot establish struct invariant for `Date`"));
	}

	TEST(RheniumVerificationProver, ProvesSubSliceBoundsDerivedLengthsAndLoopRebinding)
	{
		ProvedSource ok = Prove(R"rhn(
struct NonEmpty {
    const u8[] data;
    invariant data.len > 0;
}

u8 head_after_skip(const u8[] data, usize skip)
requires skip < data.len
{
    const u8[] tail = data[skip..data.len];
    NonEmpty ne = { .data = tail };
    return ne.data[0];
}

u8 first_of_window(const u8[] data, usize pos, usize len)
requires len > 0
requires pos <= data.len
requires len <= data.len - pos
{
    const u8[] win = data[pos..pos + len];
    return win[0];
}

u32 sum_tlv_first_bytes(const u8[] input) {
    const u8[] cur = input;
    u32 total = 0;
    while (cur.len >= 2) {
        const u8 n = cur[1];
        const usize need = 2 + usize(n);
        if (cur.len < need) {
            break;
        }
        const u8[] payload = cur[2..need];
        if (payload.len > 0) {
            const u32 first = u32(payload[0]);
            if (total <= u32.max - first) {
                total += first;
            }
        }
        cur = cur[need..cur.len];
    }
    return total;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_order = Prove(R"rhn(
const u8[] bad(const u8[] data, usize a, usize b)
requires a <= data.len
requires b <= data.len
{
    return data[b..a];
}
)rhn");
		EXPECT_FALSE(bad_order.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_order.proof, "cannot establish that this sub-slice range is in bounds")
		);

		ProvedSource bad_end = Prove(R"rhn(
const u8[] bad(const u8[] data, usize n) {
    return data[0..n];
}
)rhn");
		EXPECT_FALSE(bad_end.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_end.proof, "cannot establish that this sub-slice range is in bounds")
		);

		ProvedSource bad_empty = Prove(R"rhn(
u8 bad(const u8[] data, usize skip)
requires skip <= data.len
{
    const u8[] tail = data[skip..data.len];
    return tail[0];
}
)rhn");
		EXPECT_FALSE(bad_empty.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_empty.proof, "cannot establish that this index is in bounds"));
	}

	TEST(RheniumVerificationProver, ProvesObligationsInsideDeferredCleanupBodies)
	{
		ProvedSource ok = Prove(R"rhn(
consume struct Guard {
    u32 id;
    invariant id >= 1 && id <= 255;
}

void release(consume Guard g, u8[] log, usize slot)
requires slot < log.len
{
    log[slot] = u8(g.id - 1);
}

u32 scoped_cleanup(u8[] log, u32 id)
requires log.len >= 2
requires id >= 1 && id <= 200
{
    Guard g = { .id = id };
    defer release(g, log, 0);
    defer {
        log[1] = 42;
    }
    return g.id - 1;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_defer_oob = Prove(R"rhn(
void bad(u8[] log) {
    defer {
        log[0] = 1;
    }
}
)rhn");
		EXPECT_FALSE(bad_defer_oob.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_defer_oob.proof, "cannot establish that this index is in bounds")
		);
	}

	TEST(RheniumVerificationProver, ProvesEnsuresOldAssertAndOpaqueModularCalls)
	{
		ProvedSource ok = Prove(R"rhn(
u32 inc_mutating_param(u32 a)
requires a < u32.max
ensures result == a + 1
{
    a = a + 1;
    return a;
}

void bump(out u32 x)
requires x < u32.max
ensures x == old(x) + 1
{
    x = x + 1;
}

void bump_twice(out u32 x)
requires x <= u32.max - 2
ensures x == old(x) + 2
{
    bump(x);
    assert x == old(x) + 1;
    bump(x);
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

u8 find_or_zero(const u8[] arr, u8 target)
requires arr.len <= usize(isize.max)
{
    u32 x = 10;
    bump_twice(x);
    assert x == 12;
    const u32 y = inc_mutating_param(x);
    assert y == 13;

    const isize idx = binary_search(arr, target);
    if (idx >= 0) {
        const u8 found = arr[usize(idx)];
        assert found == target;
        return found;
    }
    return 0;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_ensures = Prove(R"rhn(
u32 broken_ensures(bool flag)
ensures result > 0
{
    if (flag) {
        return 1;
    }
    return 0;
}
)rhn");
		EXPECT_FALSE(bad_ensures.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_ensures.proof, "cannot establish `ensures` postcondition")
		);

		ProvedSource bad_assert = Prove(R"rhn(
void broken_assert(u32 x) {
    assert x > 0;
}
)rhn");
		EXPECT_FALSE(bad_assert.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_assert.proof, "cannot establish `assert` condition"));

		// Opacity check: when a callee declares `ensures`, callers may only rely on
		// the declared contract, not unstated details of the callee's body.
		ProvedSource opaque_check = Prove(R"rhn(
u32 returns_five()
ensures result >= 1
{
    return 5;
}

void caller() {
    const u32 v = returns_five();
    assert v >= 1;
    assert v == 5;
}
)rhn");
		EXPECT_FALSE(opaque_check.proof.complete);
		EXPECT_TRUE(HasProofMessage(opaque_check.proof, "cannot establish `assert` condition"));
	}

	TEST(RheniumVerificationProver, ProvesModifiesFramePreservationAndDecreasesTermination)
	{
		ProvedSource ok = Prove(R"rhn(
void touch_first(u8[] a, u8[] b)
requires a.len > 0
modifies a
{
    a[0] = 7;
}

void frame_preserves_unmodified_slice(noalias u8[] a, noalias u8[] b)
requires a.len > 0
requires b.len > 0
{
    const u8 before = b[0];
    touch_first(a, b);
    const u8 after = b[0];
    assert after == before;
}

u32 gcd(u32 a, u32 b)
decreases b
{
    if (b == 0) {
        return a;
    }
    return gcd(b, a % b);
}

usize count_loops(usize n, const u8[] buf)
requires n <= 1000
{
    usize i = 0;
    while (i < n)
    invariant i <= n
    decreases n - i
    {
        i = i + 1;
    }
    for (usize j = 0; j < n; j++)
    invariant j <= n
    decreases n - j
    {}
    const u8[] cur = buf;
    while (cur.len > 0)
    decreases cur.len
    {
        cur = cur[1..cur.len];
    }
    return i;
}

isize binary_search_terminating(const u8[] values, u8 needle)
requires values.len <= usize(isize.max)
ensures result >= -1
ensures result < isize(values.len)
ensures result < 0 || values[usize(result)] == needle
{
    usize low = 0;
    usize high = values.len;
    while (low < high)
    invariant low <= high && high <= values.len
    decreases high - low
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
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete) << DumpVerificationIR(ok.verification.module);

		ProvedSource bad_loop = Prove(R"rhn(
void stuck(usize n) {
    usize i = 0;
    while (i < n)
    invariant i <= n
    decreases n - i
    {}
}
)rhn");
		EXPECT_FALSE(bad_loop.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_loop.proof, "cannot establish that `decreases` measure strictly decreases")
		);

		ProvedSource bad_neg = Prove(R"rhn(
void neg(i32 x) {
    while (x > -5)
    decreases x
    {
        x = x - 1;
    }
}
)rhn");
		EXPECT_FALSE(bad_neg.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_neg.proof, "cannot establish that `decreases` measure is non-negative")
		);

		ProvedSource bad_rec = Prove(R"rhn(
u32 infinite_rec(u32 n)
decreases n
{
    if (n == 0) {
        return 0;
    }
    return infinite_rec(n);
}
)rhn");
		EXPECT_FALSE(bad_rec.proof.complete);
		EXPECT_TRUE(
			HasProofMessage(bad_rec.proof, "cannot establish that `decreases` measure strictly decreases")
		);
	}

	TEST(RheniumVerificationProver, VerifiesCrossModuleContractsSpecsLemmasWithoutReprovingImports)
	{
		const std::string provider_src = R"rhn(
module math.bounds;

pub struct Span {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
};

pub spec u32 doubled(u32 x)
requires x <= 1000
{
    return x + x;
}

pub lemma doubled_ge(u32 x)
requires x <= 1000
ensures doubled(x) >= x
{}

pub u32 clamp_pos(u32 x)
requires x > 0
ensures result >= 1
ensures result <= x
{
    return x;
}
)rhn";
		ParseResult       provider_parsed = Parser(provider_src).ParseModule();
		ASSERT_FALSE(HasErrors(provider_parsed.diagnostics));
		const InterfaceEmitResult emitted = SerializeModuleInterface(*provider_parsed.module, {});
		std::string               err;
		auto loaded_opt = DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
		ASSERT_TRUE(loaded_opt.has_value()) << err;
		auto loaded_bounds = std::make_shared<LoadedModuleInterface>(std::move(*loaded_opt));

		auto prove_with_import =
			[&](const std::string& consumer_src) -> ProvedSource
		{
			ProvedSource res;
			res.source = consumer_src;
			res.parsed = Parser(res.source).ParseModule();
			if (!res.parsed.module || HasErrors(res.parsed.diagnostics))
				return res;
			res.semantics = TypeChecker().Check(*res.parsed.module, {loaded_bounds});
			if (HasErrors(res.semantics.diagnostics))
				return res;
			res.verification = BuildVerificationIR(*res.parsed.module, res.semantics);
			if (!HasErrors(res.verification.diagnostics))
				res.proof = ProveVerificationIR(res.verification.module);
			return res;
		};

		// Valid consumer: uses imported struct invariants, pub spec, pub lemma, and pub function.
		ProvedSource ok = prove_with_import(R"rhn(
module app.ok;
import math.bounds;

u32 use_all(u32 n)
requires n > 0
requires n <= 500
ensures result >= 1
{
    const u32 c = bounds.clamp_pos(n);
    assert c >= 1 && c <= n;
    bounds.Span s = { .lo = c, .hi = n };
    assert s.lo <= s.hi;
    bounds.doubled_ge(n);
    assert bounds.doubled(n) >= n;
    return c;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.supported);
		for (const Diagnostic& d: ok.proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error)
				<< "line " << d.span.begin.line << ": " << d.message << " (" << d.detail << ")";
		EXPECT_TRUE(ok.proof.complete);
		// Imported functions must NOT be re-proved; only the 1 local function is analyzed.
		EXPECT_EQ(ok.proof.statistics.functions_analyzed, 1u);
		EXPECT_FALSE(ok.proof.outcomes.empty());

		// Violating imported function's `requires` fails at the call site.
		ProvedSource bad_req = prove_with_import(R"rhn(
module app.bad_req;
import math.bounds;

u32 bad() {
    return bounds.clamp_pos(0);
}
)rhn");
		EXPECT_FALSE(bad_req.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_req.proof, "cannot establish contract for call to"));

		// Violating imported struct's `invariant` fails on construction.
		ProvedSource bad_inv = prove_with_import(R"rhn(
module app.bad_inv;
import math.bounds;

bounds.Span bad() {
    return { .lo = 5, .hi = 2 };
}
)rhn");
		EXPECT_FALSE(bad_inv.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_inv.proof, "invariant"));

		// Cross-module opacity: caller cannot assume `clamp_pos(10) == 10` even though the
		// provider's runtime body was `return x;`, because `.rhi` excludes runtime bodies.
		ProvedSource opaque = prove_with_import(R"rhn(
module app.opaque;
import math.bounds;

void check_opacity() {
    const u32 r = bounds.clamp_pos(10);
    assert r >= 1 && r <= 10;
    assert r == 10;
}
)rhn");
		EXPECT_FALSE(opaque.proof.complete);
		EXPECT_TRUE(HasProofMessage(opaque.proof, "cannot establish `assert` condition"));
	}

	TEST(RheniumVerificationProver, ParallelVerificationMatchesSequentialDeterministically)
	{
		// Build a module with >8 independent functions, specs, lemmas, and both proved and
		// failing functions to verify exact deterministic ordering across threads.
		const std::string valid_source = R"rhn(
spec u32 twice(u32 x) requires x <= 1000 { return x + x; }
lemma twice_ge(u32 x) requires x <= 1000 ensures twice(x) >= x {}

u32 f0(u32 x) requires x <= 500 ensures result == x + 1 { return x + 1; }
u32 f1(u32 x) requires x <= 500 ensures result >= x { twice_ge(x); assert twice(x) >= x; return x; }
u32 f2(const u8[] a, usize i) requires i < a.len { return u32(a[i]); }
u32 f3(u32 a, u32 b) requires a <= 100 requires b <= 100 ensures result <= 200 { return a + b; }
u32 f4(u32 n) requires n <= 50 {
    u32 s = 0;
    for (u32 i = 0; i < n; i++)
    invariant i <= n
    invariant s <= i
    decreases n - i
    {
        s = i + 1;
    }
    return s;
}
u32 f5(u32 x) requires x <= 100 ensures result >= 1 { return f0(x); }
u32 f6(u32 x, u32 y) requires y > 0 { return x / y; }
u32 f7(i32 a, i32 b) requires a >= 0 requires b >= 0 requires b <= a { return u32(a - b); }
)rhn";
		ParseResult valid_p = Parser(valid_source).ParseModule();
		ASSERT_FALSE(HasErrors(valid_p.diagnostics));
		SemanticModel valid_s = TypeChecker().Check(*valid_p.module);
		ASSERT_FALSE(HasErrors(valid_s.diagnostics));
		VerificationBuildResult valid_ir = BuildVerificationIR(*valid_p.module, valid_s);
		ASSERT_FALSE(HasErrors(valid_ir.diagnostics));

		const VerificationProofResult seq = ProveVerificationIR(valid_ir.module, 1);
		const VerificationProofResult par = ProveVerificationIR(valid_ir.module, 4);
		EXPECT_TRUE(seq.complete);
		EXPECT_TRUE(par.complete);
		EXPECT_EQ(seq.statistics.worker_threads_used, 1u);
		EXPECT_EQ(par.statistics.worker_threads_used, 4u);
		EXPECT_EQ(par.statistics.functions_analyzed, seq.statistics.functions_analyzed);
		ASSERT_EQ(par.outcomes.size(), seq.outcomes.size());
		for (std::size_t i = 0; i < seq.outcomes.size(); ++i)
		{
			EXPECT_EQ(par.outcomes[i].kind, seq.outcomes[i].kind);
			EXPECT_EQ(par.outcomes[i].span.begin.offset, seq.outcomes[i].span.begin.offset);
			EXPECT_EQ(par.outcomes[i].proved, seq.outcomes[i].proved);
		}
		EXPECT_TRUE(par.diagnostics.empty());

		// Module with multiple failing functions across 8 functions: diagnostics must match
		// sequential order identically across repeated parallel runs.
		const std::string mixed_source = R"rhn(
u8 bad0(const u8[] a, usize i) { return a[i]; }
u32 ok1(u32 x) requires x < 10 { return x + 1; }
u32 bad2(u32 a, u32 b) { return a / b; }
u32 ok3(u32 x) requires x < 10 { return x + 2; }
u32 bad4(u32 a, u32 b) { return a + b; }
u32 ok5(u32 x) requires x < 10 { return x + 3; }
u32 bad6(u32 x) ensures result > 0 { return x; }
u32 ok7(u32 x) requires x < 10 { return x + 4; }
)rhn";
		ParseResult mixed_p = Parser(mixed_source).ParseModule();
		ASSERT_FALSE(HasErrors(mixed_p.diagnostics));
		SemanticModel mixed_s = TypeChecker().Check(*mixed_p.module);
		ASSERT_FALSE(HasErrors(mixed_s.diagnostics));
		VerificationBuildResult mixed_ir = BuildVerificationIR(*mixed_p.module, mixed_s);
		ASSERT_FALSE(HasErrors(mixed_ir.diagnostics));

		const VerificationProofResult mixed_seq = ProveVerificationIR(mixed_ir.module, 1);
		ASSERT_FALSE(mixed_seq.complete);
		ASSERT_EQ(mixed_seq.diagnostics.size(), 4u);
		for (int trial = 0; trial < 4; ++trial)
		{
			const VerificationProofResult mixed_par = ProveVerificationIR(mixed_ir.module, 4);
			EXPECT_FALSE(mixed_par.complete);
			EXPECT_EQ(mixed_par.statistics.worker_threads_used, 4u);
			EXPECT_EQ(mixed_par.unresolved_count, mixed_seq.unresolved_count);
			ASSERT_EQ(mixed_par.diagnostics.size(), mixed_seq.diagnostics.size());
			for (std::size_t i = 0; i < mixed_seq.diagnostics.size(); ++i)
			{
				EXPECT_EQ(
					mixed_par.diagnostics[i].span.begin.offset,
					mixed_seq.diagnostics[i].span.begin.offset
				);
				EXPECT_EQ(mixed_par.diagnostics[i].message, mixed_seq.diagnostics[i].message);
			}
		}
	}

	TEST(RheniumVerificationProver, Tier2SmtProvesMultiVariableLinearObligationsAndReportsCounterexamples)
	{
		// 3-variable linear system + integer Branch-and-Bound rounding:
		// a + b <= 9, b + c <= 9, a + c <= 9 => 2*(a+b+c) <= 27 => integer a + b + c <= 13.
		const std::string linear_src = R"rhn(
u32 triangle_sum(u32 a, u32 b, u32 c)
requires a <= 9
requires b <= 9
requires c <= 9
requires a + b <= 9
requires b + c <= 9
requires a + c <= 9
ensures result <= 13
{
    return a + b + c;
}

u32 weighted_bound(u32 x, u32 y)
requires x <= 100
requires y <= 100
requires 2 * x + y <= 100
requires x >= 30
ensures result <= 40
{
    assert y <= 40;
    return y;
}
)rhn";
		ParseResult lp = Parser(linear_src).ParseModule();
		ASSERT_FALSE(HasErrors(lp.diagnostics));
		SemanticModel ls = TypeChecker().Check(*lp.module);
		ASSERT_FALSE(HasErrors(ls.diagnostics));
		VerificationBuildResult lir = BuildVerificationIR(*lp.module, ls);
		ASSERT_FALSE(HasErrors(lir.diagnostics));

		// With Tier-2 SMT disabled, Tier 1 alone cannot combine 3-variable weighted sums.
		ProofOptions no_smt;
		no_smt.smt.solver = "none";
		const VerificationProofResult tier1_only = ProveVerificationIR(lir.module, no_smt);
		EXPECT_FALSE(tier1_only.complete);
		EXPECT_EQ(tier1_only.statistics.smt_queries, 0u);

		// With default Tier-2 SMT + persistent VC cache: proves complete AND caches VCs!
		const std::string cache_path = "/tmp/rhenium_pass5c_test_cache.rvc";
		std::remove(cache_path.c_str());
		ProofOptions with_cache;
		with_cache.cache_path = cache_path;
		const VerificationProofResult run1 = ProveVerificationIR(lir.module, with_cache);
		EXPECT_TRUE(run1.complete);
		EXPECT_GT(run1.statistics.smt_queries, 0u);
		EXPECT_GT(run1.statistics.smt_proved, 0u);
		EXPECT_EQ(run1.statistics.smt_cache_hits, 0u);

		// Second run reloads persistent VC cache from disk and hits 100%!
		const VerificationProofResult run2 = ProveVerificationIR(lir.module, with_cache);
		EXPECT_TRUE(run2.complete);
		EXPECT_EQ(run2.statistics.smt_cache_hits, run2.statistics.smt_queries);
		EXPECT_GT(run2.statistics.smt_cache_hits, 0u);
		std::remove(cache_path.c_str());

		// Concrete verified counterexamples on real Rhenium obligations:
		auto find_ce = [](const Diagnostic& d, std::string_view key) -> std::string
		{
			for (const auto& [k, v]: d.counterexample)
				if (k == key)
					return v;
			return {};
		};

		// 1. Out-of-bounds slice index -> input.len = 0, index = 0.
		ProvedSource oob = Prove("u8 bad(const u8[] input, usize index) { return input[index]; }");
		ASSERT_FALSE(oob.proof.complete);
		ASSERT_EQ(oob.proof.diagnostics.size(), 1u);
		EXPECT_EQ(oob.proof.diagnostics[0].obligation, "index_in_bounds");
		EXPECT_EQ(find_ce(oob.proof.diagnostics[0], "input.len"), "0");
		EXPECT_EQ(find_ce(oob.proof.diagnostics[0], "index"), "0");
		EXPECT_NE(oob.proof.diagnostics[0].detail.find("counterexample:"), std::string::npos);
		EXPECT_FALSE(oob.proof.diagnostics[0].suggestion.empty());

		// 2. Signed i8 MIN / -1 division overflow -> a = -128, b = -1.
		ProvedSource sdiv =
			Prove("i8 bad_div(i8 a, i8 b) requires b != 0 { return a / b; }");
		ASSERT_FALSE(sdiv.proof.complete);
		ASSERT_EQ(sdiv.proof.diagnostics.size(), 1u);
		EXPECT_EQ(sdiv.proof.diagnostics[0].obligation, "signed_division_fits");
		EXPECT_EQ(find_ce(sdiv.proof.diagnostics[0], "a"), "-128");
		EXPECT_EQ(find_ce(sdiv.proof.diagnostics[0], "b"), "-1");

		// 3. Divisor zero -> b = 0.
		ProvedSource div0 = Prove("u32 bad_mod(u32 a, u32 b) { return a % b; }");
		ASSERT_FALSE(div0.proof.complete);
		ASSERT_EQ(div0.proof.diagnostics.size(), 1u);
		EXPECT_EQ(div0.proof.diagnostics[0].obligation, "divisor_nonzero");
		EXPECT_EQ(find_ce(div0.proof.diagnostics[0], "b"), "0");

		// 4. Tightness of Branch-and-Bound triangle sum: `ensures result <= 12` fails with
		// concrete verified counterexample a + b + c == 13!
		ProvedSource tight = Prove(R"rhn(
u32 too_tight(u32 a, u32 b, u32 c)
requires a <= 9
requires b <= 9
requires c <= 9
requires a + b <= 9
requires b + c <= 9
requires a + c <= 9
ensures result <= 12
{
    return a + b + c;
}
)rhn");
		ASSERT_FALSE(tight.proof.complete);
		ASSERT_EQ(tight.proof.diagnostics.size(), 1u);
		EXPECT_EQ(tight.proof.diagnostics[0].obligation, "ensures_clause");
		ASSERT_FALSE(tight.proof.diagnostics[0].counterexample.empty());
		const long long av = std::stoll(find_ce(tight.proof.diagnostics[0], "a"));
		const long long bv = std::stoll(find_ce(tight.proof.diagnostics[0], "b"));
		const long long cv = std::stoll(find_ce(tight.proof.diagnostics[0], "c"));
		EXPECT_LE(av + bv, 9);
		EXPECT_LE(bv + cv, 9);
		EXPECT_LE(av + cv, 9);
		EXPECT_EQ(av + bv + cv, 13);
	}

	TEST(RheniumVerificationProver, ProvesAndRejectsRefinementTypesWithCounterexamples)
	{
		// 1. Refinement types travel with values across parameters, returns, structs, and calls:
		// `Month` (`1..=12`), `SummerMonth` (nested refinement), `NonEmpty` (`len > 0`).
		ProvedSource ok = Prove(R"rhn(
type Month = u8 where 1..=12;
type SummerMonth = Month where 6..=8;
type NonEmpty = const u8[] where len > 0;

struct CalendarDay {
    Month month;
    u8 day;
    invariant day >= 1 && day <= 31;
}

const Month january = 1;

Month next_month(Month m) {
    if (m == 12) {
        return 1;
    }
    return m + 1;
}

u8 first_byte(NonEmpty data) {
    return data[0];
}

u8 use_all(SummerMonth s) {
    const u8[3] msg = b"abc";
    const u8 head = first_byte(msg);
    Month m = next_month(s);
    CalendarDay d = { .month = m, .day = 15 };
    const u8 zero_based = d.month - 1;
    const u8[12] days = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
    return days[zero_based] + (head - head) + (january - 1);
}
)rhn");
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// 2. Rejects out-of-range refinement literal `Month m = 13;` with `refinement_holds`.
		ProvedSource bad_lit = Prove(R"rhn(
type Month = u8 where 1..=12;
Month bad() { return 13; }
)rhn");
		ASSERT_FALSE(bad_lit.proof.complete);
		ASSERT_EQ(bad_lit.proof.diagnostics.size(), 1u);
		EXPECT_EQ(bad_lit.proof.diagnostics[0].obligation, "refinement_holds");

		// 3. Rejects unguarded call to `NonEmpty` with concrete counterexample `data.len = 0`!
		ProvedSource bad_slice = Prove(R"rhn(
type NonEmpty = const u8[] where len > 0;
u8 first(NonEmpty s) { return s[0]; }
u8 bad(const u8[] data) { return first(data); }
)rhn");
		ASSERT_FALSE(bad_slice.proof.complete);
		ASSERT_EQ(bad_slice.proof.diagnostics.size(), 1u);
		EXPECT_EQ(bad_slice.proof.diagnostics[0].obligation, "refinement_holds");
		EXPECT_NE(bad_slice.proof.diagnostics[0].detail.find("data.len = 0"), std::string::npos);

		// 4. Rejects bad global constant of refined type (`const Month bad = 0;`).
		ProvedSource bad_global = Prove(R"rhn(
type Month = u8 where 1..=12;
const Month zero = 0;
)rhn");
		ASSERT_FALSE(bad_global.proof.complete);
		EXPECT_EQ(bad_global.proof.diagnostics[0].obligation, "refinement_holds");

		// 5. Rejects overflowing assignment to a refined variable (`m += 2;` when `m == 11`).
		ProvedSource bad_assign = Prove(R"rhn(
type Month = u8 where 1..=12;
Month bad_step(Month m) {
    m += 1;
    return m;
}
)rhn");
		ASSERT_FALSE(bad_assign.proof.complete);
		EXPECT_EQ(bad_assign.proof.diagnostics[0].obligation, "refinement_holds");
		EXPECT_NE(bad_assign.proof.diagnostics[0].detail.find("m = 12"), std::string::npos);
	}

	TEST(RheniumVerificationProver, ProvesAndRejectsFloatFinitenessRangeAndRoundingConversions)
	{
		// 1. Positive suite: float refinements, guarded finiteness (both guard orders),
		// strict upper bound -> floor -> array index, ternary clamp, int->float, safe div.
		ProvedSource ok = Prove(R"rhn(
type UnitFloat = float64 where finite(self) && self >= 0.0 && self <= 1.0;

u8 unit_to_byte(UnitFloat u) {
    return u8(round(u * 255.0));
}

u8 guarded_round(float64 x) {
    if (!finite(x) || x < 0.0 || x > 255.0) {
        return 0;
    }
    return u8(round(x));
}

u8 guarded_reversed(float64 x) {
    if (x < 0.0 || x > 255.0 || !finite(x)) {
        return 0;
    }
    return u8(trunc(x));
}

u32 bucket_lookup(const u32[] table, float64 x)
requires table.len >= 10
{
    if (x >= 0.0 && x < 10.0) {
        return table[usize(floor(x))];
    }
    return 0;
}

float64 clamp_unit(float64 x)
requires finite(x)
ensures finite(result)
ensures result >= 0.0 && result <= 1.0
{
    if (x < 0.0) {
        return 0.0;
    }
    if (x > 1.0) {
        return 1.0;
    }
    return x;
}

u8 clamp_and_convert(float64 x)
requires finite(x)
{
    const float64 c = clamp_unit(x);
    const float64 t = x < 0.0 ? 0.0 : (x > 1.0 ? 1.0 : x);
    return u8(round((c + t) * 127.0));
}

u8 half_byte(u8 b) {
    return u8(floor(float64(b) * 0.5));
}

u32 safe_ratio(float64 x, float64 y)
requires x >= 0.0 && x <= 100.0
requires y >= 1.0 && y <= 10.0
{
    return u32(ceil(x / y));
}
)rhn");
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// 2. Rejects NaN fallthrough when `!finite(x)` is omitted from negated comparisons!
		ProvedSource bad_nan = Prove(R"rhn(
u8 bad_nan(float64 x) {
    if (x < 0.0 || x > 255.0) {
        return 0;
    }
    return u8(trunc(x));
}
)rhn");
		ASSERT_FALSE(bad_nan.proof.complete);
		ASSERT_EQ(bad_nan.proof.diagnostics.size(), 1u);
		EXPECT_EQ(bad_nan.proof.diagnostics[0].obligation, "float_to_int_fits");

		// 3. Rejects out-of-range float conversion (`u8` max is 255, not 256).
		ProvedSource bad_range = Prove(R"rhn(
u8 bad_range(float64 x)
requires x >= 0.0 && x <= 256.0
{
    return u8(round(x));
}
)rhn");
		ASSERT_FALSE(bad_range.proof.complete);
		EXPECT_EQ(bad_range.proof.diagnostics[0].obligation, "float_to_int_fits");

		// 4. Rejects binary32 precision trap: `2147483647.0` rounds up to `2^31` in float32!
		ProvedSource bad_f32 = Prove(R"rhn(
i32 bad_f32_max() {
    const float32 x = 2147483647.0;
    return i32(trunc(x));
}
)rhn");
		ASSERT_FALSE(bad_f32.proof.complete);
		EXPECT_EQ(bad_f32.proof.diagnostics[0].obligation, "float_to_int_fits");

		// 5. Rejects binary64 `u64` upper-bound rounding trap (`2^64` overflows `u64`).
		ProvedSource bad_u64 = Prove(R"rhn(
u64 bad_u64_max(float64 x)
requires x >= 0.0 && x <= 18446744073709551616.0
{
    return u64(trunc(x));
}
)rhn");
		ASSERT_FALSE(bad_u64.proof.complete);
		EXPECT_EQ(bad_u64.proof.diagnostics[0].obligation, "float_to_int_fits");

		// 6. Rejects float division when divisor interval includes zero.
		ProvedSource bad_div = Prove(R"rhn(
i32 bad_div(float64 x, float64 y)
requires x >= 0.0 && x <= 10.0
requires y >= -1.0 && y <= 1.0
{
    return i32(trunc(x / y));
}
)rhn");
		ASSERT_FALSE(bad_div.proof.complete);
		EXPECT_EQ(bad_div.proof.diagnostics[0].obligation, "float_to_int_fits");

		// 7. Rejects unbounded float growth inside a loop (widening drops finiteness/upper).
		ProvedSource bad_loop = Prove(R"rhn(
i32 bad_loop(float64 x)
requires x >= 0.0 && x <= 1.0
{
    float64 acc = x;
    for (u32 i = 0; i < 10000; i++) {
        acc = acc * 2.0;
    }
    return i32(trunc(acc));
}
)rhn");
		ASSERT_FALSE(bad_loop.proof.complete);
		EXPECT_EQ(bad_loop.proof.diagnostics[0].obligation, "float_to_int_fits");
	}

	TEST(RheniumVerificationProver, ProvesFallibleRuntimeArrayOomAndSuccessPaths)
	{
		// 1. Both OOM `else` path and success path satisfy `ensures` and bounds obligations.
		ProvedSource ok = Prove(R"rhn(
union AllocSum {
    void oom;
    u32 ok;
}

AllocSum sum_filled(usize n)
requires n > 0 && n <= 100
{
    u8[n] buf else {
        return .oom;
    };
    buf[0] = 10;
    buf[n - 1] = 20;
    return .ok(u32(buf[0]) + u32(buf[n - 1]));
}

i32 fallible_len(usize n)
requires n <= 1000
ensures result >= -1 && result <= 1000
{
    u8[n] buf else {
        return -1;
    };
    return i32(buf.len);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// 2. Rejects OOM `else` path violating `ensures`.
		ProvedSource bad_ensures = Prove(R"rhn(
i32 bad_oom_ensures(usize n)
requires n <= 100
ensures result >= 0
{
    u8[n] buf else {
        return -1;
    };
    return i32(buf.len);
}
)rhn");
		ASSERT_FALSE(bad_ensures.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_ensures.proof, "postcondition"));

		// 3. Rejects out-of-bounds access inside the OOM `else` handler.
		ProvedSource bad_else_oob = Prove(R"rhn(
u8 bad_oom_oob(const u8[] fallback, usize n)
requires n <= 100
{
    u8[n] buf else {
        return fallback[0];
    };
    return buf.len > 0 ? buf[0] : 0;
}
)rhn");
		ASSERT_FALSE(bad_else_oob.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad_else_oob.proof, "index is in bounds"));
	}

	TEST(RheniumVerificationProver, InfersTightConstantArrayTableBounds)
	{
		ProvedSource ok = Prove(R"rhn(
const u8[19] kCodeLenOrder = {
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
};
const u8[6] kLenExtra = { 0, 1, 2, 3, 4, 5 };
const u8[6] kDistExtra = { 0, 2, 5, 8, 11, 13 };
const u32[7] kAdam7DX = { 8, 8, 4, 4, 2, 2, 1 };
const i8[4] kSignedDelta = { -4, -1, 2, 3 };

u8 lookup_order_without_guard(const u8[] lens, usize idx)
requires lens.len == 19
requires idx < 19
{
    // kCodeLenOrder[idx] is proved in 0..18 directly from the table initializer!
    return lens[usize(kCodeLenOrder[idx])];
}

u32 sum_extra_bits(usize li, usize di)
requires li < 6
requires di < 6
ensures result <= 18
{
    return u32(kLenExtra[li]) + u32(kDistExtra[di]);
}

u32 divide_by_adam7_dx(u32 w, usize p)
requires w >= 1 && w <= 16384
requires p < 7
{
    // kAdam7DX[p] is proved in 1..8 -> nonzero divisor without any runtime guard!
    return (w - 1) / kAdam7DX[p] + 1;
}

i32 signed_table_offset(usize idx)
requires idx < 4
ensures result >= 6 && result <= 13
{
    return i32(kSignedDelta[idx]) + 10;
}

u32 local_const_table(usize idx)
requires idx < 4
ensures result >= 10 && result <= 40
{
    const u8[4] local_tbl = { 10, 20, 30, 40 };
    return u32(local_tbl[idx]);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// Soundness: an out-of-range claim on a const table must still be rejected!
		ProvedSource bad = Prove(R"rhn(
const u8[4] kTbl = { 1, 2, 3, 20 };
u8 bad_lookup(const u8[] arr, usize idx)
requires arr.len == 19
requires idx < 4
{
    return arr[usize(kTbl[idx])];
}
)rhn");
		ASSERT_FALSE(bad.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad.proof, "index is in bounds"));
	}

	TEST(RheniumVerificationProver, ConvergesFastWithRpoWorklistOnMultiBranchDispatchLoop)
	{
		ProvedSource ok = Prove(R"rhn(
usize dispatch_loop(const u8[] data, u32[] hist)
requires data.len <= 1_000_000
requires hist.len >= 10
{
    usize pos = 0;
    usize acc = 0;
    while (pos < data.len)
    invariant pos <= data.len
    decreases data.len - pos
    {
        const u8 b = data[pos];
        if (b == 0) {
            if (hist[0] < 1000) { hist[0] = hist[0] + 1; }
            pos++;
        } else if (b == 1) {
            if (hist[1] < 1000) { hist[1] = hist[1] + 1; }
            if (acc < 1_000_000) { acc += 1; }
            pos++;
        } else if (b == 2) {
            if (hist[2] < 1000) { hist[2] = hist[2] + 1; }
            pos++;
        } else if (b == 3) {
            if (hist[3] < 1000) { hist[3] = hist[3] + 1; }
            pos++;
        } else if (b == 4) {
            if (hist[4] < 1000) { hist[4] = hist[4] + 1; }
            pos++;
        } else if (b == 5) {
            if (hist[5] < 1000) { hist[5] = hist[5] + 1; }
            pos++;
        } else if (b == 6) {
            if (hist[6] < 1000) { hist[6] = hist[6] + 1; }
            pos++;
        } else if (b == 7) {
            if (hist[7] < 1000) { hist[7] = hist[7] + 1; }
            pos++;
        } else if (b == 8) {
            if (hist[8] < 1000) { hist[8] = hist[8] + 1; }
            pos++;
        } else {
            if (hist[9] < 1000) { hist[9] = hist[9] + 1; }
            pos++;
        }
    }
    return acc;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);
		EXPECT_EQ(ok.proof.statistics.fixed_point_budget_exhaustions, 0u);
	}

	TEST(RheniumVerificationProver, PreservesUnmodifiedFieldsOfOutStructAcrossCalls)
	{
		ProvedSource ok = Prove(R"rhn(
struct BitReader {
    usize pos;
    u64 buf;
    u32 bits;
    invariant bits <= 64;
};

void br_align_byte(out BitReader br)
{
    const u32 drop = br.bits & 7;
    if (drop > 0 && drop <= br.bits) {
        br.buf >>= u64(drop);
        br.bits -= drop;
    }
}

void br_align_via_wrapper(out BitReader br)
{
    br_align_byte(br);
}

u8 read_after_align(const u8[] src)
requires src.len >= 1
{
    BitReader br = { .pos = 0, .buf = 0, .bits = 11 };
    br_align_byte(br);
    br_align_via_wrapper(br);
    // `br.pos` was untouched by both helpers, so `br.pos < src.len` survives automatically!
    return src[br.pos];
}

struct MiniMeta {
    u32 width;
    u32 height;
    u8[16] palette;
};

void fill_first_three(const u8[] src, out MiniMeta m)
requires src.len >= 3
{
    for (usize i = 0; i < 3; i++)
    invariant i <= 3
    decreases 3 - i
    {
        m.palette[i] = src[i];
    }
}

u32 keep_dims_after_palette_write(const u8[] src)
requires src.len >= 3
ensures result == 96
{
    MiniMeta m;
    m.width = 64;
    m.height = 32;
    fill_first_three(src, m);
    // `width` and `height` were untouched while `palette` was written!
    return m.width + m.height;
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// Soundness: if the callee DOES modify `br.pos`, `br.pos < src.len` MUST fail!
		ProvedSource bad = Prove(R"rhn(
struct BitReader {
    usize pos;
    u64 buf;
    u32 bits;
};

void bump_pos(out BitReader br) {
    br.pos = 99;
}

u8 bad_read_after_bump(const u8[] src)
requires src.len >= 1
{
    BitReader br = { .pos = 0, .buf = 0, .bits = 0 };
    bump_pos(br);
    return src[br.pos];
}
)rhn");
		ASSERT_FALSE(bad.proof.complete);
		EXPECT_TRUE(HasProofMessage(bad.proof, "index is in bounds"));
	}

	TEST(RheniumVerificationProver, ChecksBoundsAndTightRangesForWideBitAndSimdIntrinsics)
	{
		ProvedSource ok = Prove(R"rhn(
u32 safe_intrinsics(const u8[] a, u8[] b, usize off, u64 diff)
requires a.len <= 1_000_000
requires b.len <= 1_000_000
requires off <= a.len
requires off + 16 <= a.len
requires off + 16 <= b.len
requires diff != 0
ensures result <= 23
{
    const u64 v = load_le64(a, off);
    store_le64(b, off, v);
    const u32 mm = simd_mismatch_u8x16(a, off, b, off);
    assert mm <= 16;
    const u32 tz = ctz64(diff);
    assert tz <= 63;
    return mm + (tz >> 3);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// Soundness 1: out-of-bounds load_le64 must fail SubSlice bounds proof!
		ProvedSource bad_load = Prove(R"rhn(
u64 oob_load(const u8[] a, usize off)
requires off + 7 <= a.len
{
    return load_le64(a, off);
}
)rhn");
		ASSERT_FALSE(bad_load.proof.complete);

		// Soundness 2: out-of-bounds simd_mismatch_u8x16 must fail bounds proof!
		ProvedSource bad_simd = Prove(R"rhn(
u32 oob_simd(const u8[] a, const u8[] b, usize off)
requires off + 15 <= a.len
requires off + 16 <= b.len
{
    return simd_mismatch_u8x16(a, off, b, off);
}
)rhn");
		ASSERT_FALSE(bad_simd.proof.complete);

		// Soundness 3: store_le32 through `const u8[]` must fail typechecking!
		ProvedSource bad_const = Prove(R"rhn(
void write_ro(const u8[] ro)
requires ro.len >= 4
{
    store_le32(ro, 0, 123);
}
)rhn");
		ASSERT_TRUE(HasErrors(bad_const.semantics.diagnostics));

		// Soundness 4: ctz32(x) < 32 requires x != 0; unguarded zero must fail!
		ProvedSource bad_ctz = Prove(R"rhn(
u32 bad_ctz_bound(u32 x)
ensures result <= 31
{
    return ctz32(x);
}
)rhn");
		ASSERT_FALSE(bad_ctz.proof.complete);

		// Soundness 5: second slice out-of-bounds on simd_mismatch_u8x16 fails!
		ProvedSource bad_simd2 = Prove(R"rhn(
u32 oob_simd_rhs(const u8[] a, const u8[] b, usize off)
requires off <= a.len
requires off + 16 <= a.len
requires off + 15 <= b.len
{
    return simd_mismatch_u8x16(a, off, b, off);
}
)rhn");
		ASSERT_FALSE(bad_simd2.proof.complete);

		// Soundness 6: constant-folded bit/endian intrinsics + nonzero clz32/clz64 bounds.
		ProvedSource const_bits = Prove(R"rhn(
u32 check_bits(u32 x, u64 y)
requires x != 0
requires y != 0
ensures result <= 94
{
    assert bswap32(0x12345678) == 0x78563412;
    assert bitreverse32(0x80000000) == 1;
    assert clz32(x) <= 31;
    assert clz64(y) <= 63;
    return clz32(x) + clz64(y);
}
)rhn");
		ASSERT_FALSE(HasErrors(const_bits.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(const_bits.semantics.diagnostics));
		EXPECT_TRUE(const_bits.proof.complete);

		// Soundness 7: invalid cfg(...) arguments fail typechecking!
		ProvedSource bad_cfg = Prove(R"rhn(
bool bad() {
    return cfg("");
}
)rhn");
		ASSERT_TRUE(HasErrors(bad_cfg.semantics.diagnostics));
	}

	TEST(RheniumVerificationProver, AuditRemediationAliasRefinementUnsafeAndCountingForRegressions)
	{
		// R3: Non-`noalias` mutable slice parameters may alias; write to `b` invalidates `a`.
		{
			ProvedSource bad = Prove(R"rhn(
u8 alias_params(u8[] a, u8[] b, const u8[] table)
requires a.len >= 1 && b.len >= 1 && table.len == 10
{
    a[0] = 0;
    b[0] = 99;
    return table[usize(a[0])];
}
)rhn");
			EXPECT_FALSE(bad.proof.complete);
		}

		// R3: Local slice aliasing a slice/array invalidates element facts on writes.
		{
			ProvedSource bad = Prove(R"rhn(
u8 alias_local(u8[] s, const u8[] table)
requires s.len >= 1 && table.len == 10
{
    s[0] = 0;
    u8[] alias = s;
    alias[0] = 99;
    return table[usize(s[0])];
}
)rhn");
			EXPECT_FALSE(bad.proof.complete);
		}

		// R4: `store_le32` invalidates cached element/region facts on target slice.
		{
			ProvedSource bad = Prove(R"rhn(
u8 store_le_inval(u8[] s, const u8[] table)
requires s.len >= 4 && table.len == 10
{
    s[0] = 0;
    store_le32(s, 0, 0x99999999);
    return table[usize(s[0])];
}
)rhn");
			EXPECT_FALSE(bad.proof.complete);
		}

		// R5: Array literal element refinement, `out` param refinement, and deep nested
		// indexed struct invariant writes are all checked.
		{
			ProvedSource bad_lit = Prove(R"rhn(
type Tiny = u8 where 0..=10;
u8 bad(u8 x) {
    Tiny[2] arr = { 1, x };
    return arr[1];
}
)rhn");
			EXPECT_FALSE(bad_lit.proof.complete);

			ProvedSource bad_out = Prove(R"rhn(
type Tiny = u8 where 0..=10;
void bad(out Tiny t, u8 x) {
    t = x;
}
)rhn");
			EXPECT_FALSE(bad_out.proof.complete);

			ProvedSource bad_deep = Prove(R"rhn(
struct Inner { u8 v; invariant v <= 10; }
struct Outer { Inner inner; }
void bad(Outer[] arr, u8 x) requires arr.len >= 1 {
    arr[0].inner.v = x;
}
)rhn");
			EXPECT_FALSE(bad_deep.proof.complete);
		}

		// Unsafe pointer escape: both `extern unsafe` pointer call and `*p = 99`
		// invalidate address-taken locals (`&idx`).
		{
			ProvedSource bad_ext = Prove(R"rhn(
extern unsafe void c_mutate(usize* p);
u8 leak(const u8[] buf) requires buf.len == 10 {
    usize idx = 0;
    unsafe { usize* p = &idx; c_mutate(p); }
    return buf[idx];
}
)rhn");
			EXPECT_FALSE(bad_ext.proof.complete);

			ProvedSource bad_deref = Prove(R"rhn(
u8 deref_leak(const u8[] buf) requires buf.len == 10 {
    usize idx = 0;
    unsafe { usize* p = &idx; *p = 99; }
    return buf[idx];
}
)rhn");
			EXPECT_FALSE(bad_deref.proof.complete);
		}

		// Step 3: Canonical counting `for` loops auto-prove `i >= 0` (signed) and
		// `i >= start` (offset) without manual `invariant` boilerplate!
		{
			ProvedSource ok = Prove(R"rhn(
u32 sum_signed_and_offset(const u8[] buf, usize start, usize end)
requires start <= end && end <= buf.len && buf.len <= 1000
{
    u32 total = 0;
    for (i32 i = 0; i < 10; i++) {
        if (usize(i) < buf.len && total <= 1000000) {
            total += u32(buf[usize(i)]);
        }
    }
    for (usize j = start; j < end; j++) {
        if (total <= 2000000) {
            total += u32(buf[j]);
        }
    }
    return total;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
			EXPECT_TRUE(ok.proof.complete)
				<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);
		}
	}

	TEST(RheniumVerificationProver, ProvesAndRejectsPass9SimdAndPortableAssemblyObligations)
	{
		// 1. Positive suite: proved vload/vstore bounds, lane-wide overflow-free arithmetic,
		//    vwiden_lo exact range preservation, vhsum_wide, vmovemask/popcnt/addc carry bounds,
		//    and bounds-proved prefetch.
		ProvedSource ok = Prove(R"rhn(
u64 simd_and_asm_proved(const u8[] src, u8[] dst, u32 a, u32 b)
requires src.len >= 32
requires dst.len >= 32
requires a <= 1000 && b <= 1000
ensures result <= 100000
{
    prefetch_read(src, 0);
    prefetch_write(dst, 16);
    const u8x16 va = vload_bytes(u8x16, src, 0);
    const u8x16 vb = vload_bytes(u8x16, src, 16);
    const u16x8 wa = vwiden_lo(va);
    const u16x8 wb = vwiden_lo(vb);
    // Each lane of wa, wb is proved in 0..255, so wa + wb <= 510 never overflows u16!
    const u16x8 wsum = wa + wb;
    const u64 total = vhsum_wide(wsum); // <= 8 * 510 = 4080
    vstore_bytes(dst, 0, vadd_sat(va, vb));
    const u64 mm = vmovemask(va == vb); // proved in 0..65535
    const u32 pc = popcnt32(a ^ b);     // proved in 0..32
    u32 carry = 0;
    const u32 lo = addc_u32(a, b, 0, carry); // carry proved in 0..1
    const u32 rot = rotl32(lo, pc & 31);
    _ = rot;
    return total + mm + u64(pc) + u64(carry);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(ok.verification.module).empty());
		EXPECT_TRUE(ok.proof.complete)
			<< (ok.proof.diagnostics.empty() ? "" : ok.proof.diagnostics.front().message);

		// 2. Rejects out-of-bounds `vload_bytes`, unchecked vector overflow outside `wrapping`,
		//    out-of-bounds lane extract, and out-of-range rotate count.
		ProvedSource bad_vload = Prove(R"rhn(
u8x16 bad(const u8[] src) requires src.len == 15 {
    return vload_bytes(u8x16, src, 0);
}
)rhn");
		EXPECT_FALSE(bad_vload.proof.complete);

		ProvedSource bad_vadd = Prove(R"rhn(
u8x16 bad(u8x16 a, u8x16 b) {
    return a + b;
}
)rhn");
		EXPECT_FALSE(bad_vadd.proof.complete);

		ProvedSource bad_lane = Prove(R"rhn(
u8 bad(u8x16 v, usize idx) requires idx <= 16 {
    return v[idx];
}
)rhn");
		EXPECT_FALSE(bad_lane.proof.complete);

		ProvedSource bad_rot = Prove(R"rhn(
u32 bad(u32 x, u32 s) {
    return rotl32(x, s);
}
)rhn");
		EXPECT_FALSE(bad_rot.proof.complete);
	}

	TEST(RheniumVerificationProver, AuditSoundnessRegressions)
	{
		// C01: Exact width dispatch for `bitreverse64` and `bswap16`.
		{
			ProvedSource ok = Prove(R"rhn(
i32 main() {
    const u64 r64 = bitreverse64(1);
    assert r64 == 9223372036854775808;
    const u16 s16 = bswap16(1);
    assert s16 == 256;
    return 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
			EXPECT_TRUE(ok.proof.complete);

			ProvedSource bad_rev64 = Prove(R"rhn(
i32 main() {
    const u64 x = bitreverse64(1);
    assert x == 2147483648;
    return 0;
}
)rhn");
			EXPECT_FALSE(bad_rev64.proof.complete);

			ProvedSource bad_narrow = Prove(R"rhn(
i32 main() {
    const u64 x = bitreverse64(1);
    const u32 y = u32(x);
    return i32(u64(y) != x);
}
)rhn");
			EXPECT_FALSE(bad_narrow.proof.complete);

			ProvedSource bad_rev_zero = Prove(R"rhn(
i32 main() {
    const u64 x = bitreverse64(4294967296);
    const u8 y = u8(x);
    return i32(u64(y) != x);
}
)rhn");
			EXPECT_FALSE(bad_rev_zero.proof.complete);

			ProvedSource bad_swap16 = Prove(R"rhn(
i32 main() {
    const u16 x = bswap16(1);
    assert x > 256;
    return 0;
}
)rhn");
			EXPECT_FALSE(bad_swap16.proof.complete);
		}

		// C06: Recursive/mutual/loop lemmas without termination are rejected; measured self-call still checked.
		{
			ProvedSource bad_self = Prove(R"rhn(
lemma zero(u32 x) ensures x == 0 { zero(x); }
u8 narrow(u32 x) { zero(x); return u8(x); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_self.semantics.diagnostics) || !bad_self.proof.complete);

			ProvedSource bad_mutual = Prove(R"rhn(
lemma a(u32 x) ensures x == 0 { b(x); }
lemma b(u32 x) ensures x == 0 { a(x); }
u8 narrow(u32 x) { a(x); return u8(x); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_mutual.semantics.diagnostics) || !bad_mutual.proof.complete);

			ProvedSource bad_loop = Prove(R"rhn(
lemma zero(u32 x) ensures x == 0 { while (x != 0) {} }
u8 narrow(u32 x) { zero(x); return u8(x); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_loop.semantics.diagnostics) || !bad_loop.proof.complete);

			ProvedSource bad_measure = Prove(R"rhn(
lemma zero(u32 x) decreases x ensures x == 0 { zero(x); }
)rhn");
			EXPECT_FALSE(bad_measure.proof.complete);
		}

		// C07: Ghost/erased calls cannot perform side effects or update verifier state.
		{
			ProvedSource bad_ghost_builtin = Prove(R"rhn(
i32 main() {
    u32 carry = 77;
    assert addc_u32(1, 2, 0, carry) <= u32.max;
    assert carry <= 1;
    return i32(carry);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_ghost_builtin.semantics.diagnostics));

			ProvedSource bad_nested_ghost = Prove(R"rhn(
lemma observe(u32 n) {}
u32 set(out u32 n) ensures n == 1 { n = 1; return 0; }
i32 main() {
    u32 n = 900;
    observe(set(n));
    assert n == 1;
    return i32(u8(n));
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_nested_ghost.semantics.diagnostics));
		}

		// C08 & C09: Frame clauses (`modifies;`) enforced across builtin outputs, projected `out` calls,
		// and 65+ parameter signatures without 64-bit bitmask truncation.
		{
			ProvedSource bad_builtin_frame = Prove(R"rhn(
void change(u32[] dst) requires dst.len > 0 modifies; {
    _ = addc_u32(u32.max, 1, 0, dst[0]);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_builtin_frame.semantics.diagnostics));

			ProvedSource bad_indirect_frame = Prove(R"rhn(
void set_zero(out u32 x) { x = 0; }
void change(u32[] dst) requires dst.len > 0 modifies; {
    set_zero(dst[0]);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_indirect_frame.semantics.diagnostics));

			std::string params65;
			std::string args65;
			for (int i = 0; i < 64; ++i)
			{
				params65 += "u32 a" + std::to_string(i) + ", ";
				args65 += "0, ";
			}
			const std::string src65 =
				"void set(" + params65 + "u32[] dst) requires dst.len > 0 { dst[0] = 1; }\n"
				"void change(u32[] dst) requires dst.len > 0 modifies; { set(" + args65
				+ "dst); }\n";
			ProvedSource bad65 = Prove(src65);
			EXPECT_TRUE(HasErrors(bad65.semantics.diagnostics));
		}
	}

	TEST(RheniumVerificationProver, Pass11ProverSoundnessAndShiftSmtCompleteness)
	{
		// 1. float128 outward rounding prevents collapsing distinct 128-bit literals.
		{
			ProvedSource bad_q1 = Prove(R"rhn(
bool f() {
    assert 1.0float128 == 1.00000000000000000001float128;
    return true;
}
)rhn");
			EXPECT_FALSE(bad_q1.proof.complete);

			ProvedSource bad_q2 = Prove(R"rhn(
u8 f() { return u8(trunc(1.99999999999999999999float128)) - 2; }
)rhn");
			EXPECT_FALSE(bad_q2.proof.complete);
		}

		// 2. Checked left shift with SMT-established shift bound: safe proves strictly, unsafe fails.
		{
			auto prove_strict = [](const std::string& src)
			{
				ParseResult parsed = Parser(src).ParseModule();
				EXPECT_FALSE(HasErrors(parsed.diagnostics));
				SemanticModel sem = TypeChecker().Check(*parsed.module);
				EXPECT_FALSE(HasErrors(sem.diagnostics));
				VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
				EXPECT_FALSE(HasErrors(built.diagnostics));
				ProofOptions strict;
				strict.strict_kernel = true;
				return ProveVerificationIR(built.module, strict);
			};
			const VerificationProofResult ok_shift =
				prove_strict("u8 f(u8 n) requires n / 8 == 0 { return 1u8 << n; }\n");
			EXPECT_TRUE(ok_shift.complete);
			EXPECT_TRUE(ok_shift.kernel_result.ok);

			const VerificationProofResult bad_shift =
				prove_strict("u8 f(u8 n) requires n / 8 == 0 { return 128u8 << n; }\n");
			EXPECT_FALSE(bad_shift.complete);
		}

		// 3. `old()` snapshots scalar/byval entry values even after mutation in body.
		{
			ProvedSource ok_old = Prove(R"rhn(
u32 inc(u32 x) requires x < 100 ensures result == old(x) + 1 {
    x = x + 1;
    return x;
}
)rhn");
			EXPECT_TRUE(ok_old.proof.complete);

			ProvedSource bad_old = Prove(R"rhn(
u32 bad_inc(u32 x) requires x < 100 ensures result == old(x) {
    x = x + 1;
    return x;
}
)rhn");
			EXPECT_FALSE(bad_old.proof.complete);
		}

		// 4. `forall` facts are invalidated after mutating the referenced array/slice.
		{
			ProvedSource bad_forall_stale = Prove(R"rhn(
u8 f(u8[] a)
requires a.len == 4
requires forall (usize i in 0..4) a[i] < 10
{
    a[2] = 250;
    return a[2] + 20;
}
)rhn");
			EXPECT_FALSE(bad_forall_stale.proof.complete);
		}

		// 5. Multi-branch path merge must not keep one-branch equalities across join.
		{
			ProvedSource bad_merge = Prove(R"rhn(
u8 f(bool c, u8 x) {
    u8 y = 0;
    if (c) {
        y = x;
        if (x > 10) { return 0; }
    } else {
        y = 250;
    }
    return y + 10;
}
)rhn");
			EXPECT_FALSE(bad_merge.proof.complete);
		}

		// 6. Narrowing `Convert` inside a loop invariant proves when relational upper bounds fit.
		{
			ProvedSource ok_narrow_inv = Prove(R"rhn(
u32 f(const u8[] cur)
requires cur.len <= 131_072
{
    const usize n = cur.len;
    u32 sum = 0;
    usize pos = 0;
    while (pos < n)
    invariant pos <= n
    invariant sum <= u32(pos) * 128
    decreases n - pos {
        usize end = pos + 256;
        if (end > n) { end = n; }
        for (usize i = pos; i < end; i++)
        invariant i >= pos && i <= end
        invariant sum <= u32(i) * 128
        decreases end - i {
            sum += u32(cur[i] & 127u8);
        }
        pos = end;
    }
    return sum;
}
)rhn");
			EXPECT_TRUE(ok_narrow_inv.proof.complete) << ProofMessages(ok_narrow_inv);
		}
	}

	TEST(RheniumVerificationProver, Pass12ProverSoundnessRegressions)
	{
		// BUG-01: Checked addition RHS interval must not collapse `a + b <= c` into `a + b == c`.
		{
			ProvedSource bad = Prove(R"rhn(
u8 pwn_add(u8 a, u8 b, u32 c)
requires c == 200
requires u32(a) + u32(b) <= c
{
    u8 s = a + b;
    assert s == 200;
    return s;
}
)rhn");
			EXPECT_FALSE(bad.proof.complete);
		}

		// BUG-02: Signed remainder congruence must respect negative dividends (`-1 % 4 == -1`, not `3`).
		{
			ProvedSource bad = Prove(R"rhn(
i32 bad_rem(i32 x)
requires x >= 0 && x <= 10 && x % 4 == 0
{
    i32 y = x - 1;
    i32 r = y % 4;
    assert r == 3;
    return r;
}
)rhn");
			EXPECT_FALSE(bad.proof.complete);
		}

		// BUG-03a & BUG-03b: FreezeMutatedLoads must freeze transitive value uses and slice lengths
		// evaluated before an `out` mutation in the same expression.
		{
			ProvedSource bad_scalar = Prove(R"rhn(
u8 set_zero(out u8 x) ensures x == 0 ensures result == 0 { x = 0; return 0; }
i32 f() {
    u8 x = 100;
    u8 r = (x + 1) + set_zero(x);
    assert r == 1;
    return i32(r);
}
)rhn");
			EXPECT_FALSE(bad_scalar.proof.complete);

			ProvedSource bad_len = Prove(R"rhn(
usize shrink(out u8[] s) ensures s.len == 0 ensures result == 0 {
    s = s[0..0];
    return 0;
}
i32 f() {
    u8[10] buf = { 1, 2, 3, 4, 5, 6, 7, 8, 9, 10 };
    u8[] s = buf;
    usize r = s.len + shrink(s);
    assert r == 0;
    return i32(r);
}
)rhn");
			EXPECT_FALSE(bad_len.proof.complete);
		}

		// BUG-04: float128 precision above 2^53 must not falsely collapse `d - b` to 0 via double.
		{
			ProvedSource bad_q = Prove(R"rhn(
i32 f() {
    float128 a = 67108864.0float128 * 67108864.0float128;
    float128 b = a + a;
    float128 c = b + 1.0float128;
    float128 d = c + 1.0float128;
    u8 idx = u8(trunc(d - b));
    assert idx == 0;
    return i32(idx);
}
)rhn");
			EXPECT_FALSE(bad_q.proof.complete);
		}

		// BUG-05a/b/c: Local arrays escaping through a returned slice, struct literal, or union
		// literal must alias conservatively and invalidate element facts upon write.
		{
			ProvedSource bad_ret = Prove(R"rhn(
u8[] id(u8[] s) requires s.len > 0 modifies; ensures result.len == s.len { return s; }
i32 f() {
    u8[4] a = { 0, 0, 0, 0 };
    u8[] b = id(a);
    b[0] = 250;
    assert a[0] == 0;
    return i32(a[0]);
}
)rhn");
			EXPECT_FALSE(bad_ret.proof.complete);

			ProvedSource bad_struct = Prove(R"rhn(
struct Wrap { u8[] buf; }
i32 f() {
    u8[1] a = { 0 };
    Wrap w = { .buf = a };
    w.buf[0] = 250;
    assert a[0] == 0;
    return i32(a[0]);
}
)rhn");
			EXPECT_FALSE(bad_struct.proof.complete);

			ProvedSource bad_union = Prove(R"rhn(
union U { u8[] s; void none; }
i32 f() {
    u8[1] a = { 0 };
    U u = U.s(a);
    match (u) {
        U.s(v) => { if (v.len > 0) { v[0] = 250; } }
        U.none => {}
    }
    assert a[0] == 0;
    return i32(a[0]);
}
)rhn");
			EXPECT_FALSE(bad_union.proof.complete);
		}

		// BUG-06b: Element write invalidates cached `spec` calls that read the mutated slice.
		{
			ProvedSource bad_spec = Prove(R"rhn(
spec u8 first_elem(const u8[] a) requires a.len > 0 { return a[0]; }
u8 stale_spec(u8[] a)
requires a.len == 1
requires first_elem(a) == 0
{
    a[0] = 99;
    assert first_elem(a) == 0;
    return a[0];
}
)rhn");
			EXPECT_FALSE(bad_spec.proof.complete);
		}

		// BUG-07: Builtin `out` write via `*p` inside `unsafe` invalidates address-taken local.
		{
			ProvedSource bad_deref = Prove(R"rhn(
i32 f() {
    u32 x = 0;
    unsafe {
        u32* p = &x;
        _ = mul_wide_u32(1000000, 1000000, *p);
    }
    assert x == 0;
    return i32(x);
}
)rhn");
			EXPECT_FALSE(bad_deref.proof.complete);
		}

		// BUG-08: Nested array index inside `forall` body invalidates when inner index array changes.
		{
			ProvedSource bad_nested = Prove(R"rhn(
u8 stale_nested_forall(noalias u8[] a, noalias u8[] c)
requires a.len == 4 && c.len == 4
requires forall (usize i in 0..4) c[usize(a[i] & 3u8)] < 10
{
    a[0] = 3;
    assert forall (usize i in 0..4) c[usize(a[i] & 3u8)] < 10;
    return 0;
}
)rhn");
			EXPECT_FALSE(bad_nested.proof.complete);
		}

		// Self-hosting dogfood regression: `EvaluateKnownBits` calling `EvaluateTerm`
		// through cyclic shift/bitwise equivalences must terminate without stack overflow.
		{
			ProvedSource shift_cycle = Prove(R"rhn(
u32 shift_cycle_safe(u32 a, u32 b)
requires a < 32 && b < 32
{
    u32 x = a;
    u32 y = b;
    for (u32 i = 0; i < 4; i++)
    invariant i <= 4 && x < 32 && y < 32
    decreases 4 - i
    {
        const u32 t = (x >> (y & 3)) & 31;
        x = (y >> (t & 3)) & 31;
        y = t;
    }
    return x + y;
}
)rhn");
			EXPECT_TRUE(shift_cycle.proof.complete);
		}
	}

	TEST(RheniumVerificationProver, RejectsAliasedSliceContainersRangeForMatchAndUnsafeWrites)
	{
		// n14: aliased slice-of-slice write must invalidate both aliased slice elements and lengths.
		{
			ProvedSource bad_n14_elem = Prove(R"rhn(
u8 test_n14_elem(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1
requires p[0] == 0
{
    u8[][] x = arr;
    u8[][] y = arr;
    x[0] = p;
    u8[] z = y[0];
    if (z.len >= 1) {
        z[0] = 99;
    }
    assert p[0] == 0;
    return p[0];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_n14_elem.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_n14_elem.semantics.diagnostics));
			ASSERT_TRUE(bad_n14_elem.proof.checked);
			EXPECT_FALSE(bad_n14_elem.proof.complete);

			ProvedSource bad_n14_len = Prove(R"rhn(
u8 test_n14_len(u8[][] arr, u8[] empty_s)
requires arr.len >= 1 && arr[0].len >= 4
requires empty_s.len == 0
{
    u8[][] x = arr;
    u8[][] y = arr;
    x[0] = empty_s;
    return y[0][3];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_n14_len.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_n14_len.semantics.diagnostics));
			ASSERT_TRUE(bad_n14_len.proof.checked);
			EXPECT_FALSE(bad_n14_len.proof.complete);
		}

		// Passing a struct or array-of-struct element containing a mutable slice to a callee
		// must invalidate the underlying slice.
		{
			ProvedSource bad_box_call = Prove(R"rhn(
struct Box { u8[] buf; }
void clobber_box(Box b) {
    if (b.buf.len >= 1) { b.buf[0] = 77; }
}
u8 f(u8[] p)
requires p.len >= 1 && p[0] == 0
{
    clobber_box(Box{ .buf = p });
    assert p[0] == 0;
    return p[0];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_box_call.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_box_call.semantics.diagnostics));
			ASSERT_TRUE(bad_box_call.proof.checked);
			EXPECT_FALSE(bad_box_call.proof.complete);

			ProvedSource bad_arr_struct_call = Prove(R"rhn(
struct S { u8[] s; }
void w(S x) {
    if (x.s.len >= 1) { x.s[0] = 55; }
}
u8 f(u8[] p)
requires p.len >= 1 && p[0] == 0
{
    S[1] a = { S{ .s = p } };
    w(a[0]);
    assert p[0] == 0;
    return p[0];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_arr_struct_call.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_arr_struct_call.semantics.diagnostics));
			ASSERT_TRUE(bad_arr_struct_call.proof.checked);
			EXPECT_FALSE(bad_arr_struct_call.proof.complete);
		}

		// RangeFor over u8[][] must alias element slices conservatively.
		{
			ProvedSource bad_rangefor = Prove(R"rhn(
u8 f(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1 && p[0] == 0
{
    arr[0] = p;
    for (u8[] elem in arr) {
        if (elem.len >= 1) { elem[0] = 42; }
    }
    assert p[0] == 0;
    return p[0];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_rangefor.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_rangefor.semantics.diagnostics));
			ASSERT_TRUE(bad_rangefor.proof.checked);
			EXPECT_FALSE(bad_rangefor.proof.complete);

			ProvedSource bad_rangefor_decreases = Prove(R"rhn(
void f(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1
{
    arr[0] = p;
    while (p[0] > 0)
    decreases p[0]
    {
        p[0] -= 1;
        for (u8[] elem in arr) {
            if (elem.len >= 1) { elem[0] = 10; }
        }
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_rangefor_decreases.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_rangefor_decreases.semantics.diagnostics));
			ASSERT_TRUE(bad_rangefor_decreases.proof.checked);
			EXPECT_FALSE(bad_rangefor_decreases.proof.complete);
		}

		// Match union payload binding must alias parameter slices conservatively.
		{
			ProvedSource bad_match_param = Prove(R"rhn(
union U { u8[] s; void none; }
u8 f(U u, u8[] p)
requires p.len >= 1 && p[0] == 0
{
    match (u) {
        U.s(v) => { if (v.len >= 1) { v[0] = 88; } }
        U.none => {}
    }
    assert p[0] == 0;
    return p[0];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_match_param.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_match_param.semantics.diagnostics));
			ASSERT_TRUE(bad_match_param.proof.checked);
			EXPECT_FALSE(bad_match_param.proof.complete);
		}

		// Unsafe raw pointer indexed writes (`p[0] = 1`, `set(p[0])`) must invalidate address-taken locals.
		{
			ProvedSource bad_ptr_idx_store = Prove(R"rhn(
u32 f() {
    u32 x = 0;
    unsafe {
        u32* p = &x;
        p[0] = 1;
    }
    assert x == 0;
    return x;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_ptr_idx_store.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_ptr_idx_store.semantics.diagnostics));
			ASSERT_TRUE(bad_ptr_idx_store.proof.checked);
			EXPECT_FALSE(bad_ptr_idx_store.proof.complete);

			ProvedSource bad_ptr_idx_out = Prove(R"rhn(
void set(out u32 v) { v = 9; }
u32 f() {
    u32 x = 0;
    unsafe {
        u32* p = &x;
        set(p[0]);
    }
    assert x == 0;
    return x;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_ptr_idx_out.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_ptr_idx_out.semantics.diagnostics));
			ASSERT_TRUE(bad_ptr_idx_out.proof.checked);
			EXPECT_FALSE(bad_ptr_idx_out.proof.complete);

			// Passing a struct variable holding a raw pointer to a mutating callee must
			// invalidate address-taken locals (even outside an `unsafe` call site).
			ProvedSource bad_struct_ptr_call = Prove(R"rhn(
struct Box { usize* p; }
void edit(Box b) {
    unsafe { *(b.p) = 7; }
}
usize f() {
    usize x = 0;
    unsafe {
        Box b = Box{ .p = &x };
        edit(b);
    }
    assert x == 0;
    return x;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_struct_ptr_call.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_struct_ptr_call.semantics.diagnostics));
			ASSERT_TRUE(bad_struct_ptr_call.proof.checked);
			EXPECT_FALSE(bad_struct_ptr_call.proof.complete);

			// Calling `edit(b)` OUTSIDE `unsafe` (and using `x` as array index) must also fail!
			ProvedSource bad_struct_ptr_outside_unsafe = Prove(R"rhn(
struct Box { usize* p; }
void edit(Box b) {
    unsafe { *(b.p) = 1000000; }
}
u8 f() {
    usize x = 0;
    u8[4] arr = { 1, 2, 3, 4 };
    Box b = Box{ .p = null };
    unsafe {
        b = Box{ .p = &x };
    }
    edit(b);
    assert x < 4;
    return arr[x];
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_struct_ptr_outside_unsafe.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_struct_ptr_outside_unsafe.semantics.diagnostics));
			ASSERT_TRUE(bad_struct_ptr_outside_unsafe.proof.checked);
			EXPECT_FALSE(bad_struct_ptr_outside_unsafe.proof.complete);

			// Writing through a direct offset subslice `a[1..2][0] = 1` must invalidate `a[1]`.
			ProvedSource bad_subslice_write = Prove(R"rhn(
void f(u8[] a)
requires a.len >= 2
{
    a[1] = 0;
    a[1..2][0] = 1;
    assert a[1] == 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_subslice_write.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_subslice_write.semantics.diagnostics));
			ASSERT_TRUE(bad_subslice_write.proof.checked);
			EXPECT_FALSE(bad_subslice_write.proof.complete);

			ProvedSource bad_subslice_local = Prove(R"rhn(
void f() {
    u8[2] a;
    a[1] = 0;
    a[1..2][0] = 1;
    assert a[1] == 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_subslice_local.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_subslice_local.semantics.diagnostics));
			ASSERT_TRUE(bad_subslice_local.proof.checked);
			EXPECT_FALSE(bad_subslice_local.proof.complete);

			// Sibling slice fields in the same struct (`h.x = a[0..2]; h.y = a[1..2]`) must not
			// treat `h.y[0] = 1` as provably distinct from `h.x[1]`!
			ProvedSource bad_struct_sibling_slices = Prove(R"rhn(
struct H { u8[] x; u8[] y; }
void f(u8[] a)
requires a.len >= 2
{
    H h = H{ .x = a[0..2], .y = a[1..2] };
    h.x[1] = 0;
    h.y[0] = 1;
    assert h.x[1] == 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_struct_sibling_slices.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_struct_sibling_slices.semantics.diagnostics));
			ASSERT_TRUE(bad_struct_sibling_slices.proof.checked);
			EXPECT_FALSE(bad_struct_sibling_slices.proof.complete);

			// Inline wrapping runtime array extent `u8[255u8 + 2]` wraps to 1, so `a[1]` must fail!
			ProvedSource bad_wrapping_inline_extent = Prove(R"rhn(
void f() {
    wrapping {
        u8[255u8 + 2] a;
        a[1] = 5;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_wrapping_inline_extent.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_wrapping_inline_extent.semantics.diagnostics));
			ASSERT_TRUE(bad_wrapping_inline_extent.proof.checked);
			EXPECT_FALSE(bad_wrapping_inline_extent.proof.complete);
		}

		// `defer` declared outside `wrapping` must still check overflow even when exited inside `wrapping`.
		{
			ProvedSource bad_defer_wrapping = Prove(R"rhn(
u8 f(u8 x) {
    u8 y = x;
    defer { y = y + 1; }
    wrapping {
        return y;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_defer_wrapping.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_defer_wrapping.semantics.diagnostics));
			ASSERT_TRUE(bad_defer_wrapping.proof.checked);
			EXPECT_FALSE(bad_defer_wrapping.proof.complete);

			ProvedSource ok_defer_wrapping = Prove(R"rhn(
u8 f(u8 x) {
    u8 y = x;
    wrapping {
        defer { y = y + 1; }
    }
    return y;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_defer_wrapping.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_defer_wrapping.semantics.diagnostics));
			ASSERT_TRUE(ok_defer_wrapping.proof.checked);
			EXPECT_TRUE(ok_defer_wrapping.proof.complete) << ProofMessages(ok_defer_wrapping);

			// `goto` jumping out of `wrapping` must still check a `defer` declared outside `wrapping`.
			ProvedSource bad_goto_defer_wrapping = Prove(R"rhn(
u8 f(u8 x) {
    u8 y = x;
    {
        defer { y = y + 1; }
        wrapping {
            goto done;
        }
    }
done:
    return y;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_goto_defer_wrapping.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_goto_defer_wrapping.semantics.diagnostics));
			ASSERT_TRUE(bad_goto_defer_wrapping.proof.checked);
			EXPECT_FALSE(bad_goto_defer_wrapping.proof.complete);
		}
	}

	TEST(RheniumVerificationProver, RejectsSideEffectingLoopConditionDecreasesBypass)
	{
		// Side-effecting `while` condition resetting the decreases variable must be rejected.
		{
			ProvedSource bad_while = Prove(R"rhn(
bool bump(out u64 x) {
    x = 10;
    return true;
}
void inf_while() {
    u64 x = 10;
    while (bump(x))
    decreases x
    {
        if (x > 0) { x -= 1; }
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_while.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_while.semantics.diagnostics));
			ASSERT_TRUE(bad_while.proof.checked);
			EXPECT_FALSE(bad_while.proof.complete);
		}

		// Side-effecting `for` condition resetting the decreases variable (including `continue`) must fail.
		{
			ProvedSource bad_for = Prove(R"rhn(
bool bump(out u64 x) {
    x = 10;
    return true;
}
void inf_for(bool flag) {
    for (u64 x = 10; bump(x); x -= 1)
    decreases x
    {
        if (flag) { continue; }
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_for.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_for.semantics.diagnostics));
			ASSERT_TRUE(bad_for.proof.checked);
			EXPECT_FALSE(bad_for.proof.complete);
		}

		// Side-effecting condition mutating a slice element used in `decreases` must be rejected.
		{
			ProvedSource bad_slice_cond = Prove(R"rhn(
bool reset_elem(u64[] s) requires s.len >= 1 {
    s[0] = 5;
    return true;
}
void inf_slice(u64[] s)
requires s.len >= 1
{
    while (reset_elem(s))
    decreases s[0]
    {
        if (s[0] > 0) { s[0] -= 1; }
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_slice_cond.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_slice_cond.semantics.diagnostics));
			ASSERT_TRUE(bad_slice_cond.proof.checked);
			EXPECT_FALSE(bad_slice_cond.proof.complete);
		}

		// Pure loop conditions with valid decreases must continue to prove cleanly.
		{
			ProvedSource ok_loops = Prove(R"rhn(
u64 countdown(u64 n) {
    u64 x = n;
    while (x > 0)
    decreases x
    {
        x -= 1;
    }
    u64 sum = 0;
    for (u64 i = 0; i < n; i++)
    invariant i <= n
    decreases n - i
    {
        wrapping { sum = sum + 1; }
    }
    return x + sum;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_loops.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_loops.semantics.diagnostics));
			ASSERT_TRUE(ok_loops.proof.checked);
			EXPECT_TRUE(ok_loops.proof.complete) << ProofMessages(ok_loops);
		}
	}

	TEST(RheniumVerificationProver, SoundWideIntegerWrappingAndShifts)
	{
		// Unsigned wrapping above 64 bits must not stay negative in interval/SMT domain.
		{
			ProvedSource bad_u128_sub = Prove(R"rhn(
void bad() {
    wrapping {
        u128 x = 0u128 - 1u128;
        assert x <= 5;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_u128_sub.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_u128_sub.semantics.diagnostics));
			ASSERT_TRUE(bad_u128_sub.proof.checked);
			EXPECT_FALSE(bad_u128_sub.proof.complete);

			ProvedSource bad_u128_neg = Prove(R"rhn(
void bad() {
    wrapping {
        u128 a = 1u128;
        u128 x = -a;
        assert x <= 5;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_u128_neg.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_u128_neg.semantics.diagnostics));
			ASSERT_TRUE(bad_u128_neg.proof.checked);
			EXPECT_FALSE(bad_u128_neg.proof.complete);

			ProvedSource bad_u128_cast = Prove(R"rhn(
void bad() {
    wrapping {
        u128 x = u128(i64(-1));
        assert x <= 5;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_u128_cast.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_u128_cast.semantics.diagnostics));
			ASSERT_TRUE(bad_u128_cast.proof.checked);
			EXPECT_FALSE(bad_u128_cast.proof.complete);
		}

		// `u127` addition overflow must not be masked by signed 128-bit overflow in `BinaryResultFits`.
		{
			ProvedSource bad_u127_add = Prove(R"rhn(
u127 bad() {
    u127 a = u127(1) << 126;
    return a + a;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_u127_add.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_u127_add.semantics.diagnostics));
			ASSERT_TRUE(bad_u127_add.proof.checked);
			EXPECT_FALSE(bad_u127_add.proof.complete);
		}

		// Wide shifts (`u128`, `u256`, `i128`) must prove cleanly without C++ UB.
		{
			ProvedSource ok_wide_shifts = Prove(R"rhn(
u128 wide_shifts() {
    u128 a = u128(1) << 64;
    u128 b = (u128(1) << 100) >> 100;
    u256 c = (u256(1) << 200) >> 200;
    i128 d = i128(-1) >> 64u32;
    i128 e = i128(-1) >> 127u32;
    _ = b;
    _ = c;
    _ = d;
    _ = e;
    return a;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_wide_shifts.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_wide_shifts.semantics.diagnostics));
			ASSERT_TRUE(ok_wide_shifts.proof.checked);
			EXPECT_TRUE(ok_wide_shifts.proof.complete) << ProofMessages(ok_wide_shifts);
		}
	}

	TEST(RheniumVerificationProver, LoopBackEdgeInvalidatesStaleIntervalRelationAndCongruence)
	{
		// Negative: variable modified on loop back-edge must NOT retain stale 1st-iteration value.
		{
			ProvedSource stale_iv = Prove(R"rhn(
void bad_stale_loop_val(usize n) {
    u64 x = 0;
    for (usize i = 0; i < n; i++)
    decreases n - i
    {
        assert x == 0;
        x = 5;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(stale_iv.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(stale_iv.semantics.diagnostics));
			ASSERT_TRUE(stale_iv.proof.checked);
			EXPECT_FALSE(stale_iv.proof.complete);
		}

		// Negative: relation `a <= b` true on 1st iteration but broken on back-edge MUST be rejected.
		{
			ProvedSource stale_rel = Prove(R"rhn(
void bad_stale_relation(usize n)
requires n <= 100
{
    u64 a = 0;
    u64 b = 1;
    for (usize i = 0; i < n; i++)
    invariant a <= 200
    invariant b <= 200
    decreases n - i
    {
        assert a <= b;
        a = a + 2;
        b = b + 1;
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(stale_rel.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(stale_rel.semantics.diagnostics));
			ASSERT_TRUE(stale_rel.proof.checked);
			EXPECT_FALSE(stale_rel.proof.complete);
		}

		// Negative: congruence parity broken on back-edge MUST NOT keep stale `x % 2 == 0` / strict gap.
		{
			ProvedSource stale_cong = Prove(R"rhn(
void bad_stale_congruence(const u8[] buf, bool flip)
requires buf.len % 4 == 0
{
    usize i = 0;
    while (i < buf.len)
    invariant i <= buf.len
    decreases buf.len - i
    {
        u8 v = buf[i + 3];
        _ = v;
        if (flip) {
            i = i + 1;
        } else if (i + 4 <= buf.len) {
            i = i + 4;
        } else {
            i = buf.len;
        }
    }
}
)rhn");
			ASSERT_FALSE(HasErrors(stale_cong.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(stale_cong.semantics.diagnostics));
			ASSERT_TRUE(stale_cong.proof.checked);
			EXPECT_FALSE(stale_cong.proof.complete);
		}

		// Positive: preserved 4-byte congruence stride proves modulo-4 slot & in-bounds access.
		{
			ProvedSource good_stride = Prove(R"rhn(
u8 good_stride_loop(const u8[] buf)
requires buf.len <= 1024
{
    u8[1] slot;
    u8 acc = 0;
    usize i = 0;
    while (i + 4 <= buf.len)
    invariant i <= buf.len
    invariant i % 4 == 0
    decreases buf.len - i
    {
        slot[i % 4] = buf[i];
        wrapping {
            acc = acc + buf[i] + buf[i + 1] + buf[i + 2] + buf[i + 3];
        }
        i = i + 4;
    }
    return acc;
}
)rhn");
			ASSERT_FALSE(HasErrors(good_stride.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(good_stride.semantics.diagnostics));
			ASSERT_TRUE(good_stride.proof.checked);
			EXPECT_TRUE(good_stride.proof.complete) << ProofMessages(good_stride);
		}
	}

	TEST(RheniumVerificationProver, BranchJoinSoundnessAcrossMultiChunkCowTables)
	{
		// Build a module with >70 distinct local variables spanning multiple 64-slot CowTable chunks.
		// Chunk 0 variables stay untouched across `if/else` (testing shared-chunk fast-skip),
		// while a late variable in chunk 1 diverges across branches (must join soundly!).
		auto make_multi_chunk_source = [](const std::string& assertion)
		{
			std::string src = "u64 multi_chunk(bool cond, const u8[] arr)\n"
			                  "requires arr.len == 50\n"
			                  "{\n";
			for (int i = 0; i < 72; ++i)
				src += "    u64 v" + std::to_string(i) + " = " + std::to_string(i + 1) + ";\n";
			src += "    u64 x = 1;\n"
			       "    if (cond) {\n"
			       "        x = 2;\n"
			       "        v70 = 4;\n"
			       "    } else {\n"
			       "        x = 100;\n"
			       "        v70 = 8;\n"
			       "    }\n"
			       "    " + assertion + "\n"
			       "    return v0 + v70 + x + u64(arr[0]);\n"
			       "}\n";
			return src;
		};

		// Negative: diverged `x` in [2, 100] must NOT satisfy `x <= 50` or `arr[usize(x)]`.
		{
			ProvedSource bad_bound = Prove(make_multi_chunk_source("assert x <= 50;"));
			ASSERT_FALSE(HasErrors(bad_bound.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_bound.semantics.diagnostics));
			ASSERT_TRUE(bad_bound.proof.checked);
			EXPECT_FALSE(bad_bound.proof.complete);

			ProvedSource bad_idx = Prove(make_multi_chunk_source("u8 b = arr[usize(x)]; _ = b;"));
			ASSERT_FALSE(HasErrors(bad_idx.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_idx.semantics.diagnostics));
			ASSERT_TRUE(bad_idx.proof.checked);
			EXPECT_FALSE(bad_idx.proof.complete);
		}

		// Negative: relational ordering holding on only one branch MUST NOT survive join.
		{
			ProvedSource bad_rel_join = Prove(R"rhn(
void bad_rel_join(bool cond, u64 a, u64 b) {
    u64 x = a;
    u64 y = b;
    if (cond) {
        if (x > y) {
            u64 t = x;
            x = y;
            y = t;
        }
    }
    assert x <= y;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_rel_join.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_rel_join.semantics.diagnostics));
			ASSERT_TRUE(bad_rel_join.proof.checked);
			EXPECT_FALSE(bad_rel_join.proof.complete);
		}

		// Positive: untouched chunk-0 var `v0 == 1`, diverged chunk-1 `v70` in [4, 8] & even,
		// and `x` in [2, 100] all join soundly.
		{
			ProvedSource ok_join = Prove(make_multi_chunk_source(
				"assert v0 == 1 && v70 >= 4 && v70 <= 8 && v70 % 2 == 0 && x >= 2 && x <= 100;"
			));
			ASSERT_FALSE(HasErrors(ok_join.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_join.semantics.diagnostics));
			ASSERT_TRUE(ok_join.proof.checked);
			EXPECT_TRUE(ok_join.proof.complete) << ProofMessages(ok_join);
		}
	}

	TEST(RheniumVerificationProver, AliasingSliceMutationAndSpecCallInvalidation)
	{
		// Negative (NO spec functions in module): mutating `a[i]` MUST invalidate stale `a[j]`
		// when `i` and `j` may alias (exercises m_any_spec_call == false path + element_facts).
		{
			ProvedSource bad_alias = Prove(R"rhn(
void bad_slice_alias(u64[] a, usize i, usize j)
requires i < a.len && j < a.len
requires a[j] == 0
{
    a[i] = 99;
    assert a[j] == 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_alias.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_alias.semantics.diagnostics));
			ASSERT_TRUE(bad_alias.proof.checked);
			EXPECT_FALSE(bad_alias.proof.complete);
		}

		// Positive: when `i != j` is proved, mutating `a[i]` preserves `a[j] == 0`.
		{
			ProvedSource ok_distinct = Prove(R"rhn(
void ok_slice_distinct(u64[] a, usize i, usize j)
requires i < a.len && j < a.len && i < j
requires a[j] == 0
{
    a[i] = 99;
    assert a[j] == 0;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_distinct.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_distinct.semantics.diagnostics));
			ASSERT_TRUE(ok_distinct.proof.checked);
			EXPECT_TRUE(ok_distinct.proof.complete) << ProofMessages(ok_distinct);
		}

		// Negative (WITH spec function): mutating slice `a[0]` MUST invalidate cached `SpecCall`
		// fact about `first_elem(a)` (exercises kFlagHasSpecCall / m_any_spec_call == true!).
		{
			ProvedSource bad_spec = Prove(R"rhn(
spec u64 first_elem(const u64[] a)
requires a.len >= 1
{
    return a[0];
}

void bad_spec_invalidation(u64[] a)
requires a.len >= 1
requires first_elem(a) == 7
{
    a[0] = 42;
    assert first_elem(a) == 7;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_spec.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_spec.semantics.diagnostics));
			ASSERT_TRUE(bad_spec.proof.checked);
			EXPECT_FALSE(bad_spec.proof.complete);
		}
	}

	TEST(RheniumVerificationProver, DependsOnBloomFilterCollisionStress)
	{
		// Create 80 distinct local variables (guaranteed hash collisions mod 64 in TermArena's
		// 64-bit place-dependency bloom filter!). Mutating `p_k` MUST invalidate compound facts
		// referencing `p_k` (zero false negatives) while preserving facts on every other variable.
		std::string base = "u64 bloom_stress(u64 unknown_val) {\n";
		for (int i = 0; i < 80; ++i)
			base += "    u64 p" + std::to_string(i) + " = 10;\n";
		base += "    u64 s5 = p5 + 1;\n"
		        "    u64 s69 = p69 + 1;\n"
		        "    assert s5 == 11 && s69 == 11;\n"
		        "    p5 = unknown_val;\n";

		// Negative: after mutating `p5`, asserting `p5 == 10` MUST fail.
		{
			ProvedSource bad = Prove(base + "    assert p5 == 10;\n    return s69;\n}\n");
			ASSERT_FALSE(HasErrors(bad.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad.semantics.diagnostics));
			ASSERT_TRUE(bad.proof.checked);
			EXPECT_FALSE(bad.proof.complete);
		}

		// Positive: every non-mutated variable (including mod-64 colliding `p69`) keeps its fact!
		{
			ProvedSource ok = Prove(
				base + "    assert p0 == 10 && p69 == 10 && p79 == 10 && s69 == 11;\n"
				       "    return p69 + s69;\n}\n"
			);
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
			ASSERT_TRUE(ok.proof.checked);
			EXPECT_TRUE(ok.proof.complete) << ProofMessages(ok);
		}
	}

	TEST(RheniumVerificationProver, IntegerBoundaryNarrowingConvertWrappingAndDiamondDag)
	{
		// Negative integer boundary checks: INT64_MAX+1, INT64_MIN negation/underflow,
		// UINT64_MAX+1, usize underflow, shift overflow, div-by-zero, rem-by-zero.
		const std::vector<std::string> must_reject = {
			"i64 f(i64 x) { return x + 1i64; }\n",
			"i64 f(i64 x) { return -x; }\n",
			"i64 f(i64 x) requires x <= 0i64 { return x - 1i64; }\n",
			"u64 f(u64 x) { return x + 1u64; }\n",
			"usize f(usize x) { return x - 1usize; }\n",
			"u64 f(u32 s) requires s <= 64u32 { return 1u64 << s; }\n",
			"i64 f(u32 s) requires s <= 63u32 { return 1i64 << s; }\n",
			"u64 f(u64 a, u64 d) { return a / d; }\n",
			"u64 f(u64 a, u64 d) { return a % d; }\n",
			// Wrapping add MUST NOT be treated as exact affine `u32(a) + 1`.
			R"rhn(
void bad_wrapping_affine(u8 a) {
    u8 x = 0u8;
    wrapping { x = a + 1u8; }
    assert u32(x) == u32(a) + 1u32;
}
)rhn",
			// Narrowing convert after mutation: `u8(x)` when `x` may be 300 MUST NOT unwrap to `x`.
			R"rhn(
void bad_narrowing_after_mutate(bool big) {
    u64 x = 100u64;
    u8 a = u8(x);
    assert u64(a) == x;
    if (big) { x = 300u64; }
    u8 b = 0u8;
    wrapping { b = u8(x); }
    assert u64(b) == x;
}
)rhn",
		};
		for (std::size_t idx = 0; idx < must_reject.size(); ++idx)
		{
			ProvedSource res = Prove(must_reject[idx]);
			ASSERT_FALSE(HasErrors(res.parsed.diagnostics)) << "case " << idx;
			ASSERT_FALSE(HasErrors(res.semantics.diagnostics)) << "case " << idx;
			ASSERT_TRUE(res.proof.checked) << "case " << idx;
			EXPECT_FALSE(res.proof.complete) << "case " << idx << " unexpectedly proved!";
		}

		// Positive: guarded boundaries, narrowing convert after interval refinement,
		// scaled quotient comparison (kFlagHasConstDivide), and deep diamond DAG affine terms.
		{
			ProvedSource ok = Prove(R"rhn(
u64 guarded_boundaries(i64 si, u64 ui, usize us, u32 sh, u64 d)
requires si < 9223372036854775807i64 && si > -9223372036854775807i64
requires ui < 18446744073709551615u64
requires us > 0usize
requires sh < 64u32
requires d > 0u64
{
    i64 s1 = si + 1i64;
    i64 s2 = -si;
    u64 u1 = ui + 1u64;
    usize u2 = us - 1usize;
    u64 sh1 = 1u64 << sh;
    u64 q = ui / d;
    u64 r = ui % d;
    _ = s1;
    _ = s2;
    _ = u2;
    _ = sh1;
    _ = q;
    _ = r;
    if (ui <= 200u64) {
        u8 narrow = u8(ui);
        assert u64(narrow) == ui;
    }
    return u1;
}

void scaled_quotient_order(u64 a, u64 b)
requires a <= b && b <= 1000000u64
{
    u64 qa = (a / 4u64) * 4u64;
    u64 qb = (b / 4u64) * 4u64;
    assert qa <= qb;
}

u64 diamond_dag_affine(u64 x)
requires x <= 1000u64
{
    u64 t1 = x + x;
    u64 t2 = t1 + t1;
    u64 t3 = t2 + t2;
    u64 t4 = t3 + t3;
    u64 t5 = t4 + t4;
    u64 t6 = t5 + t5;
    u64 t7 = t6 + t6;
    u64 t8 = t7 + t7;
    u64 t9 = t8 + t8;
    u64 t10 = t9 + t9;
    u64 t11 = t10 + t10;
    u64 t12 = t11 + t11;
    assert t12 <= 4096000u64;
    assert t12 == t11 + t11;
    return t12;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok.semantics.diagnostics));
			ASSERT_TRUE(ok.proof.checked);
			EXPECT_TRUE(ok.proof.complete) << ProofMessages(ok);
		}
	}

	TEST(RheniumVerificationProver, MinimalTcbCertificateDeterminismAcrossRunsAndThreads)
	{
		const std::string src = R"rhn(
u64 sum_pairs(const u8[] data)
requires data.len <= 1024
{
    u64 total = 0;
    usize i = 0;
    while (i + 2 <= data.len)
    invariant i <= data.len
    invariant total <= u64(i) * 255u64
    decreases data.len - i
    {
        u64 d0 = u64(data[i]);
        u64 d1 = u64(data[i + 1]);
        i = i + 2;
        total = total + d0 + d1;
    }
    return total;
}

u64 clamp_range(u64 x, u64 lo, u64 hi)
requires lo <= hi
ensures result >= lo && result <= hi
{
    if (x < lo) { return lo; }
    if (x > hi) { return hi; }
    return x;
}

u8 bounded_lookup(const u8[] tbl, u64 key)
requires tbl.len >= 16 && tbl.len <= 256
{
    u64 idx = key & 15u64;
    return tbl[usize(idx)];
}

u64 mixed_branch_join(bool flag, u64 a)
requires a <= 100u64
ensures result <= 200u64
{
    u64 r = a;
    if (flag) {
        r = r + 50u64;
    } else {
        r = r + 100u64;
    }
    return r;
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_TRUE(parsed.module);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));
		VerificationBuildResult ir = BuildVerificationIR(*parsed.module, sem);
		ASSERT_TRUE(ir.diagnostics.empty());

		auto run_strict = [&](unsigned threads) -> std::vector<std::uint8_t>
		{
			ProofOptions opts;
			opts.strict_kernel = true;
			opts.max_threads   = threads;
			VerificationProofResult pr = ProveVerificationIR(ir.module, opts);
			EXPECT_TRUE(pr.checked);
			EXPECT_TRUE(pr.supported);
			EXPECT_TRUE(pr.complete);
			EXPECT_EQ(pr.unresolved_count, 0u);
			KernelVerifyOptions kopts;
			kopts.strict_kernel = true;
			KernelVerifyResult kr = VerifyProofCertificate(ir.module, pr.certificate, kopts);
			EXPECT_EQ(kr.rejected_obligations, 0u);
			EXPECT_EQ(kr.domain_step_present, 0u);
			EXPECT_GT(kr.elementary_verified, 0u);
			return SerializeProofCertificate(pr.certificate);
		};

		const std::vector<std::uint8_t> cert_1a = run_strict(1);
		const std::vector<std::uint8_t> cert_1b = run_strict(1);
		const std::vector<std::uint8_t> cert_4  = run_strict(4);
		ASSERT_FALSE(cert_1a.empty());
		EXPECT_EQ(cert_1a, cert_1b) << "Repeated single-thread runs produced different .rhcert bytes!";
		EXPECT_EQ(cert_1a, cert_4) << "Single-thread vs 4-thread runs produced different .rhcert bytes!";
	}

	TEST(RheniumVerificationProver, NestedFloatConditionalQueryFrameIsolationAndSpecLengthInvalidation)
	{
		// Regression: length bounds keyed by a SpecCall
		// (`less_than_length`, `at_most_length`, `minimum_lengths`) MUST be invalidated
		// when the underlying slice region is mutated.
		{
			ProvedSource bad_spec_len = Prove(R"rhn(
spec usize first_idx(const usize[] a)
requires a.len >= 1
{
    return a[0];
}

void bad_spec_length_stale(usize[] a, const u8[] b, usize n)
requires a.len >= 1
requires first_idx(a) < b.len
{
    a[0] = n;
    assert first_idx(a) < b.len;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_spec_len.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_spec_len.semantics.diagnostics));
			ASSERT_TRUE(bad_spec_len.proof.checked);
			EXPECT_FALSE(bad_spec_len.proof.complete);
		}

		// Regression: evaluating a branching
		// float helper (`TermOperation::Conditional` inside `EvaluateFloatTerm`, which
		// builds refined `then_facts`/`else_facts` and enters nested `BeginProofQuery`
		// frames while an outer `ProofQueryCache` is live!) MUST NOT corrupt outer
		// relation caches, edge indices, or allow false subtraction/ordering proofs!
		{
			ProvedSource bad_nested_float = Prove(R"rhn(
float64 pick_float(u64 a, u64 b)
requires a <= 1000 && b <= 1000
{
    if (a < b) {
        return 0.0;
    } else {
        return float64(a - b);
    }
}

u64 bad_after_float_cond(u64 a, u64 b)
requires a <= 1000 && b <= 1000
{
    float64 f = pick_float(a, b);
    bool cmp = f < float64(a);
    u64 pick = cmp ? 1u64 : 2u64;
    assert pick <= 5u64;
    // `a >= b` holds ONLY inside the `else` arm of `pick_float`, NOT here!
    return a - b;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_nested_float.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_nested_float.semantics.diagnostics));
			ASSERT_TRUE(bad_nested_float.proof.checked);
			EXPECT_FALSE(bad_nested_float.proof.complete);
		}

		// Positive companion: with `a >= b` guarded, both `pick_float` and `a - b` prove cleanly.
		{
			ProvedSource ok_nested_float = Prove(R"rhn(
float64 pick_float_ok(u64 a, u64 b)
requires a <= 1000 && b <= 1000
{
    if (a < b) {
        return 0.0;
    } else {
        return float64(a - b);
    }
}

u64 ok_after_float_cond(u64 a, u64 b)
requires a <= 1000 && b <= 1000 && a >= b
{
    float64 f = pick_float_ok(a, b);
    bool cmp = f < 1001.0;
    u64 pick = cmp ? 1u64 : 2u64;
    assert pick <= 5u64;
    return a - b;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_nested_float.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_nested_float.semantics.diagnostics));
			ASSERT_TRUE(ok_nested_float.proof.checked);
			EXPECT_TRUE(ok_nested_float.proof.complete) << ProofMessages(ok_nested_float);
		}

		// Regression: congruence-tightened interval MUST
		// still propagate across a single `less_equal` edge on subsequent reductions.
		{
			ProvedSource ok_cong_prop = Prove(R"rhn(
void cong_propagates_le(u64 x, u64 y)
requires x >= 1 && x <= 10 && x % 4 == 0 && x <= y
{
    assert y >= 4;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_cong_prop.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_cong_prop.semantics.diagnostics));
			ASSERT_TRUE(ok_cong_prop.proof.checked);
			EXPECT_TRUE(ok_cong_prop.proof.complete) << ProofMessages(ok_cong_prop);
		}
	}

	TEST(RheniumVerificationProver, MemoryFactAndForallBoundInvalidationOnWrites)
	{
		auto has_unproved_kind = [](const VerificationProofResult& proof,
		                            VerificationObligationKind     kind) -> bool
		{
			for (const VerificationObligationOutcome& o: proof.outcomes)
				if (o.kind == kind && !o.proved)
					return true;
			return false;
		};

		// Regression (direct store path):
		// `ensures a[0] < 10` stores `Element(a, 0)` facts in `intervals`; a subsequent
		// write `a[0] = 250` MUST invalidate those facts so `needs_small(a)` fails on
		// `RequiresClause`.
		{
			ProvedSource bad_store = Prove(R"rhn(
void set_small(u8[] a)
requires a.len == 1
ensures a[0] < 10
{ a[0] = 5; }

u8 needs_small(u8[] a)
requires a.len == 1
requires a[0] < 10
{ return a[0]; }

u8 bad(u8[] a)
requires a.len == 1
{
    set_small(a);
    a[0] = 250;
    return needs_small(a);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_store.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_store.semantics.diagnostics));
			ASSERT_TRUE(bad_store.proof.checked);
			EXPECT_FALSE(bad_store.proof.complete);
			EXPECT_TRUE(has_unproved_kind(
				bad_store.proof,
				VerificationObligationKind::RequiresClause
			));
		}

		// Regression (call WriteRegion effect path):
		// a second callee that writes `a` MUST invalidate `Element(a, 0)` facts learned
		// from `set_small(a)` so `needs_small(a)` fails on `RequiresClause`.
		{
			ProvedSource bad_call = Prove(R"rhn(
void set_small(u8[] a)
requires a.len == 1
ensures a[0] < 10
{ a[0] = 5; }

void set_large(u8[] a)
requires a.len == 1
{ a[0] = 250; }

u8 needs_small(u8[] a)
requires a.len == 1
requires a[0] < 10
{ return a[0]; }

u8 bad_call(u8[] a)
requires a.len == 1
{
    set_small(a);
    set_large(a);
    return needs_small(a);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_call.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_call.semantics.diagnostics));
			ASSERT_TRUE(bad_call.proof.checked);
			EXPECT_FALSE(bad_call.proof.complete);
			EXPECT_TRUE(has_unproved_kind(
				bad_call.proof,
				VerificationObligationKind::RequiresClause
			));
		}

		// Positive control for P0-A: without any intervening write to `a`,
		// `ensures a[0] < 10` proves `needs_small(a)` completely.
		{
			ProvedSource ok_no_write = Prove(R"rhn(
void set_small(u8[] a)
requires a.len == 1
ensures a[0] < 10
{ a[0] = 5; }

u8 needs_small(u8[] a)
requires a.len == 1
requires a[0] < 10
{ return a[0]; }

u8 ok_call(u8[] a)
requires a.len == 1
{
    set_small(a);
    return needs_small(a);
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_no_write.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_no_write.semantics.diagnostics));
			ASSERT_TRUE(ok_no_write.proof.checked);
			EXPECT_TRUE(ok_no_write.proof.complete) << ProofMessages(ok_no_write);
		}

		// Positive non-aliasing control for P0-A: writing a `noalias` slice `b`
		// preserves `Element(a, 0)` facts learned from `set_small(a)`.
		{
			ProvedSource ok_disjoint = Prove(R"rhn(
void set_small(u8[] a)
requires a.len == 1
ensures a[0] < 10
{ a[0] = 5; }

u8 needs_small(u8[] a)
requires a.len == 1
requires a[0] < 10
{ return a[0]; }

u8 ok_disjoint(noalias u8[] a, noalias u8[] b)
requires a.len == 1 && b.len == 1
{
    set_small(a);
    b[0] = 250;
    return needs_small(a);
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_disjoint.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_disjoint.semantics.diagnostics));
			ASSERT_TRUE(ok_disjoint.proof.checked);
			EXPECT_TRUE(ok_disjoint.proof.complete) << ProofMessages(ok_disjoint);
		}

		// Regression (SpecCall in forall bound):
		// mutating `a[0]` changes `first_idx(a)`, so `forall (i in 0..first_idx(a)) i < k`
		// MUST be invalidated and fail!
		{
			ProvedSource bad_bound_spec = Prove(R"rhn(
spec usize first_idx(const usize[] a)
requires a.len >= 1
{ return a[0]; }

void bad_bound(usize[] a, usize n, usize k)
requires a.len >= 1
requires forall (usize i in 0..first_idx(a)) i < k
{
    a[0] = n;
    assert forall (usize i in 0..first_idx(a)) i < k;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_bound_spec.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_bound_spec.semantics.diagnostics));
			ASSERT_TRUE(bad_bound_spec.proof.checked);
			EXPECT_FALSE(bad_bound_spec.proof.complete);
		}

		// Regression (Element in forall bound):
		// mutating `a[0]` changes `a[0]`, so `forall (i in 0..a[0]) i < k` MUST fail!
		{
			ProvedSource bad_bound_elem = Prove(R"rhn(
void bad_bound_elem(usize[] a, usize n, usize k)
requires a.len >= 1
requires forall (usize i in 0..a[0]) i < k
{
    a[0] = n;
    assert forall (usize i in 0..a[0]) i < k;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_bound_elem.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(bad_bound_elem.semantics.diagnostics));
			ASSERT_TRUE(bad_bound_elem.proof.checked);
			EXPECT_FALSE(bad_bound_elem.proof.complete);
		}

		// Positive control for P0-B: without writing `a`, the `forall` with `first_idx(a)`
		// upper bound still proves cleanly.
		{
			ProvedSource ok_bound_spec = Prove(R"rhn(
spec usize first_idx(const usize[] a)
requires a.len >= 1
{ return a[0]; }

void ok_bound(const usize[] a, usize k)
requires a.len >= 1
requires forall (usize i in 0..first_idx(a)) i < k
{
    assert forall (usize i in 0..first_idx(a)) i < k;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_bound_spec.parsed.diagnostics));
			ASSERT_FALSE(HasErrors(ok_bound_spec.semantics.diagnostics));
			ASSERT_TRUE(ok_bound_spec.proof.checked);
			EXPECT_TRUE(ok_bound_spec.proof.complete) << ProofMessages(ok_bound_spec);
		}
	}
}  // namespace
