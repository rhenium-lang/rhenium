#include "Lexer.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium::Native;

	struct CheckedSource
	{
		TokenBuffer   token_buffer;
		ParseResult   parse_result;
		SemanticModel semantics;
	};

	CheckedSource Check(std::string source, bool strict_proofs = true)
	{
		CheckedSource result;
		result.token_buffer = Lexer(std::move(source)).Lex();
		result.parse_result = Parser(result.token_buffer).ParseModule();
		if (result.parse_result.module && !HasErrors(result.token_buffer.diagnostics)
		    && !HasErrors(result.parse_result.diagnostics))
		{
			result.semantics = TypeChecker().Check(*result.parse_result.module);
			if (!HasErrors(result.semantics.diagnostics))
			{
				Prover().Prove(*result.parse_result.module, result.semantics, strict_proofs);
			}
		}
		return result;
	}

	bool HasPhase(const std::vector<Diagnostic>& diagnostics, DiagnosticPhase phase)
	{
		for (const Diagnostic& diagnostic: diagnostics)
			if (diagnostic.phase == phase)
				return true;
		return false;
	}

	TEST(NativeSemantics, RejectsImplicitIntegerPromotions)
	{
		CheckedSource checked = Check(R"rhn(
u16 bad(u8 narrow, u16 wide) {
    return narrow + wide;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(NativeSemantics, ContextualizesUntypedLiteralsWithoutPromotingValues)
	{
		CheckedSource checked = Check(R"rhn(
u6 sextet(u8 byte) {
    const u6 low = u6(byte & 63u8);
    return low;
}

i32 main() {
    var u8 count = 1;
    count += 2;
    return i32(count);
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.token_buffer.diagnostics));
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(NativeSemantics, ContractDischargesArrayIndexObligation)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0usize];
}
)rhn",
			true
		);
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_FALSE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, GuardIntroducesAProofFact)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 at(const u8[] input, usize position) {
    guard position < input.len else {
        return 0u8;
    }
    return input[position];
}
)rhn",
			true
		);
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(NativeSemantics, RejectsUnprovenIndex)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 unchecked(const u8[] input, usize position) {
    return input[position];
}
)rhn",
			true
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, RejectsRawPointerAccessOutsideTheProvedSubset)
	{
		CheckedSource checked = Check(R"rhn(
u8 read(const u8* pointer) {
    return *pointer;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, RequiresIsAProvedCallerObligation)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 first(const u8[] input)
requires input.len > 0usize
{
    return input[0usize];
}

const u8[0] empty = b"";

i32 main() {
    return i32(first(empty));
}
)rhn",
			true
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, LoopInvariantMustHoldAtEntry)
	{
		CheckedSource checked = Check(
			R"rhn(
i32 count(u8 limit) {
    var u8 index = 0u8;
    while (index < limit)
    invariant index < limit
    {
        index += 1u8;
    }
    return i32(index);
}
)rhn",
			true
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, RangeForDoesNotReuseFirstIterationFacts)
	{
		CheckedSource checked = Check(R"rhn(
void copy_bad(const u8[] source, u8[] destination) {
    var usize index = 0;
    for (u8 byte in source) {
        destination[index] = byte;
        index += 1;
    }
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, WhileConditionIsProvedForEveryIteration)
	{
		CheckedSource checked = Check(R"rhn(
u8 scan_bad(const u8[] input)
requires input.len > 0
{
    var usize index = 0;
    while (input[index] != 0u8) {
        index += 1;
    }
    return input[0];
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, RejectsVariableShadowingThatWouldAmbiguateProofFacts)
	{
		CheckedSource checked = Check(R"rhn(
i32 shadow(usize index) {
    if (index == 0) {
        const usize index = 0;
        return i32(index);
    }
    return 1;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(NativeSemantics, OutCallInvalidatesTheWrittenValue)
	{
		CheckedSource checked = Check(R"rhn(
extern void change(out usize value);

u8 read_bad(const u8[] input)
requires input.len > 0
{
    var usize index = 0;
    change(index);
    return input[index];
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, AugmentedDivisionCarriesTheSameProofObligation)
	{
		CheckedSource checked = Check(R"rhn(
u32 divide_bad(u32 divisor) {
    var u32 value = 8;
    value /= divisor;
    return value;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, FunctionResultIsNotMistakenForAConversion)
	{
		CheckedSource checked = Check(R"rhn(
extern usize choose(usize hint);

u8 read_bad(const u8[] input)
requires input.len > 0
{
    return input[choose(0)];
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(NativeSemantics, RejectsSliceReturnUntilEscapeProofAndAbiLandTogether)
	{
		CheckedSource checked = Check(R"rhn(
const u8[] identity(const u8[] input) {
    return input;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(NativeSemantics, ProvesContractCallsThroughSimplePureLengthHelpers)
	{
		CheckedSource checked = Check(R"rhn(
usize needed(usize count)
requires count < usize.max
{
    return count + 1;
}

u8 last(const u8[] input)
requires input.len >= needed(2)
{
    return input[2];
}

const u8[3] data = b"abc";

i32 main() {
    return i32(last(data));
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}
}  // namespace
