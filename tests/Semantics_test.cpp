#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	struct CheckedSource
	{
		ParseResult   parse_result;
		SemanticModel semantics;
	};

	CheckedSource Check(std::string source)
	{
		CheckedSource result;
		result.parse_result = Parser(source).ParseModule();
		if (result.parse_result.module && !HasErrors(result.parse_result.diagnostics))
		{
			result.semantics = TypeChecker().Check(*result.parse_result.module);
			if (!HasErrors(result.semantics.diagnostics))
			{
				Prover().Prove(*result.parse_result.module, result.semantics);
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

	TEST(RheniumSemantics, RejectsImplicitIntegerPromotions)
	{
		CheckedSource checked = Check(R"rhn(
u16 bad(u8 narrow, u16 wide) {
    return narrow + wide;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, HostedIoAcceptsOnlyByteSequences)
	{
		CheckedSource accepted = Check(R"rhn(
const u8[5] text = b"hello";
void show_mutable(u8[] text) {
    print(text);
}
i32 main() {
    var u8[5] mutable_text = b"hello";
    show_mutable(mutable_text);
    print(text);
    eprint(b"error");
    return write_stdout(text) == 5isize ? 0i32 : 1i32;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));

		CheckedSource rejected = Check(R"rhn(
i32 main() {
    print(7u8);
    return 0i32;
}
)rhn");
		EXPECT_TRUE(HasErrors(rejected.semantics.diagnostics));
	}

	TEST(RheniumSemantics, HostedIoNamesCannotBeRedeclared)
	{
		CheckedSource function = Check(R"rhn(
void print(const u8[] text) {
}
)rhn");
		EXPECT_TRUE(HasErrors(function.semantics.diagnostics));

		CheckedSource global = Check(R"rhn(
const u8 write = 0u8;
)rhn");
		EXPECT_TRUE(HasErrors(global.semantics.diagnostics));

		CheckedSource enumeration = Check(R"rhn(
enum eprint: u8 { value }
)rhn");
		EXPECT_TRUE(HasErrors(enumeration.semantics.diagnostics));
	}

	TEST(RheniumSemantics, ChecksLookupTableRangesAndDefaults)
	{
		CheckedSource checked = Check(R"rhn(
const u8 invalid = 0x80u8;
const u8[256] inverse = lut(default = invalid) {
    b'A'..=b'Z' => 0u8..=25u8;
    b'a'..=b'z' => 26u8..=51u8;
    b'0'..=b'9' => 52u8..=61u8;
    b'+' => 62u8;
    b'/' => 63u8;
};
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, RejectsInvalidLookupTableRanges)
	{
		CheckedSource checked = Check(R"rhn(
const u8[8] bad = lut(default = 0u8) {
    1usize..=3usize => 4u8..=5u8;
    3usize => 7u8;
};
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, EnumMatchIsExhaustiveAndTerminates)
	{
		CheckedSource checked = Check(R"rhn(
enum Choice: u8 { no, yes }

i32 choose(Choice value) {
    match value {
        .no => { return 0i32; }
        .yes => { return 1i32; }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, RejectsNonexhaustiveMatch)
	{
		CheckedSource checked = Check(R"rhn(
i32 classify(u8 value) {
    match value {
        0u8 => { return 0i32; }
    }
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, MatchRangeRefinesIndexProof)
	{
		CheckedSource checked = Check(R"rhn(
const u8[4] values = b"TN42";

u8 select(u8 index) {
    match index {
        0u8..=3u8 => { return values[usize(index)]; }
        _ => { return 0u8; }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, UnsignedWidthProvesAnArrayIndex)
	{
		CheckedSource checked = Check(R"rhn(
const u8[64] values = lut(default = 7u8) {
};

u8 select(u8 byte) {
    const u6 index = u6(byte);
    return values[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, FullU64RangeMakesMatchExhaustive)
	{
		CheckedSource checked = Check(R"rhn(
u64 identity(u64 value) {
    match value {
        0u64..=u64.max => { return value; }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, ContextualizesUntypedLiteralsWithoutPromotingValues)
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
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, ContractDischargesArrayIndexObligation)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0usize];
}
)rhn"
		);
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_FALSE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, TerminatingIfIntroducesAProofFact)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 at(const u8[] input, usize position) {
    if (position >= input.len) {
        return 0u8;
    }
    return input[position];
}
)rhn"
		);
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, RejectsUnprovenIndex)
	{
		CheckedSource checked = Check(
			R"rhn(
u8 unchecked(const u8[] input, usize position) {
    return input[position];
}
)rhn"
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, RejectsRawPointerAccessOutsideTheProvedSubset)
	{
		CheckedSource checked = Check(R"rhn(
u8 read(const u8* pointer) {
    return *pointer;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, RequiresIsAProvedCallerObligation)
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
)rhn"
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, LoopInvariantMustHoldAtEntry)
	{
		CheckedSource checked = Check(
			R"rhn(
i32 count(u8 limit) {
    var u8 index = 1u8;
    while (index < limit)
    invariant index == 0u8
    {
        index += 1u8;
    }
    return i32(index);
}
)rhn"
		);
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, RangeForDoesNotReuseFirstIterationFacts)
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

	TEST(RheniumSemantics, WhileConditionIsProvedForEveryIteration)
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

	TEST(RheniumSemantics, BreakExitDoesNotInheritTheNegatedLoopCondition)
	{
		CheckedSource checked = Check(R"rhn(
u8 read_bad(const u8[] input, usize index) {
    while (index >= input.len) {
        break;
    }
    return input[index];
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, NestedLoopBreakDoesNotHideTheOuterNormalExitFact)
	{
		CheckedSource checked = Check(R"rhn(
u8 read(const u8[] input, usize index) {
    while (index >= input.len) {
        while (true) {
            break;
        }
        return 0u8;
    }
    return input[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, LoopOutWritesInvalidateTheNextCondition)
	{
		CheckedSource checked = Check(R"rhn(
extern void change(out usize value);

u8 scan_bad(const u8[] input)
requires input.len > 0usize
{
    var usize index = 0usize;
    while (input[index] != 0u8) {
        change(index);
    }
    return 0u8;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, GotoLabelJoinDiscardsMutableLocalFacts)
	{
		CheckedSource checked = Check(R"rhn(
const u8[1] data = b"x";

u8 read_bad(bool jump) {
    var usize index = 0usize;
    if (jump) {
        index = 1usize;
        goto access;
    }
access:
    return data[index];
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, GotoLabelJoinPreservesImmutableEntryContracts)
	{
		CheckedSource checked = Check(R"rhn(
u8 read(const u8[] input, usize index)
requires index < input.len
{
    goto access;
access:
    return input[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, RejectsVariableShadowingThatWouldAmbiguateProofFacts)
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

	TEST(RheniumSemantics, OutCallInvalidatesTheWrittenValue)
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

	TEST(RheniumSemantics, AugmentedDivisionCarriesTheSameProofObligation)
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

	TEST(RheniumSemantics, FunctionResultIsNotMistakenForAConversion)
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

	TEST(RheniumSemantics, RejectsSliceReturnUntilEscapeProofAndAbiLandTogether)
	{
		CheckedSource checked = Check(R"rhn(
const u8[] identity(const u8[] input) {
    return input;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, RejectsUnloweredAggregateAbiAndLocalSliceForms)
	{
		CheckedSource checked = Check(R"rhn(
u8[4] bad_return(u8[4] input) {
    const u8[] local = input;
    return input;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, ParserRejectsLocalConstWithoutAnInitializer)
	{
		CheckedSource checked = Check(R"rhn(
i32 main() {
    const u8 missing;
    return 0i32;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.parse_result.diagnostics));
	}

	TEST(RheniumSemantics, ProvesContractCallsThroughSimplePureLengthHelpers)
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
