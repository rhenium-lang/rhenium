#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <cstddef>
#include <cstdint>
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
				Prover().Prove(*result.parse_result.module, result.semantics);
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

	bool HasMessage(const SemanticModel& model, const std::string& text)
	{
		for (const Diagnostic& diagnostic: model.diagnostics)
			if (diagnostic.message.find(text) != std::string::npos)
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

	TEST(RheniumSemantics, ContextualIntegerLiteralsRetainCheckedArithmeticProofs)
	{
		CheckedSource safe = Check(R"rhn(
u32 increment(u32 value)
requires value < u32.max
{
    return value + 1;
}

bool is_gregorian_leap_year(u32 year) {
    return year % 400 == 0 || year % 4 == 0 && year % 100 != 0;
}
)rhn");
		EXPECT_FALSE(HasErrors(safe.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(safe.semantics.diagnostics));
		EXPECT_TRUE(safe.semantics.proof_complete);

		CheckedSource unsafe = Check(R"rhn(
u32 increment(u32 value) {
    return value + 1;
}
)rhn");
		EXPECT_TRUE(HasErrors(unsafe.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(unsafe.semantics.diagnostics, DiagnosticPhase::Prover));
		EXPECT_TRUE(HasMessage(unsafe.semantics, "cannot establish that `+` does not overflow"));
	}

	TEST(RheniumSemantics, UnsuffixedZeroStillExposesImpossibleUnsignedConditions)
	{
		CheckedSource checked = Check(R"rhn(
u32 impossible(u32 value) {
    if (value < 0) {
        return 1;
    }
    return 0;
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
		EXPECT_TRUE(HasMessage(checked.semantics, "condition term is provably always false"));
	}

	TEST(RheniumSemantics, HostedIoAcceptsOnlyByteSequences)
	{
		CheckedSource accepted = Check(R"rhn(
const u8[5] text = b"hello";
void show_mutable(u8[] text) {
    print(text);
}
i32 main() {
    u8[5] mutable_text = b"hello";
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

		CheckedSource allocator = Check("void calloc() {}");
		EXPECT_TRUE(HasErrors(allocator.semantics.diagnostics));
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
    const u6 index = u6(byte & 63u8);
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
    u8 count = 1;
    count += 2;
    return i32(count);
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
	}

	TEST(RheniumSemantics, RequiresProofThatOrdinaryArithmeticCannotOverflow)
	{
		CheckedSource rejected = Check(R"rhn(
usize encoded_len(usize count) {
    return ((count + 2usize) / 3usize) * 4usize;
}

u8 subtract(u8 value) { return value - 1u8; }
u8 multiply(u8 value) { return value * 2u8; }
u8 shift(u8 value) { return value << 1u8; }
u8 narrow(u16 value) { return u8(value); }
u64 narrow_wide_bits(u65 value) { return u64(value.bits[0usize..65usize]); }
i8 divide(i8 left, i8 right)
requires right != 0i8
{
    return left / right;
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected.semantics, "`+` does not overflow"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "`-` does not overflow"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "`*` does not overflow"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "`<<` does not overflow"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "conversion to `u8` preserves the value"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "conversion to `u64` preserves the value"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "signed division does not overflow"));
	}

	TEST(RheniumSemantics, ContractsAndTerminatingIfsProveNoOverflow)
	{
		CheckedSource checked = Check(R"rhn(
usize encoded_len(usize count)
requires count <= 3usize * (usize.max / 4usize)
{
    return ((count + 2usize) / 3usize) * 4usize;
}

u8 increment(u8 value) {
    if (value > 254u8) {
        return value;
    }
    return value + 1u8;
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, ProvesContractExpressionsDefinedBeforeAssumingThem)
	{
		CheckedSource rejected = Check(R"rhn(
usize unsafe_contract(usize value)
requires value + 1usize > value
{
    return value;
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected.semantics, "`+` does not overflow"));

		CheckedSource accepted = Check(R"rhn(
usize safe_contract(usize value, usize limit)
requires value < usize.max
requires value + 1usize <= limit
{
    return value;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.semantics.proof_complete);
	}

	TEST(RheniumSemantics, ProvesExternContractExpressionsDefinedAtTheirDeclaration)
	{
		CheckedSource checked = Check(R"rhn(
extern usize unsafe_foreign(usize value)
requires value + 1usize > value;
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "`+` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, ConditionalExpressionWritesInvalidateOverflowFacts)
	{
		CheckedSource bypassed = Check(R"rhn(
extern bool replace(out u8 value);
u8 increment_without_call() {
    u8 value = 0u8;
    false && replace(value);
    return value + 1u8;
}
)rhn");
		EXPECT_FALSE(HasErrors(bypassed.semantics.diagnostics));
		EXPECT_TRUE(bypassed.semantics.proof_complete);

		CheckedSource short_circuit = Check(R"rhn(
extern bool replace(out u8 value);
u8 increment_after_call() {
    u8 value = 0u8;
    true && replace(value);
    return value + 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(short_circuit.semantics, "`+` does not overflow"));

		CheckedSource conditional = Check(R"rhn(
extern u8 replace(out u8 value);
u8 increment_after_call() {
    u8 value = 0u8;
    true ? replace(value) : 0u8;
    return value + 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(conditional.semantics, "`+` does not overflow"));

		CheckedSource loop_condition = Check(R"rhn(
extern bool advance(out u8 value);
u8 increment_after_loop() {
    u8 value = 0u8;
    while (advance(value)) {
    }
    return value + 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(loop_condition.semantics, "`+` does not overflow"));
	}

	TEST(RheniumSemantics, EveryContinueEdgeMustReestablishTheLoopInvariant)
	{
		CheckedSource rejected = Check(R"rhn(
u8 invalid_continue(bool take_edge) {
    u8 index = 0u8;
    while (index < 2u8)
    invariant index < 2u8
    {
        if (take_edge) {
            index = 2u8;
            continue;
        }
        return index;
    }
    return 0u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected.semantics, "loop invariant on `continue` edge"));

		CheckedSource accepted = Check(R"rhn(
u8 valid_continue(bool take_edge) {
    u8 index = 0u8;
    while (index < 2u8)
    invariant index < 2u8
    {
        if (take_edge) {
            index = 1u8;
            continue;
        }
        return index;
    }
    return 0u8;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.semantics.proof_complete);
	}

	TEST(RheniumSemantics, WrappingBlocksGiveArithmeticExplicitModuloSemantics)
	{
		CheckedSource checked = Check(R"rhn(
u8 modular(u16 input) {
    u8 value = 255u8;
    wrapping {
        value += 1u8;
        value -= 2u8;
        value *= 3u8;
        value <<= 1u8;
        value = -value;
        value = u8(input);
    }
    return value;
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, EnumConversionsMustProduceADeclaredCase)
	{
		CheckedSource rejected = Check(R"rhn(
enum Mode: u8 { idle, busy }
Mode unknown(u8 value) { return Mode(value); }
Mode invalid() { return Mode(2u8); }
)rhn");
		EXPECT_TRUE(
			HasMessage(rejected.semantics, "conversion to enum `Mode` produces a declared case")
		);

		CheckedSource accepted = Check(R"rhn(
enum Mode: u8 { idle, busy }
Mode exact() { return Mode(1u8); }
Mode modular() {
    wrapping {
        return Mode(257u16);
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.semantics.proof_complete);
	}

	TEST(RheniumSemantics, WrappingDoesNotSuppressUndefinedOperationObligations)
	{
		CheckedSource rejected = Check(R"rhn(
u8 modular(u8 value, u8 divisor, u8 amount) {
    u8 result = value;
    wrapping {
        result /= divisor;
        result %= divisor;
        result <<= amount;
    }
    return result;
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected.semantics, "augmented-assignment divisor is nonzero"));
		EXPECT_TRUE(HasMessage(rejected.semantics, "shift count is below the target width"));
		EXPECT_FALSE(HasMessage(rejected.semantics, "does not overflow"));
	}

	TEST(RheniumSemantics, ChecksOverflowInGlobalInitializersAndAcceptsFittingLiterals)
	{
		CheckedSource rejected = Check(R"rhn(
const u8 overflowed = 250u8 + 10u8;
)rhn");
		EXPECT_TRUE(HasMessage(rejected.semantics, "`+` does not overflow"));

		CheckedSource accepted = Check(R"rhn(
const u8 fitted = u8(255);
const bool truth = bool(255u8);
)rhn");
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.semantics.proof_complete);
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

	TEST(RheniumSemantics, RejectsAnImpossibleUnsignedConditionTerm)
	{
		const std::string source  = R"rhn(
u32 classify(u32 n, u32 k) {
    if (k < 0 || k > n) {
        return 0u32;
    }
    return 1u32;
}
)rhn";
		CheckedSource     checked = Check(source);
		ASSERT_FALSE(HasErrors(checked.parse_result.diagnostics));
		ASSERT_EQ(checked.semantics.diagnostics.size(), 1u);
		const Diagnostic& diagnostic = checked.semantics.diagnostics.front();
		EXPECT_EQ(diagnostic.phase, DiagnosticPhase::Prover);
		EXPECT_EQ(diagnostic.message, "condition term is provably always false");
		EXPECT_NE(diagnostic.detail.find("0..4294967295"), std::string::npos);
		EXPECT_NE(diagnostic.detail.find("exactly 0"), std::string::npos);
		const std::size_t begin = source.find("k < 0");
		ASSERT_NE(begin, std::string::npos);
		EXPECT_EQ(diagnostic.span.begin.offset, begin);
		EXPECT_EQ(diagnostic.span.end.offset, begin + std::string_view("k < 0").size());
	}

	TEST(RheniumSemantics, RejectsAConditionContradictedByReachingFacts)
	{
		CheckedSource checked = Check(R"rhn(
u32 classify(u32 value) {
    if (value < 10u32) {
        if (value >= 10u32) {
            return 1u32;
        }
    }
    return 0u32;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "condition term is provably always false"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, DoesNotInspectAShortCircuitedConditionTerm)
	{
		CheckedSource checked = Check(R"rhn(
u32 classify(u32 value) {
    if (true || value < 0u32) {
        return 1u32;
    }
    return 0u32;
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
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
    u8 index = 1u8;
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
    usize index = 0;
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
    usize index = 0;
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

	TEST(RheniumSemantics, BreakExitDoesNotInheritAnInvariantItMayViolate)
	{
		CheckedSource checked = Check(R"rhn(
u8 read_bad(const u8[] input, usize index)
requires index < input.len
{
    while (true)
    invariant index < input.len
    {
        index = input.len;
        break;
    }
    return input[index];
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
	}

	TEST(RheniumSemantics, JoinsNormalAndBreakLoopExitsPrecisely)
	{
		CheckedSource checked = Check(R"rhn(
u8 read(const u8[] input, usize index)
requires input.len > 0usize
{
    while (index >= input.len) {
        index = 0usize;
        break;
    }
    return input[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, CForBreakExitDoesNotInheritAnInvariantItMayViolate)
	{
		CheckedSource checked = Check(R"rhn(
u8 read_bad(const u8[] input, usize index)
requires index < input.len
{
    for (; true;)
    invariant index < input.len
    {
        index = input.len;
        break;
    }
    return input[index];
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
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
    usize index = 0usize;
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
    usize index = 0usize;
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

	TEST(RheniumSemantics, GotoLabelsJoinEveryForwardPredecessorPrecisely)
	{
		CheckedSource checked = Check(R"rhn(
const u8[2] data = b"ok";

u8 read(bool jump) {
    usize index = 0usize;
    if (jump) {
        index = 1usize;
        goto access;
    }
    index = 1usize;
access:
    return data[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, BackwardGotoEdgesReachAFixedPointBeforeProofChecking)
	{
		CheckedSource accepted = Check(R"rhn(
const u8[2] data = b"ok";

u8 read() {
    usize index = 0usize;
again:
    if (index == 0usize) {
        index = 1usize;
        goto again;
    }
    return data[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.semantics.diagnostics));
		EXPECT_TRUE(accepted.semantics.proof_complete);

		CheckedSource counted = Check(R"rhn(
const u8[4] data = b"safe";

u8 read() {
    usize index = 0usize;
again:
    if (index < 3usize) {
        index += 1usize;
        goto again;
    }
    return data[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(counted.semantics.diagnostics));
		EXPECT_TRUE(counted.semantics.proof_complete);

		CheckedSource rejected = Check(R"rhn(
const u8[1] data = b"x";

u8 read_bad() {
    usize index = 0usize;
    bool repeat = true;
again:
    if (repeat) {
        index = 1usize;
        repeat = false;
        goto again;
    }
    return data[index];
}
)rhn");
		EXPECT_TRUE(
			HasMessage(rejected.semantics, "cannot establish that this index is in bounds")
		);
	}

	TEST(RheniumSemantics, DistinguishesShadowedVariablesByAstIdentity)
	{
		CheckedSource checked = Check(R"rhn(
u8 shadow(const u8[] input, usize index)
requires index < input.len
{
    {
        usize index = 0;
        index = 0;
    }
    return input[index];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, StillRejectsDuplicateDeclarationsInOneScope)
	{
		CheckedSource checked = Check(R"rhn(
void duplicate() {
    u8 value = 0u8;
    u8 value = 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "duplicate local declaration `value`"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, OutCallInvalidatesTheWrittenValue)
	{
		CheckedSource checked = Check(R"rhn(
extern void change(out usize value);

u8 read_bad(const u8[] input)
requires input.len > 0
{
    usize index = 0;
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
    u32 value = 8;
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

	TEST(RheniumSemantics, AllowsParamSliceReturnAndRejectsLocalArrayEscape)
	{
		CheckedSource valid = Check(R"rhn(
const u8[] identity(const u8[] input) {
    return input;
}
)rhn");
		EXPECT_FALSE(HasErrors(valid.semantics.diagnostics));
		EXPECT_TRUE(valid.semantics.proof_complete);

		CheckedSource escaping = Check(R"rhn(
const u8[] bad() {
    u8[4] local = { 1, 2, 3, 4 };
    return local[0..2];
}
)rhn");
		EXPECT_TRUE(HasErrors(escaping.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(escaping.semantics.diagnostics, DiagnosticPhase::TypeChecker));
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

	TEST(RheniumSemantics, IntersectsRelationalAndConcreteLengthFactsAcrossContracts)
	{
		CheckedSource checked = Check(R"rhn(
usize grow(usize count)
requires count < usize.max
{
    return count + 1usize;
}

void accept(const u8[] source, const u8[] destination)
requires source.len < usize.max
requires destination.len >= grow(source.len)
{
}

const u8[1] source = b"x";
const u8[2] destination = b"xy";

void caller() {
    accept(source, destination);
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, RelationalExitFactsProveUnsignedSubtraction)
	{
		CheckedSource checked = Check(R"rhn(
u32 difference(u32 n, u32 k) {
    if (k > n) {
        return 0u32;
    }
    return n - k;
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, AssignmentInvalidatesRelationalExitFacts)
	{
		CheckedSource checked = Check(R"rhn(
u32 difference(u32 n, u32 k, u32 replacement) {
    if (k > n) {
        return 0u32;
    }
    k = replacement;
    return n - k;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that `-` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, SupportsProvedRuntimeSizedAutomaticArrays)
	{
		CheckedSource checked = Check(R"rhn(
u32 min(u32 a, u32 b) {
    if (a > b) { return b; } else { return a; }
}

u32 n_choose_k_skeleton(u32 n, u32 k) {
    if (k > n) {
        return 0u32;
    }
    k = min(k, n - k);
    u32[k] dp;
    if (k == 0u32) {
        return 1u32;
    }
    dp[0u32] = 1u32;
    return dp[0u32];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, RuntimeArrayLengthIsCapturedAtDeclaration)
	{
		CheckedSource checked = Check(R"rhn(
u8 first(usize count) {
    if (count == 0usize) {
        return 0u8;
    }
    u8[count] values;
    count = 0usize;
    values[0usize] = 9u8;
    return values[0usize];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, InfersIndexesFromRuntimeExtentArithmetic)
	{
		CheckedSource checked = Check(R"rhn(
u8 last_slot(u32 count)
requires count < u32.max
{
    u8[count + 1u32] values;
    values[count] = 9u8;
    return values[count];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, CombinesComplementaryHelperBoundsForRuntimeExtent)
	{
		CheckedSource checked = Check(R"rhn(
u32 lower_of(u32 first, u32 second) {
    if (second < first) { return second; }
    return first;
}

u32 choose_storage(u32 n, u32 k)
requires k <= n
{
    u32 selected = lower_of(k, n - k);
    u32[selected + 1u32] values;
    values[0u32] = 1u32;
    return values[selected];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, ProvesCompleteChooseKLoopFromItsEssentialContract)
	{
		CheckedSource checked = Check(R"rhn(
u32 lower_of(u32 first, u32 second) {
    if (second < first) { return second; }
    return first;
}

u32 choose(u32 n, u32 k)
requires k <= n
{
    u32 selected = lower_of(k, n - k);
    u32[selected + 1u32] values;
    values[0u32] = 1u32;
    for (u32 row = 0u32; row < n; row += 1u32) {
        u32 column = lower_of(row + 1u32, selected);
        for (; column > 0u32; column -= 1u32) {
            wrapping { values[column] += values[column - 1u32]; }
        }
    }
    return values[selected];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, DoesNotCascadeAllocationSizeAfterExtentArithmeticFailure)
	{
		CheckedSource checked = Check(R"rhn(
void unproved_extent(u32 count) {
    u32[count + 1u32] values;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that `+` does not overflow"));
		EXPECT_FALSE(HasMessage(
			checked.semantics,
			"runtime array allocation size fits usize"
		));
	}

	TEST(RheniumSemantics, ChecksRuntimeArrayExtentAndAllocationSize)
	{
		CheckedSource signed_extent = Check(R"rhn(
void bad(i32 count) {
    u8[count] values;
}
)rhn");
		EXPECT_TRUE(
			HasMessage(signed_extent.semantics, "extent must have an unsigned integer type")
		);

		CheckedSource called_extent = Check(R"rhn(
usize size() { return 4usize; }
void bad() {
    u8[size()] values;
}
)rhn");
		EXPECT_TRUE(HasMessage(called_extent.semantics, "extent must be call-free"));

		CheckedSource unbounded_bytes = Check(R"rhn(
void bad(usize count) {
    u64[count] values;
}
)rhn");
		EXPECT_TRUE(
			HasMessage(unbounded_bytes.semantics, "runtime array allocation size fits usize")
		);
		EXPECT_TRUE(HasPhase(unbounded_bytes.semantics.diagnostics, DiagnosticPhase::Prover));

		CheckedSource bounded_bytes = Check(R"rhn(
void good(usize count)
requires count <= 2305843009213693951usize
{
    u64[count] values;
}
)rhn");
		EXPECT_FALSE(HasErrors(bounded_bytes.semantics.diagnostics));
		EXPECT_TRUE(bounded_bytes.semantics.proof_complete);
	}

	TEST(RheniumSemantics, RuntimeSizedAutomaticArraysAreNotCopyableOwners)
	{
		CheckedSource checked = Check(R"rhn(
void bad(u32 count) {
    u8[count] left;
    u8[count] right;
    left = right;
}
)rhn");
		EXPECT_TRUE(HasMessage(
			checked.semantics,
			"runtime-sized automatic arrays cannot be assigned as whole values"
		));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
	}

	TEST(RheniumSemantics, RuntimeArrayInitializerHasOneFocusedDiagnostic)
	{
		CheckedSource checked = Check(R"rhn(
void bad(u32 count) {
    u8[count] values = 0u8;
}
)rhn");
		ASSERT_EQ(checked.semantics.diagnostics.size(), 1u);
		EXPECT_EQ(
			checked.semantics.diagnostics.front().message,
			"runtime-sized array initializers are not implemented"
		);
	}

	TEST(RheniumSemantics, InfersRuntimeArrayBoundsThroughStructuredHelpers)
	{
		CheckedSource checked = Check(R"rhn(
u32 smaller(u32 left, u32 right) {
    if (left > right) {
        return right;
    } else {
        return left;
    }
}

u32 select_for_array(u32 n, u32 k)
requires k <= n
requires n - k < u32.max - 1
requires k < u32.max - 1
{
    u32 selected = smaller(k, n - k);
    u32[selected + 1] values;
    values[0] = 1;
    return values[selected];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, InfersOrderedUnsignedSubtractionRange)
	{
		CheckedSource checked = Check(R"rhn(
u32 choose_storage(u32 n, u32 k)
requires k <= n
requires n < u32.max
{
    u32[n - k + 1u32] values;
    values[0u32] = 1u32;
    return values[0u32];
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, OrderedSubtractionDoesNotInventAMissingUpperBound)
	{
		CheckedSource checked = Check(R"rhn(
void allocate(u32 n, u32 k)
requires k <= n
{
    u32[n - k + 1u32] values;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that `+` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, RejectsRequiresImpliedByEarlierRequires)
	{
		CheckedSource checked = Check(R"rhn(
u32 smaller(u32 left, u32 right) {
    if (left > right) { return right; } else { return left; }
}

u32 n_choose_k(u32 n, u32 k)
requires k <= n
requires n < u32.max
requires k < u32.max
{
    u32 selected = smaller(k, n - k);
    u32[n - k + 1u32] values;
    values[0u32] = 1u32;
    return values[selected];
}
)rhn");
		ASSERT_EQ(checked.semantics.diagnostics.size(), 1u);
		EXPECT_EQ(checked.semantics.diagnostics.front().message, "redundant `requires` clause");
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, RejectsRequiresImpliedByTheDeclaredType)
	{
		CheckedSource checked = Check(R"rhn(
void constrained(u32 value)
requires value <= u32.max
{
}
)rhn");
		ASSERT_EQ(checked.semantics.diagnostics.size(), 1u);
		EXPECT_EQ(checked.semantics.diagnostics.front().message, "redundant `requires` clause");
	}

	TEST(RheniumSemantics, StructuredHelperSummaryJoinsEveryReturnPath)
	{
		CheckedSource checked = Check(R"rhn(
u32 maybe_unbounded(bool choose_left, u32 left, u32 right) {
    if (choose_left) {
        return left;
    }
    return right;
}

void allocate(bool choose_left, u32 bounded)
requires bounded < u32.max
{
    u32 selected = maybe_unbounded(choose_left, bounded, u32.max);
    u8[selected + 1] values;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that `+` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, StructuredHelperSummaryTracksLocalAssignments)
	{
		CheckedSource checked = Check(R"rhn(
u32 clamp_to(u32 value, u32 limit) {
    if (value > limit) {
        value = limit;
    }
    return value;
}

void allocate(u32 value, u32 limit)
requires limit < u32.max
{
    u32 selected = clamp_to(value, limit);
    u8[limit + 1] values;
    values[selected] = 1;
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, StructuredHelperBoundsMustHoldOnEveryReturnPath)
	{
		CheckedSource checked = Check(R"rhn(
u32 choose_any(bool choose_left, u32 left, u32 right) {
    if (choose_left) {
        return left;
    }
    return right;
}

void write_selected(bool choose_left, u32 left, u32 right)
requires right < u32.max
{
    u32 selected = choose_any(choose_left, left, right);
    u8[right + 1u32] values;
    values[selected] = 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, DoesNotRebindBoundsForMutatedHelperParameters)
	{
		CheckedSource checked = Check(R"rhn(
u32 overwrite(u32 value) {
    value = u32.max;
    return value;
}

void write_selected(u32 limit)
requires limit < u32.max
{
    u32 selected = overwrite(limit);
    u8[limit + 1u32] values;
    values[selected] = 1u8;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, AssignmentInvalidatesCompositeAstTermBounds)
	{
		CheckedSource checked = Check(R"rhn(
void allocate(u32 n, u32 k, u32 replacement)
requires k <= n
requires n - k < u32.max - 1
{
    k = replacement;
    u8[n - k + 1] values;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that `-` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, WrappingOffsetsDoNotMasqueradeAsOrderedAstTerms)
	{
		CheckedSource checked = Check(R"rhn(
u8 previous(const u8[] input, usize index)
requires index < input.len
{
    wrapping {
        return input[index - 1usize];
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
		EXPECT_FALSE(HasMessage(checked.semantics, "cannot establish that `-` does not overflow"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, UsesWrappingAffineTermsWhenFactsProveTheyDoNotWrap)
	{
		CheckedSource checked = Check(R"rhn(
u8 previous(const u8[] input, usize index)
requires index > 0usize
requires index < input.len
{
    wrapping {
        return input[index - 1usize];
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, RejectsConditionContradictedByRequiresRelation)
	{
		CheckedSource checked = Check(R"rhn(
u32 redundant(u32 n, u32 k)
requires k <= n
{
    if (k > n) {
        return 0;
    }
    return n - k;
}
)rhn");
		ASSERT_TRUE(HasMessage(checked.semantics, "condition term is provably always false"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, BindsRelationalTermsIntoCalledContracts)
	{
		CheckedSource checked = Check(R"rhn(
void ordered(u32 upper, u32 lower)
requires lower <= upper
{
}

void forward_order(u32 n, u32 k)
requires k <= n
{
    ordered(n, k);
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, ReportedChooseKProgramOnlyRejectsItsRedundantBranch)
	{
		CheckedSource checked = Check(R"rhn(
u32 min(u32 a, u32 b) {
    if (a > b) { return b; } else { return a; }
}

u32 n_choose_k(u32 n, u32 k)
requires k <= n
requires n - k < u32.max - 1
requires k < u32.max - 1
{
    if (k > n) {
        return 0;
    }
    u32 _k = min(k, n - k);
    u32[_k + 1] dp;
    dp[0] = 1;
    return dp[_k];
}
)rhn");
		ASSERT_EQ(checked.semantics.diagnostics.size(), 1u);
		EXPECT_EQ(
			checked.semantics.diagnostics.front().message,
			"condition term is provably always false"
		);
	}

	TEST(RheniumSemantics, CForConditionProvesCanonicalIndexAndIncrement)
	{
		CheckedSource checked = Check(R"rhn(void clear(u8[] output) {
    for (usize index = 0usize; index < output.len; index += 1usize) {
        output[index] = 0u8;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, CForContinueEdgesStillProveTheIterationClause)
	{
		CheckedSource bounded = Check(R"rhn(void skip(usize limit) {
    for (usize index = 0usize; index < limit; index += 1usize) {
        continue;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bounded.semantics.diagnostics));

		CheckedSource unbounded = Check(R"rhn(void unchecked_loop() {
    for (u8 index = 0u8; true; index += 1u8) {
        continue;
    }
}
)rhn");
		EXPECT_TRUE(
			HasMessage(unbounded.semantics, "cannot establish that `+=` does not overflow")
		);
		EXPECT_TRUE(HasPhase(unbounded.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, InfersDescendingLoopUpperBoundWithoutRepeatedInvariant)
	{
		CheckedSource checked = Check(R"rhn(void fill(u32 limit, u32 start)
requires start <= limit
requires limit < u32.max
{
    u32[limit + 1u32] values;
    u32 index = start;
    while (index > 0u32) {
        values[index] = values[index - 1u32];
        index = index - 1u32;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.semantics.diagnostics));
		EXPECT_TRUE(checked.semantics.proof_complete);
	}

	TEST(RheniumSemantics, DoesNotPreserveUpperBoundAcrossAnIncreasingLoopWrite)
	{
		CheckedSource checked = Check(R"rhn(void unchecked_loop(u32 limit, u32 start)
requires start <= limit
requires limit < u32.max
{
    u32[limit + 1u32] values;
    u32 index = start;
    while (index > 0u32) {
        values[index] = 0u32;
        index += 1u32;
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(checked.semantics, "cannot establish that this index is in bounds"));
		EXPECT_TRUE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::Prover));
	}

	TEST(RheniumSemantics, ProvesSafeOptimizedChooseKLoopAndRejectsTheUnoptimizedBound)
	{
		CheckedSource safe = Check(R"rhn(u32 min(u32 a, u32 b) {
    if (a > b) { return b; } else { return a; }
}
u32 choose(u32 n, u32 k)
requires k <= n
requires n < u32.max
{
    u32 selected = min(k, n - k);
    u32[selected + 1u32] values;
    values[0u32] = 1u32;
    for (u32 row = 1u32; row < n + 1u32; row += 1u32) {
        u32 column = min(row, selected);
        for (; column > 0u32; column -= 1u32) {
            wrapping { values[column] += values[column - 1u32]; }
        }
    }
    return values[selected];
}
)rhn");
		EXPECT_FALSE(HasErrors(safe.semantics.diagnostics));
		EXPECT_TRUE(safe.semantics.proof_complete);

		CheckedSource unsafe = Check(R"rhn(u32 min(u32 a, u32 b) {
    if (a > b) { return b; } else { return a; }
}
void choose_storage(u32 n, u32 k)
requires k <= n
requires n < u32.max
{
    u32 selected = min(k, n - k);
    u32[selected + 1u32] values;
    u32 row = 2u32;
    u32 column = min(row, k);
    while (column > 0u32) {
        values[column] = 0u32;
        column -= 1u32;
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(unsafe.semantics, "cannot establish that this index is in bounds"));
	}

	TEST(RheniumSemantics, ChecksDeterministicTypedAstFuzzCases)
	{
		std::uint32_t state = 0x6d2b79f5u;
		auto next = [&]()
		{
			state ^= state << 13;
			state ^= state >> 17;
			state ^= state << 5;
			return state;
		};
		for (std::size_t test_case = 0; test_case < 64; ++test_case)
		{
			const std::uint32_t left_bound  = next() & 15u;
			const std::uint32_t right_bound = next() & 15u;
			const std::uint32_t loop_bound  = next() & 15u;
			const std::uint32_t return_add   = next() & 3u;
			std::string source = "u4 fuzz(u4 left, u4 right, bool choose)";
			if (left_bound != 15u)
				source += " requires left <= " + std::to_string(left_bound) + "u4";
			if (right_bound != 15u)
				source += " requires right <= " + std::to_string(right_bound) + "u4";
			source += " {\n"
			          "    u4 value = left;\n"
			          "    if (choose && right <= " + std::to_string(right_bound)
			        + "u4) { value = right; }\n"
			          "    else { wrapping { value += right; } }\n"
			          "    u4 index = 0u4;\n"
			          "    while (index < " + std::to_string(loop_bound) + "u4) {\n"
			          "        index += 1u4;\n"
			          "    }\n"
			          "    return value + " + std::to_string(return_add) + "u4;\n"
			          "}\n";

			SCOPED_TRACE(test_case);
			CheckedSource checked = Check(std::move(source));
			ASSERT_FALSE(HasErrors(checked.parse_result.diagnostics));
			EXPECT_FALSE(HasPhase(checked.semantics.diagnostics, DiagnosticPhase::TypeChecker));
			EXPECT_TRUE(checked.semantics.proof_checked);
		}
	}

	TEST(RheniumSemantics, ShorthandUnionConstructionConsumesLinearPayload)
	{
		CheckedSource ok = Check(R"rhn(
consume struct Handle {
    u32 fd;
}

union OpenResult {
    Handle ok;
    u32 err;
}

u32 drop_handle(consume Handle h) {
    return h.fd;
}

OpenResult wrap_shorthand(u32 fd) {
    Handle h = { .fd = fd };
    return .ok(h);
}

u32 use_result() {
    OpenResult r = wrap_shorthand(7);
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(ok.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok.semantics.diagnostics));

		CheckedSource double_use = Check(R"rhn(
consume struct Handle {
    u32 fd;
}

union OpenResult {
    Handle ok;
    u32 err;
}

u32 drop_handle(consume Handle h) {
    return h.fd;
}

OpenResult bad_double_use(u32 fd) {
    Handle h = { .fd = fd };
    OpenResult r = .ok(h);
    u32 x = drop_handle(h);
    if (x == 0) {
        return r;
    }
    return r;
}
)rhn");
		EXPECT_FALSE(HasErrors(double_use.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(double_use.semantics.diagnostics));
		EXPECT_TRUE(HasPhase(double_use.semantics.diagnostics, DiagnosticPhase::TypeChecker));

		// Conditional `?:` must consume on both arms (one-arm leak rejected, both-arm ok).
		CheckedSource ternary_one_arm = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
u32 bad_ternary(bool cond, u32 fd) {
    Handle h = { .fd = fd };
    return cond ? finish(.ok(h)) : 0u32;
}
)rhn");
		EXPECT_FALSE(HasErrors(ternary_one_arm.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(ternary_one_arm.semantics.diagnostics));

		CheckedSource ternary_both_arms = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
u32 ok_ternary(bool cond, u32 fd) {
    Handle h = { .fd = fd };
    return cond ? finish(.ok(h)) : drop_handle(h);
}
)rhn");
		EXPECT_FALSE(HasErrors(ternary_both_arms.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ternary_both_arms.semantics.diagnostics));

		// Short-circuit `&&` RHS cannot conditionally consume a linear handle.
		CheckedSource short_circuit_consume = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
bool bad_short_circuit(bool cond, u32 fd) {
    Handle h = { .fd = fd };
    return cond && finish(.ok(h)) == 1;
}
)rhn");
		EXPECT_FALSE(HasErrors(short_circuit_consume.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(short_circuit_consume.semantics.diagnostics));

		// Indexing a slice of linear handles cannot consume an element out of the slice.
		CheckedSource slice_consume = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
OpenResult bad_slice_consume(const Handle[] p) requires p.len > 0 {
    u32 x = finish(.ok(p[0]));
    if (x == 0) {
        return .ok(p[0]);
    }
    return .err(x);
}
)rhn");
		EXPECT_FALSE(HasErrors(slice_consume.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(slice_consume.semantics.diagnostics));

		// Proof-only assertions cannot consume linear handles.
		CheckedSource assert_consume = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
void bad_assert_consume(u32 fd) {
    Handle h = { .fd = fd };
    assert finish(.ok(h)) >= 0;
}
)rhn");
		EXPECT_FALSE(HasErrors(assert_consume.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(assert_consume.semantics.diagnostics));

		// Passing a temporary linear union to a borrowed parameter must be rejected.
		CheckedSource borrowed_temp = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 observe(OpenResult r) {
    match (r) {
        .ok(h) => { return h.fd; }
        .err(e) => { return e; }
    }
}
u32 bad_borrowed_temp(u32 fd) {
    Handle h = { .fd = fd };
    return observe(.ok(h));
}
)rhn");
		EXPECT_FALSE(HasErrors(borrowed_temp.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(borrowed_temp.semantics.diagnostics));

		// Writing linear handles through slice indexing must be rejected.
		CheckedSource slice_assign = Check(R"rhn(
consume struct Handle { u32 fd; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 bad_slice_assign(Handle[] p, u32 fd) requires p.len > 0 {
    Handle h = { .fd = fd };
    p[0] = h;
    return drop_handle(h);
}
)rhn");
		EXPECT_FALSE(HasErrors(slice_assign.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(slice_assign.semantics.diagnostics));

		// Constant `true && ...` unconditionally evaluates RHS and accepts linear consumption.
		CheckedSource const_short_circuit = Check(R"rhn(
consume struct Handle { u32 fd; }
union OpenResult { Handle ok; u32 err; }
u32 drop_handle(consume Handle h) { return h.fd; }
u32 finish(consume OpenResult r) {
    match (r) {
        .ok(h) => { return drop_handle(h); }
        .err(e) => { return e; }
    }
}
bool ok_const_short_circuit(u32 fd) {
    Handle h = { .fd = fd };
    return true && finish(.ok(h)) == fd;
}
)rhn");
		EXPECT_FALSE(HasErrors(const_short_circuit.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(const_short_circuit.semantics.diagnostics));
	}
}  // namespace
