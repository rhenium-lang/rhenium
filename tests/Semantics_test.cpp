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

	TEST(RheniumSemantics, FrameAccessTracksMemoryBuiltinsOutArgsDeferAndLoops)
	{
		// Endian load/store builtins must honor `reads` and `modifies` clauses.
		CheckedSource bad_store_le = Check(R"rhn(
void bad(u8[] buf)
requires buf.len >= 4
modifies;
{
    store_le32(buf, 0, 1u32);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_store_le.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_store_le.semantics.diagnostics));

		CheckedSource bad_load_le = Check(R"rhn(
u32 bad(const u8[] buf)
requires buf.len >= 4
reads;
{
    return load_le32(buf, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_load_le.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_load_le.semantics.diagnostics));

		// Builtin `out` arguments (`addc_u32`, `mul_wide_u64`) must record write frame accesses.
		CheckedSource bad_addc_out = Check(R"rhn(
u32 bad(u32[] carry)
requires carry.len >= 1
modifies;
{
    return addc_u32(1u32, 2u32, 0u32, carry[0]);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_addc_out.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_addc_out.semantics.diagnostics));

		CheckedSource bad_mul_wide_out = Check(R"rhn(
u64 bad(u64[] hi)
requires hi.len >= 1
modifies;
{
    return mul_wide_u64(3u64, 4u64, hi[0]);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_mul_wide_out.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_mul_wide_out.semantics.diagnostics));

		// SIMD memory & prefetch builtins must honor `reads` and `modifies`.
		CheckedSource bad_vstore = Check(R"rhn(
void bad(u8[] dst, const u8[] src)
requires dst.len >= 16 && src.len >= 16
modifies;
{
    u8x16 v = vload_bytes(src, 0);
    vstore_bytes(dst, 0, v);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_vstore.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_vstore.semantics.diagnostics));

		CheckedSource bad_vload = Check(R"rhn(
u8x16 bad(const u8[] src)
requires src.len >= 16
reads;
{
    return vload_bytes(src, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_vload.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_vload.semantics.diagnostics));

		CheckedSource bad_mismatch = Check(R"rhn(
u32 bad(const u8[] a, const u8[] b)
requires a.len >= 16 && b.len >= 16
reads;
{
    return simd_mismatch_u8x16(a, 0, b, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_mismatch.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_mismatch.semantics.diagnostics));

		CheckedSource bad_prefetch = Check(R"rhn(
void bad(const u8[] a)
requires a.len >= 16
reads;
{
    prefetch_read(a, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_prefetch.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_prefetch.semantics.diagnostics));

		// `defer` bodies must enforce frame clauses, and sibling scopes must not clobber defer tracking.
		CheckedSource bad_defer = Check(R"rhn(
void bad(u8[] buf)
requires buf.len >= 4
modifies;
{
    defer { store_le32(buf, 0, 1u32); }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_defer.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_defer.semantics.diagnostics));

		CheckedSource ok_sibling_defer = Check(R"rhn(
void ok(u8[] buf)
requires buf.len >= 4
modifies buf;
{
    {
        defer { store_le32(buf, 0, 1u32); }
    }
    {
        u32 x = load_le32(buf, 0);
        _ = x;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_sibling_defer.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_sibling_defer.semantics.diagnostics));

		// Loop condition accesses must be tracked by frame checking.
		CheckedSource bad_while_cond = Check(R"rhn(
void bad(const u8[] buf)
requires buf.len >= 1
reads;
{
    while (buf[0] != 0)
    decreases 0
    {
        break;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_while_cond.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_while_cond.semantics.diagnostics));

		// Transitive global reads through an unannotated callee must not bypass caller `reads;`.
		CheckedSource bad_transitive_global = Check(R"rhn(
const u32 g_secret = 42;
u32 read_secret() {
    return g_secret;
}
u32 caller()
reads;
{
    return read_secret();
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_transitive_global.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_transitive_global.semantics.diagnostics));
	}

	TEST(RheniumSemantics, AliasedSliceOfSliceAndUnsafeStoresPropagateOrigins)
	{
		// n14: writing slice `p` into aliased `u8[][]` `x[0]` and mutating `y[0]` modifies `p`.
		CheckedSource bad_n14 = Check(R"rhn(
void bad(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1
modifies arr;
{
    u8[][] x = arr;
    u8[][] y = arr;
    x[0] = p;
    u8[] z = y[0];
    if (z.len >= 1) {
        z[0] = 99;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_n14.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_n14.semantics.diagnostics));

		// Loop backedge n14: writing `p` into `x[0]` in a loop aliases `y[0]` on next iteration.
		CheckedSource bad_n14_loop = Check(R"rhn(
void bad(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1
modifies arr;
{
    u8[][] x = arr;
    u8[][] y = arr;
    for (u32 i = 0; i < 2; i++)
    invariant i <= 2
    decreases 2 - i
    {
        u8[] z = y[0];
        if (i == 1 && z.len >= 1) {
            z[0] = 7;
        }
        x[0] = p;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_n14_loop.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_n14_loop.semantics.diagnostics));

		// Unsafe pointer store of a slice must propagate origin to dereferenced target.
		CheckedSource bad_ptr_store = Check(R"rhn(
void bad(u8[]* pz, u8[] p)
requires p.len >= 1
modifies pz;
{
    unsafe {
        *pz = p;
        u8[] z = *pz;
        if (z.len >= 1) {
            z[0] = 1;
        }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_store.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_store.semantics.diagnostics));

		// Unsafe raw_ptr store of slice must propagate origin.
		CheckedSource bad_raw_ptr_store = Check(R"rhn(
void bad(u8[][] arr, u8[] p)
requires arr.len >= 1 && p.len >= 1
modifies arr;
{
    unsafe {
        u8[]* rp = raw_ptr(arr);
        rp[0] = p;
    }
    u8[] z = arr[0];
    if (z.len >= 1) {
        z[0] = 2;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_raw_ptr_store.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_raw_ptr_store.semantics.diagnostics));

		// Escaping stack-allocated array via raw pointer store or `out` dereference must be rejected.
		CheckedSource bad_stack_leak = Check(R"rhn(
void leak(u8[]* out_ptr) {
    u8[4] local = { 1, 2, 3, 4 };
    unsafe {
        *out_ptr = local;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_stack_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_stack_leak.semantics.diagnostics));

		CheckedSource bad_out_deref_leak = Check(R"rhn(
void leak(out u8[] o) {
    u8[64] l;
    l[0] = 42;
    u8[] z = l;
    unsafe {
        u8[]* p = &z;
        o = *p;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_out_deref_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_out_deref_leak.semantics.diagnostics));

		// Pointer to inline local array or struct-with-array must also block dangling view escapes.
		CheckedSource bad_ptr_array_ret_leak = Check(R"rhn(
u8[] leak(u8[] d) {
    u8[64] l;
    l[0] = 42;
    unsafe {
        u8[64]* p = &l;
        return *p;
    }
    return d;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_array_ret_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_array_ret_leak.semantics.diagnostics));

		CheckedSource bad_ptr_array_out_leak = Check(R"rhn(
void leak(out u8[] o) {
    u8[64] l;
    l[0] = 42;
    unsafe {
        u8[64]* p = &l;
        o = (*p)[0..64];
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_array_out_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_array_out_leak.semantics.diagnostics));

		CheckedSource bad_ptr_struct_arr_out_leak = Check(R"rhn(
struct ArrBox { u8[64] a; }
void leak(out u8[] o) {
    ArrBox s;
    unsafe {
        ArrBox* p = &s;
        o = (*p).a;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_struct_arr_out_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_struct_arr_out_leak.semantics.diagnostics));

		// Pointer indexing `p[0]`, `p[0][0..64]`, `u8[]* p = &z; return p[0]`, and mixed
		// struct-with-slice-and-array must also block dangling view escapes.
		CheckedSource bad_ptr_idx_ret_leak = Check(R"rhn(
u8[] leak(u8[] d) {
    u8[64] l;
    unsafe {
        u8[64]* p = &l;
        return p[0];
    }
    return d;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_idx_ret_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_idx_ret_leak.semantics.diagnostics));

		CheckedSource bad_ptr_idx_subslice_leak = Check(R"rhn(
void leak(out u8[] o) {
    u8[64] l;
    unsafe {
        u8[64]* p = &l;
        o = p[0][0..64];
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_idx_subslice_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_idx_subslice_leak.semantics.diagnostics));

		CheckedSource bad_ptr_idx_slice_leak = Check(R"rhn(
u8[] leak(u8[] d) {
    u8[64] l;
    u8[] z = l;
    unsafe {
        u8[]* p = &z;
        return p[0];
    }
    return d;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_ptr_idx_slice_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_ptr_idx_slice_leak.semantics.diagnostics));

		CheckedSource bad_mixed_struct_ptr_leak = Check(R"rhn(
struct Mixed { u8[] s; u8[64] a; }
void leak(u8[] d, out u8[] o) {
    Mixed* p = null;
    {
        Mixed m = Mixed{ .s = d };
        unsafe { p = &m; }
    }
    unsafe { o = (*p).a; }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_mixed_struct_ptr_leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_mixed_struct_ptr_leak.semantics.diagnostics));

		// Match arm binding shadowing a global const must not report a spurious global read.
		CheckedSource ok_match_shadow_global = Check(R"rhn(
const u8 G = 0;
union U { u8 V; }
u8 get(U u) {
    match (u) {
        .V(G) => { return G; }
    }
}
u8 f(U u)
reads;
{
    return get(u);
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_match_shadow_global.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_match_shadow_global.semantics.diagnostics));

		// Double-deref / conditional-deref assignment target still reads intermediate pointers.
		CheckedSource bad_double_deref_reads = Check(R"rhn(
void bad(u8** p)
reads;
{
    unsafe {
        **p = 1;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_double_deref_reads.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_double_deref_reads.semantics.diagnostics));

		CheckedSource bad_cond_deref_reads = Check(R"rhn(
void bad(bool c, u8** p, u8** q)
reads;
{
    unsafe {
        *(c ? *p : *q) = 1;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_cond_deref_reads.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_cond_deref_reads.semantics.diagnostics));

		CheckedSource bad_cond_deref_modifies = Check(R"rhn(
void bad(bool c, u8* p, u8* q)
modifies;
{
    unsafe {
        *(c ? p : q) = 1;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_cond_deref_modifies.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_cond_deref_modifies.semantics.diagnostics));
	}

	TEST(RheniumSemantics, ConstantFoldingAndExtentsAvoidShiftUBAndTruncation)
	{
		// `1u128 << 64` and `>> 64` must fold/check cleanly without C++ uint64_t shift UB.
		CheckedSource ok_u128_shift = Check(R"rhn(
u128 shift_roundtrip() {
    const u128 hi = u128(1) << 64;
    const u128 lo = hi >> 64;
    return lo;
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_u128_shift.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_u128_shift.semantics.diagnostics));

		// Narrowing cast `u32(u8(u32(256))) >> 8` must NOT fold to 1; outside wrapping it overflows.
		CheckedSource bad_narrow_outside_wrapping = Check(R"rhn(
u32 bad() {
    return u32(u8(u32(256))) >> 8;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_narrow_outside_wrapping.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_narrow_outside_wrapping.semantics.diagnostics));

		// Inside wrapping, `u32(u8(u32(256))) >> 8` folds to 0 (rejecting empty bit slice `0..0`),
		// while `u32(u8(u32(257))) + 1` wraps to 2 (accepting valid bit slice `0..2`).
		CheckedSource bad_narrow_empty_bits = Check(R"rhn(
u32 bad_bits(u8 x) {
    wrapping {
        return u32(x.bits[0..(u32(u8(u32(256))) >> 8)]);
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_narrow_empty_bits.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_narrow_empty_bits.semantics.diagnostics));

		CheckedSource ok_narrow_in_wrapping = Check(R"rhn(
u32 ok_bits(u8 x) {
    wrapping {
        return u32(x.bits[0..(u32(u8(u32(257))) + 1)]);
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_narrow_in_wrapping.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_narrow_in_wrapping.semantics.diagnostics));

		// Array extents must respect operand bit widths and reject out-of-range shifts / overflows.
		CheckedSource bad_extent_shl = Check(R"rhn(
void bad() {
    u8[1u8 << 8] a;
    _ = a;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_extent_shl.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_extent_shl.semantics.diagnostics));

		CheckedSource bad_extent_shr = Check(R"rhn(
void bad() {
    u8[1u8 >> 8] a;
    _ = a;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_extent_shr.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_extent_shr.semantics.diagnostics));

		CheckedSource bad_extent_add_overflow = Check(R"rhn(
void bad() {
    u8[255u8 + 2] a;
    _ = a;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_extent_add_overflow.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_extent_add_overflow.semantics.diagnostics));

		CheckedSource bad_extent_const_add_overflow = Check(R"rhn(
const u8 A = 200;
const u8 B = 100;
void bad() {
    u8[usize(A + B)] a;
    _ = a;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_extent_const_add_overflow.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_extent_const_add_overflow.semantics.diagnostics));

		// Wrapping const extent must NOT fold `255u8 + 2` to 257 (so `a[200]` must be rejected).
		CheckedSource bad_wrapping_extent_oob = Check(R"rhn(
void bad() {
    wrapping {
        const u8 n = 255u8 + 2;
        u8[n] a;
        a[200] = 0;
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_wrapping_extent_oob.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_wrapping_extent_oob.semantics.diagnostics));

		// Global const extent (including through `sizeof(u8[A])`) must not be captured by a shadowing local const.
		CheckedSource ok_global_extent_not_shadowed = Check(R"rhn(
const usize A = 2;
const usize B = A;
const usize C = sizeof(u8[A]);
void ok() {
    const usize A = 3;
    u8[B] x;
    u8[C] y;
    assert x.len == 2;
    assert x.len == B;
    assert y.len == 2;
    assert y.len == C;
    _ = A;
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_global_extent_not_shadowed.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_global_extent_not_shadowed.semantics.diagnostics));

		// Untyped shift count >= 64 in array extent must be rejected.
		CheckedSource bad_untyped_extent_shift = Check(R"rhn(
struct S {
    u8[(1 >> 64) + 1] buf;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_untyped_extent_shift.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_untyped_extent_shift.semantics.diagnostics));

		// Fixed array or struct total byte size overflowing address space (`isize`) must be rejected.
		CheckedSource bad_fixed_array_overflow = Check(R"rhn(
void bad() {
    u64[2305843009213693952] c;
    _ = c;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_fixed_array_overflow.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_fixed_array_overflow.semantics.diagnostics));

		CheckedSource bad_struct_size_overflow = Check(R"rhn(
struct Huge {
    u8[4611686018427387904] a;
    u8[4611686018427387904] b;
}
void bad() {
    Huge s;
    _ = s;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_struct_size_overflow.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_struct_size_overflow.semantics.diagnostics));

		// `i65.max` must be 2^64 - 1 (18446744073709551615), not INT64_MAX.
		CheckedSource ok_i65_max = Check(R"rhn(
void ok() {
    assert i65.max == 18446744073709551615i65;
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_i65_max.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok_i65_max.semantics.diagnostics));

		CheckedSource bad_i65_max = Check(R"rhn(
void bad() {
    assert i65.max == 9223372036854775807i65;
}
)rhn");
		EXPECT_FALSE(HasErrors(bad_i65_max.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(bad_i65_max.semantics.diagnostics));
	}

	TEST(RheniumSemantics, RejectsSecretMaskOnPextAndPdep)
	{
		// Negative: `secret` mask MUST be rejected on all four pext/pdep intrinsics
		// (variable latency on AMD Zen 1/2 BMI2 hardware), regardless of whether `x` is public or secret.
		const std::vector<std::string> bad_cases = {
			"pub secret u32 f(u32 x, secret u32 m) { return pext32(x, m); }",
			"pub secret u32 f(secret u32 x, secret u32 m) { return pext32(x, m); }",
			"pub secret u64 f(u64 x, secret u64 m) { return pext64(x, m); }",
			"pub secret u64 f(secret u64 x, secret u64 m) { return pext64(x, m); }",
			"pub secret u32 f(u32 x, secret u32 m) { return pdep32(x, m); }",
			"pub secret u32 f(secret u32 x, secret u32 m) { return pdep32(x, m); }",
			"pub secret u64 f(u64 x, secret u64 m) { return pdep64(x, m); }",
			"pub secret u64 f(secret u64 x, secret u64 m) { return pdep64(x, m); }",
		};
		for (const std::string& src: bad_cases)
		{
			CheckedSource checked = Check(src);
			EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics)) << src;
			EXPECT_TRUE(HasErrors(checked.semantics.diagnostics)) << src;
			if (!checked.semantics.diagnostics.empty())
			{
				EXPECT_NE(
					checked.semantics.diagnostics.front().message.find("mask cannot be `secret`"),
					std::string::npos
				) << checked.semantics.diagnostics.front().message;
			}
		}

		// Positive: public mask + `secret` value is allowed and propagates `secret` to the result.
		CheckedSource good = Check(R"rhn(
pub secret u32 ok_pext32(secret u32 x, u32 m) { return pext32(x, m); }
pub secret u64 ok_pext64(secret u64 x, u64 m) { return pext64(x, m); }
pub secret u32 ok_pdep32(secret u32 x, u32 m) { return pdep32(x, m); }
pub secret u64 ok_pdep64(secret u64 x, u64 m) { return pdep64(x, m); }
)rhn");
		EXPECT_FALSE(HasErrors(good.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(good.semantics.diagnostics));

		// Negative: cannot silently drop `secret` from pext/pdep output when `x` is secret.
		CheckedSource leak = Check(R"rhn(
pub u32 bad_leak(secret u32 x, u32 m) { return pext32(x, m); }
)rhn");
		EXPECT_FALSE(HasErrors(leak.parse_result.diagnostics));
		EXPECT_TRUE(HasErrors(leak.semantics.diagnostics));
	}

	TEST(RheniumSemantics, TypeChecksLikelyUnlikelyTargetHasAndSimdMismatch32)
	{
		// 1. `likely` / `unlikely` unwrap cleanly for `cpu_has` and `target_has` feature guards
		//    and propagate `comptime_bool` / `bool`.
		CheckedSource ok = Check(R"rhn(
target_feature("avx2") u32 avx2_fn(u32 x) { return x; }

pub u32 dispatch(const u8[] a, const u8[] b, u32 x)
requires a.len >= 32
requires b.len >= 32
{
    if (likely(target_has("avx2"))) {
        return avx2_fn(x);
    }
    if (unlikely(cpu_has("avx2"))) {
        return avx2_fn(x);
    }
    return simd_mismatch_u8x32(a, 0, b, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(ok.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(ok.semantics.diagnostics));

		// 2. `likely` / `unlikely` MUST reject `secret bool` and non-`bool` arguments.
		for (const char* bad: {
				 "pub u32 f(secret bool c) { return likely(c) ? 1 : 0; }",
				 "pub u32 f(secret bool c) { return unlikely(c) ? 1 : 0; }",
				 "pub u32 f(u32 x) { return likely(x) ? 1 : 0; }",
				 "pub u32 f(u32 x) { return unlikely(x) ? 1 : 0; }",
				 "pub bool f() { return target_has(\"bogus_isa_xyz\"); }",
				 "spec bool s() { return target_has(\"avx2\"); }",
				 "pub u32 f(const u16[] a, const u8[] b) { return simd_mismatch_u8x32(a, 0, b, 0); }",
				 "pub u32 f(const secret u8[] a, const u8[] b) { return simd_mismatch_u8x32(a, 0, b, 0); }",
			 })
		{
			CheckedSource checked = Check(bad);
			EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics)) << bad;
			EXPECT_TRUE(HasErrors(checked.semantics.diagnostics)) << bad;
		}

		// 3. `simd_mismatch_u8x32` propagates `secret` cleanly when returning `secret u32`.
		CheckedSource sec_ok = Check(R"rhn(
pub secret u32 sec_cmp(const secret u8[] a, const u8[] b)
requires a.len >= 32
requires b.len >= 32
{
    return simd_mismatch_u8x32(a, 0, b, 0);
}
)rhn");
		EXPECT_FALSE(HasErrors(sec_ok.parse_result.diagnostics));
		EXPECT_FALSE(HasErrors(sec_ok.semantics.diagnostics));

		// 4. User-defined functions shadowing `likely`, `unlikely`, `target_has`, or `cpu_has`
		//    MUST NEVER unlock `target_feature(...)` calls!
		for (const char* shadow_bad: {
				 "target_feature(\"avx2\") u32 k(u32 x) { return x; }\n"
				 "bool likely(bool c) { return true; }\n"
				 "pub u32 f(u32 x) { if (likely(cpu_has(\"avx2\"))) { return k(x); } return x; }\n",
				 "target_feature(\"avx2\") u32 k(u32 x) { return x; }\n"
				 "bool target_has(const u8[] s) { return true; }\n"
				 "pub u32 f(u32 x) { if (target_has(\"avx2\")) { return k(x); } return x; }\n",
				 "target_feature(\"avx2\") u32 k(u32 x) { return x; }\n"
				 "bool cpu_has(const u8[] s) { return true; }\n"
				 "pub u32 f(u32 x) { if (cpu_has(\"avx2\")) { return k(x); } return x; }\n",
			 })
		{
			CheckedSource checked = Check(shadow_bad);
			EXPECT_FALSE(HasErrors(checked.parse_result.diagnostics)) << shadow_bad;
			EXPECT_TRUE(HasErrors(checked.semantics.diagnostics)) << shadow_bad;
		}
	}
}  // namespace
