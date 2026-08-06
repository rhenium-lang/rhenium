#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <string>
#include <string_view>

namespace
{
	using namespace Rhenium;

	struct Checked
	{
		ParseResult   parsed;
		SemanticModel model;
	};

	Checked TypeCheck(std::string source)
	{
		Checked checked;
		checked.parsed = Parser(source).ParseModule();
		if (!HasErrors(checked.parsed.diagnostics) && checked.parsed.module)
			checked.model = TypeChecker().Check(*checked.parsed.module);
		return checked;
	}

	bool HasMessage(const Checked& checked, std::string_view needle)
	{
		for (const Diagnostic& diagnostic: checked.model.diagnostics)
			if (diagnostic.message.find(needle) != std::string::npos
			    || diagnostic.detail.find(needle) != std::string::npos)
				return true;
		return false;
	}

	TEST(RheniumTypeChecker, AcceptsNonstandardIntegerWidthsWithoutPromotions)
	{
		Checked checked = TypeCheck(R"rhn(u24 combine(u24 high, u24 low) {
    const u6 shift = 6u6;
    const u24 mask = 63u24;
    return (high << shift) | (low & mask);
}
i17 signed_value(i17 value) { return value + 1i17; }
u1 bit(bool flag) { return flag ? 1u1 : 0u1; }
)rhn");
		EXPECT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(checked.model.type_checked);
	}

	TEST(RheniumTypeChecker, RejectsUnknownAndOutOfRangeIntegerTypes)
	{
		Checked checked = TypeCheck(R"rhn(u0 zero() { return 0; }
u65536 too_wide() { return 0; }
mystery unknown(mystery value) { return value; }
)rhn");
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "between 1 and 65535"));
		EXPECT_TRUE(HasMessage(checked, "unknown type `mystery`"));
	}

	TEST(RheniumTypeChecker, SupportsExactIeeeFloatWidthsArithmeticAndExplicitConversions)
	{
		Checked checked = TypeCheck(R"rhn(
float16 half(float16 value) { return value + 1.0; }
float32 single(float32 left, float32 right) {
    var float32 result = left * right;
    result += .5;
    result /= 2.0;
    return result;
}
float64 from_integer(u32 value) { return float64(value); }
void assign(out float64 destination) { destination = 1.25; }
float32 contextual_conversion() { return float32(1.25); }
float64 widen(float32 value) { return float64(value); }
float32 narrow(float64 value) { return float32(value); }
float128 quad(float128 value) { return -value / 3.0; }
bool ordered(float64 left, float64 right) { return left <= right && left != right; }
)rhn");
		EXPECT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(checked.model.type_checked);
		EXPECT_EQ(checked.model.functions.at("half").return_type, Type::Float(16));
		EXPECT_EQ(checked.model.functions.at("single").return_type, Type::Float(32));
		EXPECT_EQ(checked.model.functions.at("from_integer").return_type, Type::Float(64));
		EXPECT_EQ(checked.model.functions.at("contextual_conversion").return_type, Type::Float(32));
		EXPECT_EQ(checked.model.functions.at("quad").return_type, Type::Float(128));
		EXPECT_TRUE(Type::Float(8).IsError());
	}

	TEST(RheniumTypeChecker, RejectsImplicitFloatWidthsInvalidOperatorsAndUnprovedFloatToInteger)
	{
		Checked checked = TypeCheck(R"rhn(
float64 implicit_width(float32 value) { return value; }
float32 mixed_width(float32 left, float64 right) { return left + right; }
float32 mixed_kind(float32 value, u32 count) { return value + count; }
float32 remainder(float32 value) { return value % 2.0; }
float32 bitwise(float32 value) { return value & 1.0; }
float32 complement(float32 value) { return ~value; }
u32 truncate(float32 value) { return u32(value); }
void bad_augmented(float32 value) { value %= 2.0; }
void bad_extent(float32 count) { var u8[count] bytes; }
float8 ambiguous(float8 value) { return value; }
float32 abbreviated() { return 1.0f32; }
)rhn");
		EXPECT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "expected float64, got float32"));
		EXPECT_TRUE(HasMessage(checked, "same exact type"));
		EXPECT_TRUE(HasMessage(checked, "operator `%` is not defined"));
		EXPECT_TRUE(HasMessage(checked, "operator `&` is not defined"));
		EXPECT_TRUE(HasMessage(checked, "integer unary operator"));
		EXPECT_TRUE(HasMessage(checked, "float-to-integer conversion"));
		EXPECT_TRUE(HasMessage(checked, "supports only `+=`, `-=`, `*=`, and `/=`"));
		EXPECT_TRUE(HasMessage(checked, "runtime array extent must have an unsigned integer type"));
		EXPECT_TRUE(HasMessage(checked, "does not identify a floating-point format"));
		EXPECT_TRUE(HasMessage(checked, "invalid floating-point suffix `f32`"));
	}

	TEST(RheniumTypeChecker, DoesNotReuseIntegerIntervalsAcrossRoundedFloatConversions)
	{
		Checked checked = TypeCheck(R"rhn(
bool rounded_values_compare() {
    return float16(65535u16) == float16(65534u16);
}
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(checked.model.diagnostics));
		const Expr* comparison =
			checked.parsed.module->declarations[0]->function->body->statements[0]->expression.get();
		const ExpressionInfo* info = checked.model.Get(comparison);
		ASSERT_NE(info, nullptr);
		EXPECT_FALSE(info->interval.known);
	}

	TEST(RheniumTypeChecker, ReservesBuiltinTypeNamesAtTopLevel)
	{
		Checked checked = TypeCheck(R"rhn(
enum float32: u8 { zero }
const u32 u16 = 1u32;
void bool() {}
)rhn");
		EXPECT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "top-level name `float32` is reserved as a type name"));
		EXPECT_TRUE(HasMessage(checked, "top-level name `u16` is reserved as a type name"));
		EXPECT_TRUE(HasMessage(checked, "top-level name `bool` is reserved as a type name"));
	}

	TEST(RheniumTypeChecker, ValidatesTheImplementedForeignExportAbiSurface)
	{
		Checked valid = TypeCheck(R"rhn(
module interop.math;
enum Mode: u8 { disabled, enabled }
export c u32 c_value(u32 value) { return value; }
export c++ Mode cpp_value(Mode value) { return value; }
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(valid.model.diagnostics));

		Checked widths = TypeCheck(R"rhn(
export c u24 wide(u24 value) { return value; }
export c float16 half(float16 value) { return value; }
)rhn");
		ASSERT_FALSE(HasErrors(widths.parsed.diagnostics));
		EXPECT_TRUE(HasMessage(widths, "supported foreign ABI representation"));
		EXPECT_TRUE(HasMessage(widths, "8-, 16-, 32-, and 64-bit"));
		EXPECT_TRUE(HasMessage(widths, "float16"));

		Checked invalid_namespace = TypeCheck(R"rhn(
module interop.namespace;
export c++ u32 value(u32 input) { return input; }
)rhn");
		EXPECT_TRUE(HasMessage(invalid_namespace, "not a valid C++ namespace name"));

		Checked invalid_case = TypeCheck(R"rhn(
enum Mode: u8 { concept }
export c++ Mode choose(Mode value) { return value; }
)rhn");
		EXPECT_TRUE(HasMessage(invalid_case, "not a valid C++ enumerator name"));

		Checked declarations = TypeCheck(R"rhn(
export extern u32 contradictory(u32 value);
)rhn");
		EXPECT_TRUE(HasMessage(declarations, "exported function must have a body"));
		EXPECT_TRUE(HasMessage(declarations, "both `export` and `extern`"));

		Checked collision = TypeCheck(R"rhn(
module x;
u32 _ZN1x3addEj(u32 value) { return value; }
export c++ u32 add(u32 value) { return value; }
)rhn");
		EXPECT_TRUE(HasMessage(collision, "produced by multiple declarations"));
	}

	TEST(RheniumTypeChecker, DoesNotUnderApproximateWideIntegerMatchDomains)
	{
		Checked checked = TypeCheck(R"rhn(i32 classify(u65 value) {
    match value {
        0u65..=18446744073709551615u65 => { return 0i32; }
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(checked, "match is not exhaustive"));
	}

	TEST(RheniumTypeChecker, ValidatesLiteralSpellingEscapesAndByteCardinality)
	{
		Checked checked = TypeCheck(R"rhn(const u8 bad_separator = 1__2u8;
const u8 bad_escape = b'\q';
const u8 too_many = b'ab';
const u8[1] bad_hex = b"\xgg";
)rhn");
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "digit separators"));
		EXPECT_TRUE(HasMessage(checked, "unknown escape"));
		EXPECT_TRUE(HasMessage(checked, "exactly one byte"));
		EXPECT_TRUE(HasMessage(checked, "non-hexadecimal"));
	}

	TEST(RheniumTypeChecker, UsesDecimalRatherThanCStyleOctalForLeadingZeroes)
	{
		Checked checked = TypeCheck("const u8 nine = 09u8;");
		ASSERT_FALSE(HasErrors(checked.model.diagnostics));
		const Expr*           value = checked.parsed.module->declarations[0]->global->value.get();
		const ExpressionInfo* info  = checked.model.Get(value);
		ASSERT_NE(info, nullptr);
		ASSERT_TRUE(info->interval.known);
		EXPECT_EQ(info->interval.lower, 9u);
	}

	TEST(RheniumTypeChecker, RejectsTopLevelNameCollisionsAcrossDeclarationKinds)
	{
		Checked checked = TypeCheck(R"rhn(const u8 duplicate = 1u8;
u8 duplicate() { return 2u8; }
enum duplicate: u8 { value }
)rhn");
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		std::size_t duplicate_count = 0;
		for (const Diagnostic& diagnostic: checked.model.diagnostics)
			if (diagnostic.message.find("duplicate top-level") != std::string::npos)
				++duplicate_count;
		EXPECT_EQ(duplicate_count, 2u);
	}

	TEST(RheniumTypeChecker, ValidatesEnumValuesAgainstTheirRepresentation)
	{
		Checked checked = TypeCheck(R"rhn(enum Overflow: u2 { a = 3u2, b }
enum WrongSuffix: u8 { a = 1u16 }
enum NotConstant: u8 { a = true }
enum DuplicateCase: u8 { a, a }
)rhn");
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "does not fit u2"));
		EXPECT_TRUE(HasMessage(checked, "suffix must match"));
		EXPECT_TRUE(HasMessage(checked, "must be an integer literal"));
		EXPECT_TRUE(HasMessage(checked, "duplicate enum case"));
	}

	TEST(RheniumTypeChecker, EnforcesMutabilityAndLvalueRules)
	{
		Checked checked = TypeCheck(R"rhn(i32 bad() {
    const i32 fixed = 1i32;
    fixed = 2i32;
    1i32 = 2i32;
    return fixed;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked, "not mutable"));
		EXPECT_TRUE(HasMessage(checked, "not an lvalue"));
	}

	TEST(RheniumTypeChecker, ChecksCallArityTypesAndExplicitConversions)
	{
		Checked checked = TypeCheck(R"rhn(u16 widen(u16 value) { return value; }
u16 bad(u8 narrow) {
    widen();
    widen(narrow);
    widen(1u16, 2u16);
    return widen(u16(narrow));
}
)rhn");
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "wrong number of arguments"));
		EXPECT_TRUE(HasMessage(checked, "expected u16, got u8"));
		const auto found = checked.model.functions.find("bad");
		ASSERT_NE(found, checked.model.functions.end());
		EXPECT_EQ(found->second.return_type.ToString(), "u16");
	}

	TEST(RheniumTypeChecker, EnforcesParameterQualifiersAndAggregateAbi)
	{
		Checked checked = TypeCheck(R"rhn(extern void bad_noalias(noalias u8 scalar);
extern void bad_out(out u8[] bytes);
extern void bad_array(u8[4] bytes);
)rhn");
		EXPECT_TRUE(HasMessage(checked, "`noalias` requires"));
		EXPECT_TRUE(HasMessage(checked, "`out` currently requires"));
		EXPECT_TRUE(HasMessage(checked, "by-value array parameters"));
	}

	TEST(RheniumTypeChecker, ProvesRequiredDisjointnessAtEverySafeLanguageCallSite)
	{
		Checked accepted = TypeCheck(R"rhn(
void separate(noalias const u8[] source, noalias u8[] destination) {}

void distinct_locals() {
    const u8[1] source = b"x";
    var u8[1] destination;
    separate(source, destination);
}

void forward(noalias const u8[] source, noalias u8[] destination) {
    separate(source, destination);
}

void write_pair(out u8 first, out u8 second) {
    first = 1u8;
    second = 2u8;
}

void distinct_out_locals() {
    var u8 first = 0u8;
    var u8 second = 0u8;
    write_pair(first, second);
}

void forward_out(out u8 first, out u8 second) {
    write_pair(first, second);
}

void write_with_view(out u8 value, u8[] bytes) {}

void distinct_out_and_view() {
    var u8 value = 0u8;
    var u8[1] bytes;
    write_with_view(value, bytes);
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked rejected = TypeCheck(R"rhn(
void separate(noalias const u8[] source, noalias u8[] destination) {}

void same_local() {
    var u8[1] bytes;
    separate(bytes, bytes);
}

void possibly_overlapping(const u8[] source, u8[] destination) {
    separate(source, destination);
}

void write_pair(out u8 first, out u8 second) {}

void same_out_local() {
    var u8 value = 0u8;
    write_pair(value, value);
}

void write_with_view(out u8 value, u8[] bytes) {}

void out_aliases_view() {
    var u8[1] bytes;
    write_with_view(bytes[0usize], bytes);
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected, "cannot prove `noalias` arguments 1 and 2"));
		EXPECT_TRUE(HasMessage(rejected, "cannot prove `out` arguments 1 and 2"));
	}

	TEST(RheniumTypeChecker, RequiresContractsAndExternContractsToBePureAndTyped)
	{
		Checked accepted = TypeCheck(R"rhn(
bool below_ten(u32 value) {
    return value < 10u32;
}

u32 bounded(u32 value)
requires below_ten(value)
{
    return value;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked rejected = TypeCheck(R"rhn(
extern bool external_predicate();
extern bool malformed_contract(u32 value) requires unknown < value;

bool mutate(out u32 value) {
    value = 0u32;
    return true;
}

bool transitively_mutate(u32 value) {
    return mutate(value);
}

bool unproved_totality(u32 value) {
    while (value > 0u32) {
        value -= 1u32;
    }
    return true;
}

u32 from_external(u32 value) requires external_predicate() { return value; }
u32 from_out(u32 value) requires mutate(value) { return value; }
u32 from_transitive_effect(u32 value) requires transitively_mutate(value) { return value; }
u32 from_unproved_totality(u32 value) requires unproved_totality(value) { return value; }
u32 from_io(u32 value) requires write_stdout(b"x") >= 0isize { return value; }
)rhn");
		EXPECT_TRUE(HasMessage(rejected, "unknown name `unknown`"));
		EXPECT_TRUE(HasMessage(rejected, "must call only pure, defined functions"));
		EXPECT_TRUE(HasMessage(rejected, "`requires` expressions must be pure"));
	}

	TEST(RheniumTypeChecker, ChecksLoopControlAndFunctionTermination)
	{
		Checked checked = TypeCheck(R"rhn(i32 missing(bool condition) {
    break;
    continue;
    if (condition) { return 1i32; }
}
)rhn");
		EXPECT_TRUE(HasMessage(checked, "`break` used outside"));
		EXPECT_TRUE(HasMessage(checked, "`continue` used outside"));
		EXPECT_TRUE(HasMessage(checked, "not every path"));
	}

	TEST(RheniumTypeChecker, ChecksCForConditionsAndInitializerScope)
	{
		Checked checked = TypeCheck(R"rhn(void invalid() {
    for (var u32 index = 0u32; index; index += 1u32) {}
    index = 0u32;
}
)rhn");
		EXPECT_TRUE(HasMessage(checked, "C-style for-loop condition must have type bool"));
		EXPECT_TRUE(HasMessage(checked, "unknown name `index`"));
	}

	TEST(RheniumTypeChecker, ValidatesFunctionLocalGotoTargetsAndScopeEntry)
	{
		Checked accepted = TypeCheck(R"rhn(
void valid(bool stop) {
again:
    if (stop) { goto done; }
    goto again;
done:
    return;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked rejected = TypeCheck(R"rhn(
void missing() {
    goto nowhere;
}
void duplicate() {
same:
same:
    return;
}
void nested(bool condition) {
    if (condition) {
inside:
        return;
    }
    goto inside;
}
void crosses_initialization() {
    goto finished;
    var u8 value = 1u8;
finished:
    return;
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected, "unknown label `nowhere`"));
		EXPECT_TRUE(HasMessage(rejected, "duplicate label `same`"));
		EXPECT_TRUE(HasMessage(rejected, "nested inside structured control flow"));
		EXPECT_TRUE(HasMessage(rejected, "crosses initialization of `value`"));
	}

	TEST(RheniumTypeChecker, ForbidsFunctionCallsButAllowsConversionsInsideWrappingBlocks)
	{
		Checked accepted = TypeCheck(R"rhn(
extern u8 obtain();

u8 converted(u16 input) {
    const u8 obtained = obtain();
    var u8 value = 0u8;
    wrapping {
        value = u8(input) + obtained;
    }
    return value;
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked     rejected    = TypeCheck(R"rhn(
extern u8 obtain();
u8 direct() {
    wrapping {
        return obtain();
    }
}
u8 nested() {
    wrapping {
        return u8(obtain());
    }
}
void hosted() {
    wrapping {
        print(b"not allowed");
    }
}
)rhn");
		std::size_t call_errors = 0;
		for (const Diagnostic& diagnostic: rejected.model.diagnostics)
			if (diagnostic.message.find("function calls are not allowed inside a `wrapping` block")
			    != std::string::npos)
				++call_errors;
		EXPECT_EQ(call_errors, 3u);
		EXPECT_FALSE(HasMessage(rejected, "explicit conversion requires"));
	}

	TEST(RheniumTypeChecker, InfersSequenceMembersIndexesAndBitExtraction)
	{
		Checked checked = TypeCheck(R"rhn(u8 inspect(const u8[] bytes)
requires bytes.len > 0usize
{
    const usize length = bytes.len;
    const u8 first = bytes[0usize];
    const u4 low = first.bits[0usize..4usize];
    return u8(low);
}
)rhn");
		EXPECT_FALSE(HasErrors(checked.model.diagnostics));
	}

	TEST(RheniumTypeChecker, RejectsSignedIndexesAndInvalidBitRanges)
	{
		Checked checked = TypeCheck(R"rhn(u8 bad(const u8[] bytes, isize index) {
	    const u8 value = bytes[index];
	    var u8 shifted = value;
	    shifted <<= 1i8;
	    return value.bits[7usize..9usize];
	}
	)rhn");
		EXPECT_TRUE(HasMessage(checked, "index must be an unsigned integer"));
		EXPECT_TRUE(HasMessage(checked, "shift count must be an unsigned integer"));
		EXPECT_TRUE(HasMessage(checked, "bit extraction bounds"));
	}
}  // namespace
