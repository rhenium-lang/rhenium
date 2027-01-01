#include "ModuleInterface.h"
#include "Parser.h"
#include "Semantics.h"

#include <gtest/gtest.h>

#include <memory>
#include <string>
#include <string_view>
#include <vector>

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

	TEST(RheniumTypeChecker, ContextuallyTypesIdealIntegerExpressionsRecursively)
	{
		Checked checked = TypeCheck(R"rhn(
bool is_gregorian_leap_year(u32 year) {
    return year % 400 == 0 || year % 4 == 0 && year % 100 != 0;
}

u32 identity(u32 value) { return value; }

u32 nested() { return (1 + 2) + (3 + 4); }
u32 nested_with_value(u32 value) { return value + (1 + 2); }
u32 value_on_right(u32 value) { return (1 + 2) + value; }
u32 argument() { return identity(1 + 2); }
u32 converted() { return u32(1 + 2); }
u32 selected(bool choose, u32 value) { return choose ? 1 : value; }
i32 negative() { return -1; }

void assignments(out u32 destination) {
    destination = 1 + 2;
    destination += 1;
    destination <<= 1;
}

u8 first(const u8[] values) { return values[0]; }
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(checked.model.diagnostics));
		ASSERT_TRUE(checked.model.type_checked);
		for (const auto& [expression, information]: checked.model.expressions)
		{
			(void)expression;
			EXPECT_NE(information.type.kind, Type::Kind::UntypedInteger);
		}

		const FunctionDecl& nested = *checked.parsed.module->declarations[2]->function;
		const Expr*         sum    = nested.body->statements.front()->expression.get();
		ASSERT_NE(sum, nullptr);
		ASSERT_NE(sum->first, nullptr);
		ASSERT_NE(sum->second, nullptr);
		const Type u32_type = Type::Integer(32, false, "u32");
		EXPECT_EQ(checked.model.Get(sum)->type, u32_type);
		EXPECT_EQ(checked.model.Get(sum->first.get())->type, u32_type);
		EXPECT_EQ(checked.model.Get(sum->second.get())->type, u32_type);
		EXPECT_EQ(checked.model.Get(sum->first->first.get())->type, u32_type);
		EXPECT_EQ(checked.model.Get(sum->first->second.get())->type, u32_type);

		const FunctionDecl& first = *checked.parsed.module->declarations.back()->function;
		const Expr*         index = first.body->statements.front()->expression->second.get();
		ASSERT_NE(index, nullptr);
		EXPECT_EQ(checked.model.Get(index)->type, Type::Integer(64, false, "usize"));
	}

	TEST(RheniumTypeChecker, RejectsAmbiguousOrUnrepresentableIdealIntegersWithoutPromotingValues)
	{
		Checked checked = TypeCheck(R"rhn(
void ambiguous() { 1 + 2; }
bool ambiguous_comparison() { return 1 < 2; }
u8 too_large() { return 256; }
u32 negative_unsigned() { return -1; }
u8 outer_type_does_not_convert_operand(u16 value) { return value + 1; }
u8 suffix_is_binding(u8 value) { return value + 1u16; }
float64 untyped_integer_to_float() { return float64(1 + 2); }
bool untyped_integer_to_bool() { return bool(1); }
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_TRUE(HasErrors(checked.model.diagnostics));
		EXPECT_TRUE(
			HasMessage(checked, "cannot infer a concrete type for ideal integer expression")
		);
		EXPECT_TRUE(HasMessage(checked, "ideal integer comparison operands"));
		EXPECT_TRUE(HasMessage(checked, "literal `256` does not fit u8"));
		EXPECT_TRUE(HasMessage(checked, "negative ideal integer expression"));
		EXPECT_TRUE(HasMessage(checked, "expected u8, got u16"));
		EXPECT_TRUE(HasMessage(checked, "same exact type"));
		EXPECT_TRUE(
			HasMessage(checked, "an explicit conversion to float64 provides no integer type")
		);
		EXPECT_TRUE(HasMessage(checked, "an explicit conversion to bool provides no integer type"));
	}

	TEST(RheniumTypeChecker, UsesUsizeForOtherwiseUntypedIntegerOnlyPositions)
	{
		Checked checked = TypeCheck(R"rhn(
const u8[4] table = lut(default = 0) {
    0..=3 => 0..=3;
};

u8 low_byte(u32 value) { return value.bits[0..8]; }

void local_array() {
    u8[(1 + 2)] values;
    values[0] = 1;
}
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(checked.model.diagnostics));
		const Type usize_type = Type::Integer(64, false, "usize");

		const Expr& table = *checked.parsed.module->declarations[0]->global->value;
		ASSERT_GE(table.arguments.size(), 2u);
		const Expr& key_range = *table.arguments[0];
		EXPECT_EQ(checked.model.Get(key_range.first.get())->type, usize_type);
		EXPECT_EQ(checked.model.Get(key_range.second.get())->type, usize_type);

		const Expr& extraction =
			*checked.parsed.module->declarations[1]->function->body->statements[0]->expression;
		const Expr& bit_range = *extraction.second;
		EXPECT_EQ(checked.model.Get(bit_range.first.get())->type, usize_type);
		EXPECT_EQ(checked.model.Get(bit_range.second.get())->type, usize_type);

		const Stmt& local = *checked.parsed.module->declarations[2]->function->body->statements[0];
		EXPECT_EQ(checked.model.Get(local.array_extent.get())->type, usize_type);
	}

	TEST(RheniumTypeChecker, ReportsOneErrorForAnInvalidContextualConditionalBranch)
	{
		Checked checked = TypeCheck(R"rhn(
u8 selected(bool choose) { return choose ? 256 : 0; }
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		ASSERT_EQ(checked.model.diagnostics.size(), 1u);
		EXPECT_TRUE(HasMessage(checked, "literal `256` does not fit u8"));
	}

	TEST(RheniumTypeChecker, DoesNotCascadeFailedIdealSpecializationDiagnostics)
	{
		Checked checked = TypeCheck(R"rhn(
u8 converted() { return u8(256 + 0); }
u8 indexed(const u8[] values) { return values[-1]; }
u8 extracted(u16 value) { return value.bits[-1..8]; }
void allocated() { u8[-1] values; }
void shifted(out u8 value) { value <<= -1; }
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		ASSERT_EQ(checked.model.diagnostics.size(), 5u);
		EXPECT_TRUE(HasMessage(checked, "literal `256` does not fit u8"));
		EXPECT_TRUE(HasMessage(checked, "negative ideal integer expression"));
		EXPECT_FALSE(HasMessage(checked, "unsupported explicit conversion"));
		EXPECT_FALSE(HasMessage(checked, "index must be an unsigned integer"));
		EXPECT_FALSE(
			HasMessage(checked, "runtime array extent must have an unsigned integer type")
		);
		EXPECT_FALSE(
			HasMessage(checked, "augmented-assignment shift count must be an unsigned integer")
		);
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
    float32 result = left * right;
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
void bad_extent(float32 count) { u8[count] bytes; }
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
void bad_out_array(out u8[4] bytes) {}
extern void bad_array(u8[4] bytes);
)rhn");
		EXPECT_TRUE(HasMessage(checked, "`noalias` requires"));
		EXPECT_TRUE(HasMessage(checked, "extern function `out` parameter cannot write a slice"));
		EXPECT_TRUE(HasMessage(checked, "`out` currently requires"));
		EXPECT_TRUE(HasMessage(checked, "by-value array parameters"));
	}

	TEST(RheniumTypeChecker, ProvesRequiredDisjointnessAtEverySafeLanguageCallSite)
	{
		Checked accepted = TypeCheck(R"rhn(
void separate(noalias const u8[] source, noalias u8[] destination) {}

void distinct_locals() {
    const u8[1] source = b"x";
    u8[1] destination;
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
    u8 first = 0u8;
    u8 second = 0u8;
    write_pair(first, second);
}

void forward_out(out u8 first, out u8 second) {
    write_pair(first, second);
}

void write_with_view(out u8 value, u8[] bytes) {}

void distinct_out_and_view() {
    u8 value = 0u8;
    u8[1] bytes;
    write_with_view(value, bytes);
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked rejected = TypeCheck(R"rhn(
void separate(noalias const u8[] source, noalias u8[] destination) {}

void same_local() {
    u8[1] bytes;
    separate(bytes, bytes);
}

void possibly_overlapping(const u8[] source, u8[] destination) {
    separate(source, destination);
}

void write_pair(out u8 first, out u8 second) {}

void same_out_local() {
    u8 value = 0u8;
    write_pair(value, value);
}

void write_with_view(out u8 value, u8[] bytes) {}

void out_aliases_view() {
    u8[1] bytes;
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
    for (u32 index = 0u32; index; index += 1u32) {}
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
    u8 value = 1u8;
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
    u8 value = 0u8;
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
	    u8 shifted = value;
	    shifted <<= 1i8;
	    return value.bits[7usize..9usize];
	}
	)rhn");
		EXPECT_TRUE(HasMessage(checked, "index must be an unsigned integer"));
		EXPECT_TRUE(HasMessage(checked, "shift count must be an unsigned integer"));
		EXPECT_TRUE(HasMessage(checked, "bit extraction bounds"));
	}

	TEST(RheniumTypeChecker, EnforcesGhostOnlySpecLemmaAndForallRules)
	{
		Checked accepted = TypeCheck(R"rhn(
spec u64 tri(u32 n)
decreases n
{
    if (n == 0) {
        return 0;
    }
    return tri(n - 1) + u64(n);
}

lemma tri_zero()
ensures tri(0) == 0
{
}

u32 check_arr(const u32[] xs)
requires xs.len > 0
requires forall (usize i in 0..xs.len) xs[i] <= 10
ensures tri(0) == 0
{
    tri_zero();
    assert forall (usize i in 0..xs.len) xs[i] <= 10;
    return xs[0];
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked rejected = TypeCheck(R"rhn(
spec u32 pure_fn(u32 x) { return x; }

lemma id_lemma(u32 x)
ensures pure_fn(x) == x
{
}

u32 runtime_spec_call(u32 x) {
    return pure_fn(x);
}

u32 runtime_lemma_value(u32 x) {
    u32 y = id_lemma(x);
    return y;
}

bool runtime_forall(const u32[] xs) {
    return forall (usize i in 0..xs.len) xs[i] == 0;
}

void bad_forall_body(const u32[] xs)
requires forall (usize i in 0..xs.len) xs[i]
{
}

spec void void_spec() {
}

spec u32 out_spec(out u32 x) {
    return x;
}

spec u32 bad_rec(u32 n) {
    if (n == 0) { return 0; }
    return bad_rec(n - 1);
}
)rhn");
		EXPECT_TRUE(HasMessage(rejected, "may only be called in specifications"));
		EXPECT_TRUE(HasMessage(rejected, "lemma"));
		EXPECT_TRUE(HasMessage(rejected, "`forall`"));
		EXPECT_TRUE(HasMessage(rejected, "bool"));
		EXPECT_TRUE(HasMessage(rejected, "void"));
		EXPECT_TRUE(HasMessage(rejected, "out"));
		EXPECT_TRUE(HasMessage(rejected, "decreases"));
	}

	TEST(RheniumTypeChecker, RejectsImmutableArraysPassedToMutableSliceParameters)
	{
		Checked accepted = TypeCheck(R"rhn(
const u8[4] ro = b"abcd";
void read_only(const u8[] bytes) {}
void mutate(u8[] bytes) {}
void caller() {
    const u8[4] local_ro = b"abcd";
    u8[4] local_rw = b"abcd";
    read_only(ro);
    read_only(local_ro);
    read_only(local_rw);
    read_only(b"abcd");
    mutate(local_rw);
}
)rhn");
		EXPECT_FALSE(HasErrors(accepted.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(accepted.model.diagnostics));

		Checked global_rejected = TypeCheck(R"rhn(
const u8[4] ro = b"abcd";
void mutate(u8[] bytes) {}
void caller() { mutate(ro); }
)rhn");
		EXPECT_TRUE(HasMessage(global_rejected, "cannot pass immutable array to mutable slice"));

		Checked local_rejected = TypeCheck(R"rhn(
void mutate(u8[] bytes) {}
void caller() {
    const u8[4] local_ro = b"abcd";
    mutate(local_ro);
}
)rhn");
		EXPECT_TRUE(HasMessage(local_rejected, "cannot pass immutable array to mutable slice"));

		Checked literal_rejected = TypeCheck(R"rhn(
void mutate(u8[] bytes) {}
void caller() { mutate(b"abcd"); }
)rhn");
		EXPECT_TRUE(HasMessage(literal_rejected, "cannot pass immutable array to mutable slice"));

		Checked nested_rejected = TypeCheck(R"rhn(
void mutate(u8[] bytes) {}
void caller() {
    const u8[4][2] rows = b"abcd";
    mutate(rows[0]);
}
)rhn");
		EXPECT_TRUE(HasMessage(nested_rejected, "cannot pass immutable array to mutable slice"));
	}

	TEST(RheniumTypeChecker, RejectsReturningAnExpressionFromAVoidFunction)
	{
		Checked checked = TypeCheck(R"rhn(
void helper() {}
void first() { return helper(); }
void second() { return print(b"ok"); }
)rhn");
		ASSERT_FALSE(HasErrors(checked.parsed.diagnostics));
		EXPECT_TRUE(HasMessage(checked, "void function cannot return a value"));
	}

	TEST(RheniumTypeChecker, ValidatesGlobalConstantInitializersInFrontend)
	{
		Checked valid = TypeCheck(R"rhn(
const i32 a = -1;
const i32 b = a;
const float64 f = 1.25;
const float64 g = -f;
const u8[3] s = b"abc";
const u8[3] t = s;
)rhn");
		EXPECT_FALSE(HasErrors(valid.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(valid.model.diagnostics));

		Checked non_constant_call = TypeCheck(R"rhn(
i32 runtime_value() { return 1; }
const i32 bad = runtime_value();
)rhn");
		EXPECT_TRUE(HasMessage(non_constant_call, "global constant initializer cannot call"));

		Checked forward_reference = TypeCheck(R"rhn(
const i32 first = second;
const i32 second = 1;
)rhn");
		EXPECT_TRUE(HasMessage(forward_reference, "before its declaration"));

		Checked float_binary = TypeCheck(R"rhn(
const float64 sum = 1.0 + 2.0;
)rhn");
		EXPECT_TRUE(HasMessage(float_binary, "global floating-point constant must be a literal"));
	}

	TEST(RheniumTypeChecker, SupportsIntegerMinConstantsAndMinimumSignedLiterals)
	{
		Checked valid = TypeCheck(R"rhn(
const u8 min_u8 = u8.min;
const u64 min_u64 = u64.min;
const usize min_usize = usize.min;
const u128 min_u128 = u128.min;
const i1 min_i1 = i1.min;
const i8 min_i8 = i8.min;
const i32 min_i32 = i32.min;
const i64 min_i64 = i64.min;
const isize min_isize = isize.min;
const i1 lit_i1 = -1i1;
const i8 lit_i8 = -128i8;
const i32 lit_i32 = -2147483648;
const i32 lit_i32_s = -2147483648i32;
const i64 lit_i64 = -9223372036854775808;
const i64 lit_i64_s = -9223372036854775808i64;
const i8 conv_min = i8(-128);
const i32 derived = min_i32 + 1;

i32 classify(i8 value) {
    match value {
        -128..=-1 => { return -1; }
        0 => { return 0; }
        1..=127 => { return 1; }
    }
}
)rhn");
		EXPECT_FALSE(HasErrors(valid.parsed.diagnostics));
		EXPECT_FALSE(HasErrors(valid.model.diagnostics));

		Checked out_of_range = TypeCheck(R"rhn(
const i8 bad_i8 = -129i8;
const i32 bad_i32 = -2147483649;
const i64 bad_i64 = -9223372036854775809i64;
const u8 bad_u8 = -1u8;
const i128 bad_min = i128.min;
)rhn");
		EXPECT_TRUE(HasMessage(out_of_range, "does not fit i8"));
		EXPECT_TRUE(HasMessage(out_of_range, "does not fit i32"));
		EXPECT_TRUE(HasMessage(out_of_range, "does not fit i64"));
		EXPECT_TRUE(HasMessage(out_of_range, "cannot be represented as u8"));
		EXPECT_TRUE(HasMessage(out_of_range, "`i128.min` exceeds the current 64-bit constant domain"));

		Checked non_exhaustive = TypeCheck(R"rhn(
i32 incomplete(i8 value) {
    match value {
        -127..=127 => { return 0; }
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(non_exhaustive, "match is not exhaustive"));
	}

	TEST(RheniumTypeChecker, EvaluatesSizeofAlignofAndValidatesStatementRules)
	{
		Checked valid = TypeCheck(R"rhn(
const usize s_bool = sizeof(bool);
const usize s_u8 = sizeof(u8);
const usize s_u24 = sizeof(u24);
const usize s_u64 = sizeof(u64);
const usize s_u128 = sizeof(u128);
const usize s_f32 = sizeof(float32);
const usize s_f128 = sizeof(float128);
const usize s_ptr = sizeof(const u8*);
const usize s_slice = sizeof(const u8[]);
const usize s_arr = sizeof(u32[8]);
const usize a_u24 = alignof(u24);
const usize a_u128 = alignof(u128);
const usize a_slice = alignof(u8[]);
const usize a_arr = alignof(u32[8]);

void step(u32 x) {
    x++;
    x--;
}
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(valid.model.diagnostics));
		auto global_value = [&](std::size_t index)
		{
			const Expr* expr = valid.parsed.module->declarations[index]->global->value.get();
			const ExpressionInfo* info = valid.model.Get(expr);
			return info && info->interval.known ? info->interval.lower : 999999u;
		};
		EXPECT_EQ(global_value(0), 1u);   // sizeof(bool)
		EXPECT_EQ(global_value(1), 1u);   // sizeof(u8)
		EXPECT_EQ(global_value(2), 4u);   // sizeof(u24)
		EXPECT_EQ(global_value(3), 8u);   // sizeof(u64)
		EXPECT_EQ(global_value(4), 16u);  // sizeof(u128)
		EXPECT_EQ(global_value(5), 4u);   // sizeof(float32)
		EXPECT_EQ(global_value(6), 16u);  // sizeof(float128)
		EXPECT_EQ(global_value(7), 8u);   // sizeof(const u8*)
		EXPECT_EQ(global_value(8), 16u);  // sizeof(const u8[])
		EXPECT_EQ(global_value(9), 32u);  // sizeof(u32[8])
		EXPECT_EQ(global_value(10), 4u);  // alignof(u24)
		EXPECT_EQ(global_value(11), 16u); // alignof(u128)
		EXPECT_EQ(global_value(12), 8u);  // alignof(u8[])
		EXPECT_EQ(global_value(13), 4u);  // alignof(u32[8])

		Checked bad_sizeof = TypeCheck("const usize bad = sizeof(void);");
		EXPECT_TRUE(HasMessage(bad_sizeof, "`sizeof` is not defined for type `void`"));

		Checked bad_noop = TypeCheck("void f(u32 a, u32 b) { a + b; }");
		EXPECT_TRUE(HasMessage(bad_noop, "expression statement has no effect"));

		Checked bad_inc = TypeCheck(R"rhn(
void bad(float64 f, i1 tiny) {
    const u32 c = 1;
    c++;
    f++;
    tiny++;
}
)rhn");
		EXPECT_TRUE(HasMessage(bad_inc, "assignment target is not mutable"));
		EXPECT_TRUE(HasMessage(bad_inc, "concrete integer lvalue"));
		EXPECT_TRUE(HasMessage(bad_inc, "step `1` does not fit i1"));
	}

	TEST(RheniumTypeChecker, ValidatesStructLayoutsInvariantsConstFieldsAndCompoundLiterals)
	{
		Checked valid = TypeCheck(R"rhn(
struct Padded {
    u8 tag;
    u32 value;
    u8 tail;
}

struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
}

const usize s_padded = sizeof(Padded);
const usize a_padded = alignof(Padded);
const usize s_date = sizeof(Date);
const usize a_date = alignof(Date);
const Date k_epoch = { .year = 1970, .month = 1, .day = 1 };
const u8[3] k_bytes = { 1, 2, 3 };
const u16 k_epoch_year = k_epoch.year;

Date advance(Date d) {
    d.month = 2;
    return d;
}
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(valid.model.diagnostics));
		auto global_value = [&](std::size_t decl_index)
		{
			const Expr* expr = valid.parsed.module->declarations[decl_index]->global->value.get();
			const ExpressionInfo* info = valid.model.Get(expr);
			return info && info->interval.known ? info->interval.lower : 999999u;
		};
		EXPECT_EQ(global_value(2), 12u); // u8(0) + pad(3) + u32(4) + u8(8) + tailpad(3) = 12
		EXPECT_EQ(global_value(3), 4u);  // alignof(Padded) = 4
		EXPECT_EQ(global_value(4), 4u);  // u16(0) + u8(2) + u8(3) = 4
		EXPECT_EQ(global_value(5), 2u);  // alignof(Date) = 2

		Checked const_field = TypeCheck(R"rhn(
struct Date { const u16 year; u8 month; }
void bad(Date d) { d.year = 2027; }
)rhn");
		EXPECT_TRUE(HasMessage(const_field, "assignment target is not mutable"));

		Checked recursive = TypeCheck(R"rhn(
struct A { B b; }
struct B { A a; }
)rhn");
		EXPECT_TRUE(HasMessage(recursive, "recursive struct type"));

		Checked empty_struct = TypeCheck("struct Empty {}");
		EXPECT_TRUE(HasMessage(empty_struct, "must declare at least one field"));

		Checked bad_literals = TypeCheck(R"rhn(
struct Pair { u32 a; u32 b; }
void bad() {
    Pair p1 = { .a = 1, 2 };
    Pair p2 = { .a = 1 };
    Pair p3 = { .a = 1, .a = 2, .b = 3 };
    Pair p4 = { .a = 1, .c = 2 };
    u8[3] arr = { 1, 2 };
}
)rhn");
		EXPECT_TRUE(HasMessage(bad_literals, "cannot mix designated and positional"));
		EXPECT_TRUE(HasMessage(bad_literals, "missing initializer for field `b`"));
		EXPECT_TRUE(HasMessage(bad_literals, "duplicate initializer for field `a`"));
		EXPECT_TRUE(HasMessage(bad_literals, "has no field `c`"));
		EXPECT_TRUE(HasMessage(bad_literals, "array literal has 2 element(s), expected 3"));

		Checked uninit_inv = TypeCheck(R"rhn(
struct Pos { u32 v; invariant v > 0; }
extern Pos foreign_make();
void bad(usize n) {
    Pos p;
    Pos[n] arr;
}
)rhn");
		EXPECT_TRUE(HasMessage(uninit_inv, "contains struct invariants and requires an explicit initializer"));
		EXPECT_TRUE(HasMessage(uninit_inv, "runtime-sized array elements cannot require struct invariants"));
		EXPECT_TRUE(HasMessage(uninit_inv, "extern function cannot return a struct with invariants"));
	}

	TEST(RheniumTypeChecker, ValidatesTaggedUnionsLayoutsExhaustiveMatchAndErrors)
	{
		Checked valid = TypeCheck(R"rhn(
union EmptyOrWord {
    void none;
    u32 word;
}

union UnitOnly {
    void a;
    void b;
}

const usize s_eow = sizeof(EmptyOrWord);
const usize a_eow = alignof(EmptyOrWord);
const usize s_unit = sizeof(UnitOnly);
const EmptyOrWord k_none = .none;
const EmptyOrWord k_word = EmptyOrWord.word(42);
const EmptyOrWord k_lit = { .word = 7 };

u32 inspect(EmptyOrWord v) {
    match v {
        .none => { return 0; }
        .word(x) => { return x; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(valid.model.diagnostics));
		auto global_value = [&](std::size_t decl_index)
		{
			const Expr* expr = valid.parsed.module->declarations[decl_index]->global->value.get();
			const ExpressionInfo* info = valid.model.Get(expr);
			return info && info->interval.known ? info->interval.lower : 999999u;
		};
		EXPECT_EQ(global_value(2), 8u); // u8 tag(0) + pad(3) + u32(4) = 8
		EXPECT_EQ(global_value(3), 4u); // alignof = 4
		EXPECT_EQ(global_value(4), 1u); // unit-only union = 1 byte tag

		Checked bad = TypeCheck(R"rhn(
union Res {
    void none;
    u32 ok;
    u8 err;
}

u32 direct_access(Res r) {
    return r.ok;
}

u32 non_exhaustive(Res r) {
    match r {
        .none => { return 0; }
        .ok(v) => { return v; }
    }
}

u32 wrong_arity(Res r) {
    Res uninit;
    match r {
        .none(x) => { return 0; }
        .ok => { return 1; }
        .err(e) => { return u32(e); }
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(bad, "cannot access variant `ok` of tagged union `Res` directly"));
		EXPECT_TRUE(HasMessage(bad, "match on union `Res` is not exhaustive"));
		EXPECT_TRUE(HasMessage(bad, "tagged union variable `uninit` requires an explicit initializer"));
		EXPECT_TRUE(HasMessage(bad, "void variant `none` carries no payload"));
		EXPECT_TRUE(HasMessage(bad, "variant `ok` carries payload type `u32`"));

		Checked cycle = TypeCheck(R"rhn(
struct Node { MaybeNode next; }
union MaybeNode { void nil; Node some; }
)rhn");
		EXPECT_TRUE(HasMessage(cycle, "recursive"));
	}

	TEST(RheniumTypeChecker, ValidatesSubSlicesLocalSlicesAndLexicalLifetimeEscapeProofs)
	{
		Checked valid = TypeCheck(R"rhn(
const u8[4] k_magic = b"TUNG";

struct Frame {
    u8 tag;
    const u8[] payload;
}

union ParseFrame {
    void incomplete;
    Frame ok;
}

const u8[] magic_prefix() {
    return k_magic[0..2];
}

const u8[] tail_slice(const u8[] buf, usize skip)
requires skip <= buf.len
{
    const u8[] cur = buf[skip..buf.len];
    return cur;
}

ParseFrame parse_one(const u8[] buf, out const u8[] rest) {
    if (buf.len < 2) {
        rest = buf;
        return .incomplete;
    }
    const u8 tag = buf[0];
    const usize n = usize(buf[1]);
    if (buf.len < 2 + n) {
        rest = buf;
        return .incomplete;
    }
    rest = buf[2 + n..buf.len];
    return ParseFrame.ok({ .tag = tag, .payload = buf[2..2 + n] });
}

void local_array_view_does_not_escape() {
    u8[8] buf;
    u8[] win = buf[1..5];
    win[0] = 7;
    const u8[] ro = win[0..2];
    u8 x = ro[0];
    win[1] = x;
}
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(valid.model.diagnostics));

		Checked bad_range_and_const = TypeCheck(R"rhn(
const u8[4] k_ro = b"abcd";
const u8[] k_global_slice = k_ro;

void bad(const u8[] input) {
    const u8[] incl = input[0..=2];
    u8[] mut_from_ro = k_ro;
    u8[] mut_from_const_slice = input;
    u8[] mut_from_sub = k_ro[0..2];
    const u8[] uninit;
}
)rhn");
		EXPECT_TRUE(HasMessage(bad_range_and_const, "global constants cannot contain slices"));
		EXPECT_TRUE(HasMessage(bad_range_and_const, "sub-slice ranges must be half-open"));
		EXPECT_TRUE(
			HasMessage(bad_range_and_const, "cannot create mutable slice from immutable array")
		);
		EXPECT_TRUE(
			HasMessage(bad_range_and_const, "cannot convert read-only slice to mutable slice")
		);
		EXPECT_TRUE(
			HasMessage(bad_range_and_const, "local slice variable `uninit` requires an explicit initializer")
		);

		Checked escape_return = TypeCheck(R"rhn(
struct Frame { u8 tag; const u8[] payload; }
const u8[] bad_ret() {
    u8[4] local = { 1, 2, 3, 4 };
    return local[0..2];
}
Frame bad_struct_ret() {
    u8[4] local = { 1, 2, 3, 4 };
    return { .tag = 1, .payload = local[0..2] };
}
)rhn");
		EXPECT_TRUE(
			HasMessage(
				escape_return,
				"cannot return a slice or view backed by local or automatic storage"
			)
		);

		Checked escape_scope = TypeCheck(R"rhn(
u8 bad_inner(const u8[] input) {
    const u8[] outer = input;
    if (input.len > 0) {
        u8[4] inner = { 1, 2, 3, 4 };
        outer = inner[0..2];
    }
    return outer[0];
}
)rhn");
		EXPECT_TRUE(
			HasMessage(escape_scope, "slice or view would outlive its backing local storage")
		);

		Checked escape_out = TypeCheck(R"rhn(
void bad_out(out const u8[] dst) {
    u8[4] local = { 1, 2, 3, 4 };
    dst = local[0..2];
}
)rhn");
		EXPECT_TRUE(
			HasMessage(
				escape_out,
				"cannot store a view of local storage into an `out` parameter"
			)
		);

		Checked escape_param_struct_array = TypeCheck(R"rhn(
struct Box { u8[4] bytes; }
const u8[] bad_box(Box b) {
    return b.bytes[0..2];
}
)rhn");
		EXPECT_TRUE(
			HasMessage(
				escape_param_struct_array,
				"cannot return a slice or view backed by local or automatic storage"
			)
		);
	}

	TEST(RheniumTypeChecker, ValidatesDeferAndLinearConsumeHandleRules)
	{
		Checked valid = TypeCheck(R"rhn(
consume struct Handle {
    u32 fd;
    invariant fd > 0;
}

union OpenResult {
    void failed;
    Handle ok;
}

OpenResult open_handle(u32 fd) {
    if (fd == 0) {
        return .failed;
    }
    return OpenResult.ok({ .fd = fd });
}

void close_handle(consume Handle h) {
}

u32 peek_fd(Handle h) {
    return h.fd;
}

Handle transfer(consume Handle h) {
    return h;
}

u32 ok_workflow(u32 fd, bool early) {
    OpenResult res = open_handle(fd);
    match res {
        .failed => { return 0; }
        .ok(h) => {
            defer close_handle(h);
            const u32 id = peek_fd(h);
            if (early) {
                return id;
            }
            return id + h.fd;
        }
    }
}

u32 ok_move_and_reinit(u32 fd) {
    Handle a = { .fd = fd };
    Handle b = transfer(a);
    close_handle(b);
    b = { .fd = fd };
    close_handle(b);
    return fd;
}
)rhn");
		ASSERT_FALSE(HasErrors(valid.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(valid.model.diagnostics));

		Checked leak_exit = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void bad() {
    Handle h = { .fd = 1 };
}
)rhn");
		EXPECT_TRUE(HasMessage(leak_exit, "was not consumed before scope exit"));

		Checked leak_return = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
u32 bad(bool early) {
    Handle h = { .fd = 1 };
    if (early) {
        return 0;
    }
    close_h(h);
    return 1;
}
)rhn");
		EXPECT_TRUE(HasMessage(leak_return, "must be consumed before returning"));

		Checked double_consume = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void bad() {
    Handle h = { .fd = 1 };
    close_h(h);
    close_h(h);
}
)rhn");
		EXPECT_TRUE(HasMessage(double_consume, "use of consumed linear variable `h`"));

		Checked defer_double_consume = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void bad() {
    Handle h = { .fd = 1 };
    defer close_h(h);
    close_h(h);
}
)rhn");
		EXPECT_TRUE(
			HasMessage(defer_double_consume, "already scheduled for consumption by `defer`")
		);

		Checked discard_and_overwrite = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
Handle make() { return { .fd = 1 }; }
void close_h(consume Handle h) {}
void bad() {
    make();
    Handle h = make();
    h = make();
    close_h(h);
}
)rhn");
		EXPECT_TRUE(HasMessage(discard_and_overwrite, "cannot be discarded"));
		EXPECT_TRUE(HasMessage(discard_and_overwrite, "cannot overwrite unconsumed linear variable"));

		Checked branch_and_borrow = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void steal(Handle h) {
    close_h(h);
}
void branch_mismatch(bool c) {
    Handle h = { .fd = 1 };
    if (c) {
        close_h(h);
    }
}
void loop_consume(bool c) {
    Handle h = { .fd = 1 };
    while (c) {
        close_h(h);
    }
    close_h(h);
}
)rhn");
		EXPECT_TRUE(HasMessage(branch_and_borrow, "cannot consume borrowed linear parameter"));
		EXPECT_TRUE(
			HasMessage(branch_and_borrow, "is consumed on one branch of `if` but not the other")
		);
		EXPECT_TRUE(
			HasMessage(branch_and_borrow, "cannot change consumption state across loop iterations")
		);

		Checked wildcard_union = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
union Res { void none; Handle ok; }
void bad_payload(Res r) {
    match r {
        .none => {}
        .ok(_) => {}
    }
}
void bad_wild(consume Res r) {
    match r {
        .none => {}
        _ => {}
    }
}
)rhn");
		EXPECT_TRUE(HasMessage(wildcard_union, "cannot discard linear payload"));
		EXPECT_TRUE(HasMessage(wildcard_union, "wildcard `_` arm cannot discard linear variant"));

		Checked bad_defer_and_types = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
struct Wrapper { Handle h; }
const Handle k_bad = { .fd = 1 };
void bad_qual(consume u32 x, out Handle h) {}
void bad_defer() {
    u32 x = 0;
    defer return;
    defer defer x++;
    Handle[2] arr;
}
)rhn");
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "cannot have linear `consume` type"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "global constants cannot have linear"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "`consume` parameter qualifier requires"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "`out` parameters cannot have linear"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "`return` is not allowed inside `defer`"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "nested `defer` statements are not allowed"));
		EXPECT_TRUE(HasMessage(bad_defer_and_types, "arrays cannot hold linear `consume` types"));
	}

	TEST(RheniumTypeChecker, ValidatesEnsuresResultOldAndAssertContracts)
	{
		Checked ok = TypeCheck(R"rhn(
u32 inc(u32 x)
requires x < u32.max
ensures result == x + 1
{
    u32 result = x + 1;
    assert result == old(x) + 1;
    return result;
}

void bump(out u32 x)
requires x < u32.max
ensures x == old(x) + 1
{
    x = x + 1;
    assert x == old(x) + 1;
}

extern u32 ext_len(const u8[] s)
ensures result <= u32.max;
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.model.diagnostics));

		Checked void_result = TypeCheck(R"rhn(
void bad()
ensures result == 0
{}
)rhn");
		EXPECT_TRUE(HasMessage(void_result, "`result`"));

		Checked bad_old = TypeCheck(R"rhn(
u32 in_requires(u32 x)
requires old(x) > 0
{
    return x;
}

u32 in_runtime(u32 x) {
    return old(x);
}

u32 nested_old(u32 x)
ensures result == old(old(x))
{
    return x;
}

u32 old_of_result(u32 x)
ensures old(result) == x
{
    return x;
}

void old_of_local(u32 x) {
    u32 local = x;
    assert old(local) == x;
}
)rhn");
		EXPECT_TRUE(
			HasMessage(bad_old, "`old(...)` may only be used inside `ensures` or `assert`")
		);
		EXPECT_TRUE(HasMessage(bad_old, "nested `old(...)`"));
		EXPECT_TRUE(HasMessage(bad_old, "`old(...)` cannot reference `result`"));
		EXPECT_TRUE(HasMessage(bad_old, "cannot reference local variable"));

		Checked bad_types = TypeCheck(R"rhn(
void impure(out u32 x) { x = 1; }
u32 f(u32 x)
ensures x + 1
{
    assert x;
    return x;
}
)rhn");
		EXPECT_TRUE(HasMessage(bad_types, "`ensures` expression must have type bool"));
		EXPECT_TRUE(HasMessage(bad_types, "`assert` expression must have type bool"));
	}

	TEST(RheniumTypeChecker, ValidatesModifiesReadsAndDecreasesClauses)
	{
		Checked ok = TypeCheck(R"rhn(
const u8[4] k_lut = { 1, 2, 3, 4 };

void helper_only_a(u8[] a, u8[] b)
requires a.len > 0
modifies a
reads b
{
    if (b.len > 0) {
        a[0] = b[0];
    }
}

void caller(u8[] a, u8[] b)
requires a.len > 0
modifies a
reads b, k_lut
{
    helper_only_a(a, b);
    a[0] = k_lut[0];
}

void pure_empty(u8[] a)
modifies;
reads;
{
    u32 x = 0;
    while (x < 4)
    invariant x <= 4
    decreases 4 - x
    {
        x = x + 1;
    }
}

u32 gcd(u32 a, u32 b)
decreases b
{
    if (b == 0) {
        return a;
    }
    return gcd(b, a % b);
}
)rhn");
		ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(ok.model.diagnostics));

		Checked bad_frame_decl = TypeCheck(R"rhn(
void bad_decl(const u8[] ro, u32 val)
modifies ro, val, missing
reads nope
{}
)rhn");
		EXPECT_TRUE(HasMessage(bad_frame_decl, "parameter `ro` is not writable"));
		EXPECT_TRUE(HasMessage(bad_frame_decl, "parameter `val` is not writable"));
		EXPECT_TRUE(HasMessage(bad_frame_decl, "unknown parameter `missing` in `modifies`"));
		EXPECT_TRUE(HasMessage(bad_frame_decl, "unknown parameter or global `nope` in `reads`"));

		Checked bad_writes_and_reads = TypeCheck(R"rhn(
const u8[2] k_secret = { 7, 8 };

void writes_b(u8[] b)
requires b.len > 0
modifies b
{
    b[0] = 1;
}

void bad_mod(u8[] a, u8[] b, out u32 c)
requires a.len > 1
requires b.len > 0
modifies a
{
    b[0] = 2;
    u8[] alias_b = b[0..b.len];
    alias_b[0] = 3;
    c = 4;
    writes_b(b);
}

u8 bad_read(const u8[] a, const u8[] b)
requires a.len > 0
requires b.len > 0
reads a
{
    const u8 x = b[0];
    const u8 y = k_secret[0];
    return x + y;
}

void bad_dec(bool flag)
decreases flag
{
    while (flag)
    decreases flag
    {}
}
)rhn");
		EXPECT_TRUE(
			HasMessage(bad_writes_and_reads, "cannot modify parameter `b` not listed in `modifies`")
		);
		EXPECT_TRUE(
			HasMessage(bad_writes_and_reads, "cannot modify parameter `c` not listed in `modifies`")
		);
		EXPECT_TRUE(
			HasMessage(
				bad_writes_and_reads,
				"cannot pass parameter `b` to modifying call without listing it in `modifies`"
			)
		);
		EXPECT_TRUE(
			HasMessage(bad_writes_and_reads, "cannot read parameter `b` not listed in `reads`")
		);
		EXPECT_TRUE(
			HasMessage(bad_writes_and_reads, "cannot read global `k_secret` not listed in `reads`")
		);
		EXPECT_TRUE(
			HasMessage(bad_writes_and_reads, "`decreases` measure must have an integer type")
		);
	}

	TEST(RheniumTypeChecker, EnforcesModuleVisibilityAliasesAndStaleDependencyHashes)
	{
		// Build a serialized .rhi for `math.bounds` so the consumer type-checks purely from the
		// deserialized interface.
		const std::string provider_src = R"rhn(
module math.bounds;

enum Hidden: u8 { z = 0, };
pub enum Mode: u8 { low = 0, high = 1, };

pub struct Span {
    u32 lo;
    u32 hi;
    invariant lo <= hi;
};

pub union MaybeU32 {
    void none;
    u32 some;
};

const u32 k_secret = 5;
pub const u32 k_limit = 100;
pub const Span k_default = { .lo = 1, .hi = 10 };

u32 private_fn(u32 x) { return x; }

pub u32 clamp(u32 x, Span s)
requires s.hi <= k_limit
ensures result >= s.lo
ensures result <= s.hi
{
    if (x < s.lo) { return s.lo; }
    if (x > s.hi) { return s.hi; }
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

		// Valid consumer using default alias `bounds` and explicit alias `as b`.
		{
			const std::string consumer_src = R"rhn(
module app.use;

import math.bounds as b;

const u32 k_hi = b.k_default.hi;

u32 run(u32 x) {
    b.Span s = b.Span { .lo = 2, .hi = k_hi };
    b.Mode m = b.Mode.high;
    b.MaybeU32 opt = b.MaybeU32.some(b.clamp(x, s));
    match opt {
        .none => { return b.k_limit; }
        .some(v) => {
            if (m == b.Mode.high) { return v; }
            return 0;
        }
    }
}
)rhn";
			ParseResult       p = Parser(consumer_src).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel m = TypeChecker().Check(*p.module, {loaded_bounds});
			for (const Diagnostic& d: m.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error) << d.message << ": " << d.detail;
			EXPECT_FALSE(HasErrors(m.diagnostics));
		}

		// Consumer attempting to access private items from imported module fails.
		{
			const std::string bad_priv = R"rhn(
module app.bad_priv;
import math.bounds;

u32 bad() {
    const u32 a = bounds.private_fn(1);
    const u32 b = bounds.k_secret;
    return a + b;
}
)rhn";
			ParseResult       p = Parser(bad_priv).ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel m = TypeChecker().Check(*p.module, {loaded_bounds});
			EXPECT_TRUE(HasErrors(m.diagnostics));
		}

		// `pub` declaration exposing a private local type fails.
		Checked pub_leaks_private = TypeCheck(R"rhn(
module leak.test;

enum PrivEnum: u8 { a = 0, };
struct PrivStruct { u32 x; };
union PrivUnion { void a; u32 b; };

pub PrivEnum bad_fn(PrivStruct s) { return .a; }
pub struct PubStruct { PrivUnion u; };
pub union PubUnion { void none; PrivStruct s; };
pub const PrivEnum k_bad = .a;
)rhn");
		EXPECT_TRUE(HasMessage(pub_leaks_private, "exposes private enum `PrivEnum`"));
		EXPECT_TRUE(HasMessage(pub_leaks_private, "exposes private struct `PrivStruct`"));
		EXPECT_TRUE(HasMessage(pub_leaks_private, "exposes private union `PrivUnion`"));

		// Duplicate alias, duplicate module import, and self-import fail.
		{
			ParseResult p = Parser(R"rhn(
module math.bounds;
import math.bounds;
)rhn").ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel m = TypeChecker().Check(*p.module, {loaded_bounds});
			bool          saw_self = false;
			for (const Diagnostic& d: m.diagnostics)
				if (d.message.find("cannot import itself") != std::string::npos)
					saw_self = true;
			EXPECT_TRUE(saw_self);
		}
		{
			ParseResult other_p = Parser("module other.bounds;\npub const u32 k = 1;\n").ParseModule();
			const InterfaceEmitResult other_emitted =
				SerializeModuleInterface(*other_p.module, {});
			auto other_opt = DeserializeModuleInterface(
				other_emitted.bytes.data(),
				other_emitted.bytes.size(),
				err
			);
			ASSERT_TRUE(other_opt.has_value()) << err;
			auto loaded_other = std::make_shared<LoadedModuleInterface>(std::move(*other_opt));
			ParseResult p = Parser(R"rhn(
module app.dup;
import math.bounds;
import other.bounds;
)rhn").ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel m = TypeChecker().Check(*p.module, {loaded_bounds, loaded_other});
			bool          saw_dup = false;
			for (const Diagnostic& d: m.diagnostics)
				if (d.message.find("duplicate import alias `bounds`") != std::string::npos)
					saw_dup = true;
			EXPECT_TRUE(saw_dup);
		}

		// Stale dependency hash in an imported `.rhi` is rejected.
		{
			ParseResult mid_p = Parser("module mid.wrap;\npub const u32 k = 2;\n").ParseModule();
			const InterfaceEmitResult mid_emitted = SerializeModuleInterface(
				*mid_p.module,
				{InterfaceDependency{"math.bounds", loaded_bounds->interface_hash ^ 1ULL}}
			);
			auto mid_opt = DeserializeModuleInterface(
				mid_emitted.bytes.data(),
				mid_emitted.bytes.size(),
				err
			);
			ASSERT_TRUE(mid_opt.has_value()) << err;
			auto loaded_mid = std::make_shared<LoadedModuleInterface>(std::move(*mid_opt));

			ParseResult p = Parser(R"rhn(
module app.stale;
import math.bounds;
import mid.wrap;
)rhn").ParseModule();
			ASSERT_FALSE(HasErrors(p.diagnostics));
			SemanticModel m = TypeChecker().Check(*p.module, {loaded_bounds, loaded_mid});
			bool          saw_stale = false;
			for (const Diagnostic& d: m.diagnostics)
				if (d.message.find("stale module interface") != std::string::npos)
					saw_stale = true;
			EXPECT_TRUE(saw_stale);
		}
	}

	TEST(RheniumTypeChecker, EnforcesTypeAliasesRefinementsAndMustUseRules)
	{
		// 1. Plain type alias, range refinement, slice `len` refinement, `must_use` + `_ = ...;`.
		{
			Checked ok = TypeCheck(R"rhn(
type Byte = u8;
type Month = u8 where 1..=12;
type NonEmpty = const u8[] where len > 0;
must_use union Res { void err; u32 ok; }
must_use u32 compute(Month m, NonEmpty data) { return u32(m) + u32(data[0]); }
Res make_res() { return .ok(1); }

void caller(Month m, NonEmpty data) {
    Byte b = data[0];
    _ = b;
    _ = compute(m, data);
    _ = make_res();
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok.model.diagnostics)) << ok.model.diagnostics.front().message;
		}

		// 2. Rejects discarding `must_use` function result and `must_use` type result.
		{
			Checked bad = TypeCheck(R"rhn(
must_use u32 compute() { return 1; }
must_use union Res { void err; u32 ok; }
Res make_res() { return .ok(1); }
void caller() {
    compute();
    make_res();
}
)rhn");
			ASSERT_FALSE(HasErrors(bad.parsed.diagnostics));
			ASSERT_EQ(bad.model.diagnostics.size(), 2u);
			EXPECT_NE(bad.model.diagnostics[0].message.find("must_use"), std::string::npos);
			EXPECT_NE(bad.model.diagnostics[1].message.find("must_use"), std::string::npos);
		}

		// 3. Rejects `must_use` on void, cyclic aliases, uninitialized refined locals,
		// non-bool `where`, `out` refinement mismatch, and `_ = consume_handle`.
		{
			Checked bad = TypeCheck(R"rhn(
must_use void bad_void() {}
type A = B;
type B = A;
type BadPred = u8 where self + 1;
type Month = u8 where 1..=12;
void clobber(out u8 x) { x = 99; }
consume struct Handle { u32 fd; }
void close(consume Handle h) { _ = h.fd; }
void test_bad() {
    Month uninit;
    Month m = 3;
    clobber(m);
    Handle h = { .fd = 1 };
    _ = h;
    close(h);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad, "`must_use` cannot be applied to a `void` function"));
			EXPECT_TRUE(HasMessage(bad, "cyclic type alias"));
			EXPECT_TRUE(HasMessage(bad, "`where` predicate must have type bool"));
			EXPECT_TRUE(HasMessage(bad, "requires an explicit initializer"));
			EXPECT_TRUE(HasMessage(bad, "`out` argument refinement type must match"));
			EXPECT_TRUE(HasMessage(bad, "cannot be discarded with `_`"));
		}
	}

	TEST(RheniumTypeChecker, ChecksFloatBuiltinsAndProvedFloatToIntRoundingSyntax)
	{
		{
			Checked ok = TypeCheck(R"rhn(
type UnitFloat = float64 where finite(self) && self >= 0.0 && self <= 1.0;

u8 to_byte(UnitFloat u)
ensures finite(float64(result))
{
    const float64 a = trunc(u);
    const float64 b = floor(u);
    const float64 c = ceil(u);
    const float64 d = round(u * 255.0);
    _ = a + b + c;
    return u8(round(d));
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok.model.diagnostics)) << ok.model.diagnostics.front().message;
		}

		{
			Checked bad = TypeCheck(R"rhn(
void bad_calls(u32 n, float64 x) {
    _ = finite(n);
    _ = floor(n);
    _ = u32(x);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad, "`finite` requires a floating-point argument"));
			EXPECT_TRUE(HasMessage(bad, "`floor` requires a floating-point argument"));
			EXPECT_TRUE(HasMessage(bad, "float-to-integer conversion"));
		}
	}

	TEST(RheniumTypeChecker, ValidatesFallibleRuntimeArraysAndStaticStackBudgets)
	{
		// 1. Fallible runtime-sized arrays: return, break, continue, goto, and linear defer cleanup.
		{
			const std::string source = R"rhn(
consume struct Handle { u32 fd; }
void close_handle(consume Handle h) { _ = h.fd; }

i32 fallible_paths(usize n)
stack_limit 512
{
    Handle h = { .fd = 7 };
    defer close_handle(h);
    u8[n] buf else {
        return -1;
    };
    for (usize i = 0; i < 4; i++) {
        u8[n] tmp else {
            break;
        }
        u8[n] tmp2 else {
            continue;
        }
        _ = tmp.len + tmp2.len;
    }
    u8[n] late else {
        goto fail;
    }
    return i32(buf.len == late.len ? 0 : 1);
fail:
    return -2;
}
)rhn";
			ParseResult parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			CheckOptions opts;
			opts.forbid_abort_alloc = true;
			opts.max_stack_bytes    = 512;
			SemanticModel model     = TypeChecker().Check(*parsed.module, {}, opts);
			for (const Diagnostic& d: model.diagnostics)
				EXPECT_NE(d.severity, DiagnosticSeverity::Error) << d.message << ": " << d.detail;
			EXPECT_FALSE(HasErrors(model.diagnostics));
			ASSERT_TRUE(model.function_stack_bytes.count("fallible_paths") != 0);
			EXPECT_LE(model.function_stack_bytes.at("fallible_paths"), 512u);
		}

		// 2. Rejects falling-through `else`, referencing unallocated variable inside `else`,
		// leaking a linear handle inside `else`, and bare `T[n]` under `--no-abort-alloc`.
		{
			const std::string source = R"rhn(
consume struct Handle { u32 fd; }
void close_handle(consume Handle h) { _ = h.fd; }

i32 bad_fallthrough(usize n) {
    u32 x = 0;
    u8[n] buf else {
        x = 1;
    };
    return i32(x);
}

i32 bad_scope(usize n) {
    u8[n] buf else {
        return i32(buf.len == 0 ? 0 : 1);
    };
    return 0;
}

i32 bad_linear_leak(usize n) {
    Handle h = { .fd = 1 };
    u8[n] buf else {
        return -1;
    };
    close_handle(h);
    return 0;
}

i32 bad_infallible(usize n) {
    u8[n] buf;
    return i32(buf.len == 0 ? 0 : 1);
}
)rhn";
			ParseResult parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			CheckOptions opts;
			opts.forbid_abort_alloc = true;
			SemanticModel model     = TypeChecker().Check(*parsed.module, {}, opts);
			auto          has_msg   = [&](const std::string& needle)
			{
				for (const Diagnostic& d: model.diagnostics)
					if (d.message.find(needle) != std::string::npos
					    || d.detail.find(needle) != std::string::npos)
						return true;
				return false;
			};
			EXPECT_TRUE(has_msg("allocation `else` handler must exit the current scope"));
			EXPECT_TRUE(has_msg("unknown name `buf`"));
			EXPECT_TRUE(has_msg("must be consumed before returning"));
			EXPECT_TRUE(has_msg("forbidden by `--no-abort-alloc`"));
		}

		// 3. Static call-graph stack budgets: call chains, recursion cycles, extern stack_limit,
		// and ignoring proof-only spec/lemma/assert calls.
		{
			const std::string source = R"rhn(
extern void bounded_ext() stack_limit 128;
extern void unbounded_ext();

spec u32 big_spec(u32 x) {
    return x;
}

lemma big_lemma(u32 x)
ensures big_spec(x) == x
{}

void leaf() {
    u8[2048] scratch;
    scratch[0] = 1;
}

void ok_caller(u32 x)
stack_limit 4096
{
    big_lemma(x);
    assert big_spec(x) == x;
    bounded_ext();
    leaf();
}

void too_small()
stack_limit 512
{
    leaf();
}

u32 direct_rec(u32 n)
decreases n
stack_limit 1024
{
    if (n == 0) { return 0; }
    return direct_rec(n - 1);
}

u32 ping(u32 n)
stack_limit 1024
{
    if (n == 0) { return 0; }
    return pong(n - 1);
}

u32 pong(u32 n) {
    if (n == 0) { return 0; }
    return ping(n - 1);
}

void calls_unbounded_ext()
stack_limit 1024
{
    unbounded_ext();
}
)rhn";
			ParseResult   parsed = Parser(source).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel model = TypeChecker().Check(*parsed.module);
			auto          has_msg = [&](const std::string& needle)
			{
				for (const Diagnostic& d: model.diagnostics)
					if (d.message.find(needle) != std::string::npos
					    || d.detail.find(needle) != std::string::npos)
						return true;
				return false;
			};
			// `ok_caller` succeeds and has a recorded worst-case stack bound > 2048.
			ASSERT_TRUE(model.function_stack_bytes.count("ok_caller") != 0);
			EXPECT_GT(model.function_stack_bytes.at("ok_caller"), 2048u);
			EXPECT_LE(model.function_stack_bytes.at("ok_caller"), 4096u);
			// `too_small` fails with exact call chain naming `too_small` -> `leaf`.
			EXPECT_TRUE(has_msg("function `too_small` exceeds `stack_limit 512`"));
			EXPECT_TRUE(has_msg("too_small"));
			EXPECT_TRUE(has_msg("leaf ("));
			// Direct and mutual recursion both fail with cycle diagnostics.
			EXPECT_TRUE(has_msg("recursive call cycle: direct_rec -> direct_rec"));
			EXPECT_TRUE(has_msg("recursive call cycle: ping -> pong -> ping"));
			// Unannotated extern fails under `stack_limit`.
			EXPECT_TRUE(has_msg("calls extern function `unbounded_ext` without a `stack_limit`"));
		}
	}

	TEST(RheniumTypeChecker, AuditRemediationSoundnessAndErgonomicsRegressions)
	{
		// R1: Stack UAF via slice-of-slices (`u8[][1]`) must be rejected.
		{
			Checked c = TypeCheck(R"rhn(
void uaf() {
    u8[][1] slot;
    {
        u8[4] local = { 1, 2, 3, 4 };
        slot[0] = local;
    }
}
)rhn");
			EXPECT_TRUE(HasErrors(c.model.diagnostics));
		}

		// R2: Uninitialized closed non-zero enums in arrays, dynamic arrays, and structs rejected.
		{
			Checked c = TypeCheck(R"rhn(
enum NonZero : u8 { a = 1, b = 2 }
struct Wrap { NonZero tag; }
void bad(usize n) {
    NonZero[4] arr;
    NonZero[n] dyn;
    Wrap w;
}
)rhn");
			EXPECT_TRUE(HasErrors(c.model.diagnostics));
			EXPECT_TRUE(HasMessage(c, "without a `0` case"));
		}

		// R4: `reads` / `modifies` enforced on wide load/store and SIMD intrinsics.
		{
			Checked c = TypeCheck(R"rhn(
u32 bad_read(const u8[] a, const u8[] b)
requires a.len >= 16 && b.len >= 16
reads a
{
    return load_le32(b, 0) + simd_mismatch_u8x16(a, 0, b, 0);
}
void bad_write(u8[] a, u8[] b)
requires a.len >= 8 && b.len >= 8
modifies a
{
    store_le32(b, 0, 1);
    store_le64(b, 0, 2);
}
)rhn");
			EXPECT_TRUE(HasErrors(c.model.diagnostics));
		}

		// R5: Element refinement strengthening / mutable mismatch rejected; const weakening allowed.
		{
			Checked bad = TypeCheck(R"rhn(
type Small = u8 where 0..=10;
void take_small_ro(const Small[] s) {}
void take_raw_rw(u8[] s) {}
void caller(const u8[] raw, Small[] refined) {
    take_small_ro(raw);
    take_raw_rw(refined);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad, "element refinement type must match"));

			Checked ok = TypeCheck(R"rhn(
type Small = u8 where 0..=10;
void take_raw_ro(const u8[] s) {}
void caller(const Small[] refined) {
    take_raw_ro(refined);
}
)rhn");
			EXPECT_FALSE(HasErrors(ok.model.diagnostics));
		}

		// R6: `noalias` rejects overlapping sub-slices and struct-field slice aliases.
		{
			Checked bad = TypeCheck(R"rhn(
struct Box { u8[] buf; }
void overlap(noalias u8[] a, noalias u8[] b) {}
void caller(u8[] s, Box box)
requires s.len >= 8
{
    overlap(s[0..5], s[1..6]);
    overlap(box.buf, box.buf);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
		}

		// R7: Leading `const` on `const u8[4]*` attaches immutability to the pointer pointee.
		{
			Checked bad = TypeCheck(R"rhn(
const u8[4]* id(const u8[4]* p) { return p; }
void smash(const u8[4]* p) {
    const u8[4]* q = id(p);
    unsafe { (*q)[0] = 1; }
}
)rhn");
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad, "not mutable"));
		}

		// Step 2: Mutual recursion in `spec` and `decreases` functions is rejected.
		{
			Checked bad_spec = TypeCheck(R"rhn(
spec u32 sa(u32 n) decreases n { return n == 0 ? 0 : sb(n - 1); }
spec u32 sb(u32 n) decreases n { return n == 0 ? 0 : sa(n - 1); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_spec.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad_spec, "mutually recursive `spec`"));

			Checked bad_dec = TypeCheck(R"rhn(
u32 fa(u32 n) decreases n { return n == 0 ? 0 : fb(n - 1); }
u32 fb(u32 n) decreases n { return n == 0 ? 0 : fa(n - 1); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_dec.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad_dec, "cannot verify termination with `decreases` alone"));
		}

		// Step 2: Multiple calls to `inline` (`alwaysinline`) helper sum stack frame sizes.
		{
			Checked bad_inline = TypeCheck(R"rhn(
inline u8 big_inline() {
    u8[512] tmp;
    return tmp[0];
}
u8 caller()
stack_limit 900
{
    return big_inline() + big_inline();
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_inline.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad_inline, "exceeds `stack_limit 900`"));
		}

		// Step 3: Named `const` expressions in fixed array extents (structs, globals, locals
		// without `calloc` under `--no-abort-alloc`), while non-const param extents are rejected.
		{
			const std::string good_src = R"rhn(
const usize kBase = 16;
const usize kDouble = kBase * 2;
struct Ring {
    u8[kDouble] buf;
}
u8 use_const_arrays() {
    const usize kLocal = 8;
    u8[kLocal] stack_buf;
    Ring r;
    return stack_buf[0] + r.buf[31];
}
)rhn";
			ParseResult  parsed = Parser(good_src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			CheckOptions opts;
			opts.forbid_abort_alloc = true;
			SemanticModel model = TypeChecker().Check(*parsed.module, {}, opts);
			EXPECT_FALSE(HasErrors(model.diagnostics));

			Checked bad_param = TypeCheck("extern void bad(u32[count] values);");
			EXPECT_TRUE(HasErrors(bad_param.model.diagnostics));
			EXPECT_TRUE(HasMessage(bad_param, "compile-time constant"));
		}
	}

	TEST(RheniumTypeChecker, EnforcesPass9SimdTargetFeatureDispatchAndSecretNonInterference)
	{
		// 1. Valid `target_feature` implication closure, guard clauses (`if`, early-return, `&&`, `?:`),
		//    and constant-time `secret` operations + explicit `declassify`.
		{
			Checked ok = TypeCheck(R"rhn(
target_feature("ssse3") u8x16 shuf_helper(u8x16 t, u8x16 i) {
    return vpshufb(t, i);
}
target_feature("avx2") u8x16 avx2_calls_ssse3(u8x16 t, u8x16 i) {
    return shuf_helper(t, i);
}
u8x16 dispatch_guard(u8x16 t, u8x16 i) {
    if (!cpu_has("avx2")) {
        return t;
    }
    return avx2_calls_ssse3(t, i);
}
u8x16 dispatch_ternary(u8x16 t, u8x16 i) {
    return cpu_has("avx2") ? avx2_calls_ssse3(t, i) : t;
}
u64 secret_ok(const secret u8[] key, secret u64 a, secret u64 b)
requires key.len == 8
requires a < 100 && b < 100
{
    const secret u64 w = load_le64(key, 0);
    const secret u64 sh = w >> 3;
    const secret bool eq = (a == b) & (sh != 0);
    const secret u64 sel = ct_select(eq, a, b);
    return declassify(sel);
}
)rhn");
			ASSERT_FALSE(HasErrors(ok.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok.model.diagnostics)) << ok.model.diagnostics.front().message;
		}

		// 2. Rejects unguarded `target_feature` calls, unknown/mixed-arch features, and `main` target_feature.
		{
			Checked unguarded = TypeCheck(R"rhn(
target_feature("avx2") u32 f() { return 1; }
u32 caller() { return f(); }
)rhn");
			EXPECT_TRUE(HasMessage(unguarded, "requires `avx2` to be proved available at runtime"));

			Checked bad_feat = TypeCheck(R"rhn(
target_feature("bogus_isa") u32 f() { return 1; }
target_feature("avx2,neon") u32 g() { return 1; }
target_feature("avx2") i32 main() { return 0; }
)rhn");
			EXPECT_TRUE(HasMessage(bad_feat, "unknown CPU target feature"));
			EXPECT_TRUE(HasMessage(bad_feat, "cannot mix x86-64 and AArch64 features"));
			EXPECT_TRUE(HasMessage(bad_feat, "`main` cannot declare `target_feature(...)`"));
		}

		// 3. Rejects every constant-time non-interference violation on `secret` types.
		{
			Checked bad_ct = TypeCheck(R"rhn(
u64 leak_branch(secret u64 a) {
    if (a == 0) { return 1; }
    return 0;
}
u8 leak_index(const u8[] tbl, secret usize i) requires i < tbl.len {
    return tbl[i];
}
secret u64 leak_div(secret u64 a, u64 b) requires b > 0 {
    return a / b;
}
secret u64 leak_shift(secret u64 a, secret u64 s) requires s < 64 {
    return a >> s;
}
u64 leak_return(secret u64 a) {
    return a;
}
secret bool leak_short_circuit(secret u64 a, secret u64 b) {
    return (a == 0) && (b == 0);
}
secret float64 bad_secret_float(secret float64 x) {
    return x;
}
void bad_secret_slice_alias(u8[] pub_buf) {
    secret u8[] bad_view = pub_buf;
    _ = bad_view.len;
}
export c secret u64 bad_export_secret(secret u64 x) {
    return x;
}
)rhn");
			EXPECT_TRUE(HasMessage(bad_ct, "cannot branch on `secret` condition in `if`"));
			EXPECT_TRUE(HasMessage(bad_ct, "cannot index memory or vector lane with `secret` index"));
			EXPECT_TRUE(HasMessage(bad_ct, "division and remainder are forbidden on `secret` values"));
			EXPECT_TRUE(HasMessage(bad_ct, "shift count cannot be `secret`"));
			EXPECT_TRUE(HasMessage(bad_ct, "cannot implicitly convert `secret` value to public type"));
			EXPECT_TRUE(HasMessage(bad_ct, "cannot use short-circuit logical operator `&&` on `secret` bool"));
			EXPECT_TRUE(HasMessage(bad_ct, "`secret` qualifier is not supported on `float64`"));
			EXPECT_TRUE(HasMessage(bad_ct, "cannot alias mutable public slice as mutable `secret` slice"));
			EXPECT_TRUE(HasMessage(bad_ct, "exported C/C++ function cannot return a `secret` value"));
		}
	}

	TEST(RheniumTypeChecker, AuditSoundnessSecretFeatureAndRefinementRegressions)
	{
		// C02: Float-to-int `vcast` rejected even inside `wrapping { ... }`.
		{
			Checked bad = TypeCheck(R"rhn(
u32 bad(float32 f) {
    wrapping {
        return vhmax(vcast(u32x4, f32x4(f)));
    }
}
)rhn");
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
		}

		// C04: All 5 `secret` erasure paths rejected without `declassify`.
		{
			Checked bad_cmp = TypeCheck(R"rhn(
u32 compare(const secret u8[] a, const secret u8[] b)
requires a.len >= 16 && b.len >= 16 {
    return simd_mismatch_u8x16(a, 0, b, 0);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_cmp.model.diagnostics));

			Checked bad_field = TypeCheck(R"rhn(
struct Values { u32[2] a; }
u32 leak(secret Values v) { return v.a[0]; }
)rhn");
			EXPECT_TRUE(HasErrors(bad_field.model.diagnostics));

			Checked bad_float_field = TypeCheck(R"rhn(
struct Point { float32 a; }
float32 get(secret Point x) { return x.a; }
)rhn");
			EXPECT_TRUE(HasErrors(bad_float_field.model.diagnostics));

			Checked bad_secret_float = TypeCheck(R"rhn(
export c float32 expose(secret u32 x) {
    f32x4 z = f32x4(0.0);
    f32x4 product = vfma(f32x4(1.0), vcast(f32x4, u32x4(x)), z);
    return vhmin(product);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_secret_float.model.diagnostics));

			Checked bad_secret_out = TypeCheck(R"rhn(
void identity(secret u32 x, out secret u32 y) { y = x; }
export c u32 observe(secret u32 x) {
    u32 y = 0;
    identity(x, y);
    return y;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_secret_out.model.diagnostics));

			// Secret struct array/slice/pointer/bits/2D-array field decay must preserve secrecy.
			Checked bad_field_arr_slice = TypeCheck(R"rhn(
struct B { u8[2] a; }
u8 first(const u8[] s) requires s.len > 0 { return s[0]; }
u8 f1(secret B x) { const u8[] s = x.a; return s[0]; }
u8 f2(secret B x) { return first(x.a); }
struct M { u8[] a; }
u8 f3(secret M x) requires x.a.len > 0 { const u8[] s = x.a; return s[0]; }
struct Bits { u8[2] bits; }
u8 f4(secret Bits x) { return x.bits[0]; }
struct Grid { u8[2][2] g; }
u8 f5(secret Grid x) { const u8[] s = x.g[0]; return s[0]; }
)rhn");
			EXPECT_TRUE(HasErrors(bad_field_arr_slice.model.diagnostics));
			EXPECT_GE(bad_field_arr_slice.model.diagnostics.size(), 5u);
		}

		// C05: Fixed array cannot bind to `out` slice parameter.
		{
			Checked bad_out_view = TypeCheck(R"rhn(
void set(out u8[] view, u8[] src) { view = src; }
i32 main() {
    u8[2] arr;
    u8[2] src;
    set(arr, src);
    return 0;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_out_view.model.diagnostics));
		}

		// C10: `vstore`, `store_le16`, and `mul_wide_u32` high-word output reject refined targets.
		{
			Checked bad_vstore = TypeCheck(R"rhn(
type Small = u8 where 0..=5;
void put(Small[] a) requires a.len >= 16 { vstore(a, 0, u8x16(34)); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_vstore.model.diagnostics));

			Checked bad_wide = TypeCheck(R"rhn(
type Small = u8 where 0..=5;
void put(Small[] a) requires a.len >= 16 { store_le16(a, 0, 34); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_wide.model.diagnostics));

			Checked bad_hi = TypeCheck(R"rhn(
type Small = u32 where 0..=5;
i32 main() {
    Small x = 0;
    _ = mul_wide_u32(u32.max, u32.max, x);
    return 0;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_hi.model.diagnostics));
		}

		// H01: `goto` / labels / loop break cannot bypass `cpu_has(...)` feature dominance.
		{
			Checked bad_goto = TypeCheck(R"rhn(
target_feature("avx2") u64 total(const u8[] xs) requires xs.len >= 32 {
    return vsad(vload(u8x32, xs, 0), u8x32(0));
}
u64 route(const u8[] xs) requires xs.len >= 32 {
    if (!cpu_has("avx2")) { goto join; }
join:
    return total(xs);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_goto.model.diagnostics));

			Checked bad_label = TypeCheck(R"rhn(
target_feature("avx2") u64 total(const u8[] xs) requires xs.len >= 32 {
    return vsad(vload(u8x32, xs, 0), u8x32(0));
}
u64 route(const u8[] xs) requires xs.len >= 32 {
    goto skip;
    if (!cpu_has("avx2")) { return 0; }
skip:
    return total(xs);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_label.model.diagnostics));
		}

		// H03: `reads;` forbids reading unlisted `out` parameter (with or without `modifies`).
		{
			Checked bad_read_out = TypeCheck(R"rhn(
u32 copy(out u32 x) reads; modifies; { return x; }
u32 copy_no_mod(out u32 x) reads; { return x; }
void inc_no_read(out u32 x) requires x < 10 modifies x; reads; { x += 1; }
u32 read_mut_slice_no_mod(u32[] a) requires a.len > 0 reads; { return a[0]; }
)rhn");
			EXPECT_TRUE(HasErrors(bad_read_out.model.diagnostics));
			EXPECT_GE(bad_read_out.model.diagnostics.size(), 4u);

			Checked ok_write_only_out = TypeCheck(R"rhn(
void sink(out u32 p) modifies p; reads; { p = 7; }
void fwd(out u32 x) modifies x; reads; { sink(x); }
)rhn");
			EXPECT_FALSE(HasErrors(ok_write_only_out.model.diagnostics));
		}

		// H04: Vector lanes cannot be passed as `out` arguments to builtins or user functions.
		{
			Checked bad_vec_builtin = TypeCheck(R"rhn(
i32 main() {
    u32x4 v = u32x4(7);
    _ = addc_u32(u32.max, 1, 0, v[2]);
    return 0;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_vec_builtin.model.diagnostics));

			Checked bad_vec_user = TypeCheck(R"rhn(
void set(out u32 x) { x = 1; }
i32 main() {
    u32x4 v = u32x4(7);
    set(v[2]);
    return 0;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_vec_user.model.diagnostics));
		}

		// C03 C ABI guard: `export c` + `target_feature` + by-value vector rejected.
		{
			Checked bad_c_vec = TypeCheck(R"rhn(
export c target_feature("avx2") u32 bad_abi(u32x8 v) { return vhsum(v); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_c_vec.model.diagnostics));
		}

		// Security audit regressions:
		// 1. Secret widening of struct containing mutable slice/pointer rejected.
		{
			Checked bad_sec_struct = TypeCheck(R"rhn(
struct S { u32[] a; }
void put(secret S s, secret u32 n) requires s.a.len > 0 { s.a[0] = n; }
u32 leak1(u32[] a, secret u32 n) requires a.len > 0 {
    S x = { .a = a };
    secret S y = x;
    y.a[0] = n;
    return a[0];
}
u32 leak2(u32[] a, secret u32 n) requires a.len > 0 {
    S x = { .a = a };
    put(x, n);
    return a[0];
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_sec_struct.model.diagnostics));
			EXPECT_GE(bad_sec_struct.model.diagnostics.size(), 2u);
		}

		// 2. Frame clauses (`modifies`/`reads`) track conditional slice rebinding & struct-wrapped slices.
		{
			Checked bad_alias_frames = TypeCheck(R"rhn(
struct S { u32[] s; }
void f1(u32[] a, u32[] b, bool q) requires a.len > 0 requires b.len > 0 modifies b; {
    u32[] v = a;
    if (q) { v = b; }
    v[0] = 9;
}
u32 f2(u32[] a, u32[] b, bool q) requires a.len > 0 requires b.len > 0 reads b; {
    u32[] v = a;
    if (q) { v = b; }
    return v[0];
}
void f3(u32[] a) requires a.len > 0 modifies; {
    S x = { .s = a };
    x.s[0] = 9;
}
u32 f4(u32[] a) requires a.len > 0 reads; {
    S x = { .s = a };
    return x.s[0];
}
union U { u32[] s; void none; }
void f5(u32[] a) requires a.len > 0 modifies; {
    U u = U { .s = a };
    match (u) {
        .s(v) => { if (v.len > 0) { v[0] = 9; } }
        .none => {}
    }
}
u32 f6(u32[] a) requires a.len > 0 reads; {
    U u = U { .s = a };
    match (u) {
        .s(v) => { if (v.len > 0) { return v[0]; } return 0; }
        .none => { return 0; }
    }
}
void f7(S[] items) modifies; {
    for (S x in items) { if (x.s.len > 0) { x.s[0] = 9; } }
}
u32 f8(const u32[] a) reads; {
    u32 acc = 0;
    for (u32 x in a) { wrapping { acc += x; } }
    return acc;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_alias_frames.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_alias_frames.model.diagnostics));
			EXPECT_GE(bad_alias_frames.model.diagnostics.size(), 8u);
		}

		// 3. Taking address of a SIMD vector/mask lane rejected even inside `unsafe`.
		{
			Checked bad_addr_lane = TypeCheck(R"rhn(
u32 f(u32x4 v) { unsafe { u32* p = &v[0]; return *p; } }
)rhn");
			EXPECT_TRUE(HasErrors(bad_addr_lane.model.diagnostics));
		}

		// 4. Recursive pointer structs do not stack-overflow in secret/float/slice/refinement checks.
		{
			Checked rec_ok = TypeCheck(R"rhn(
struct Node { const Node* next; u32 n; }
void f(secret Node n) { _ = n; }
)rhn");
			EXPECT_FALSE(HasErrors(rec_ok.model.diagnostics));

			Checked rec_float = TypeCheck(R"rhn(
struct FNode { const FNode* next; float32 x; }
void f(secret FNode n) { _ = n; }
)rhn");
			EXPECT_TRUE(HasErrors(rec_float.model.diagnostics));
		}

		// 5. Effectful builtins (`addc_u32`) rejected inside `lemma` bodies.
		{
			Checked bad_lemma_addc = TypeCheck(R"rhn(
lemma v() { u32 c = 0; _ = addc_u32(1, 2, 0, c); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_lemma_addc.model.diagnostics));
		}

		// 6. Nested refined element types (`Small[1][]`) cannot alias unrefined mutable `u8[1][]`.
		{
			Checked bad_nested_ref = TypeCheck(R"rhn(
type Small = u8 where 0..=5;
void f(Small[1][] a) requires a.len > 0 { u8[1][] m = a; m[0][0] = 99; }
)rhn");
			EXPECT_TRUE(HasErrors(bad_nested_ref.model.diagnostics));
		}
	}

	TEST(RheniumTypeChecker, Pass11LifetimesFramesDisjointnessContractsAndFloats)
	{
		// 1. Out-parameter and indirect local-storage view escapes are rejected.
		{
			Checked bad_out = TypeCheck(R"rhn(
void f(out u8[] o) { u8[4] buf = { 1, 2, 3, 4 }; o = buf; }
)rhn");
			ASSERT_FALSE(HasErrors(bad_out.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_out.model.diagnostics));

			Checked bad_struct_out = TypeCheck(R"rhn(
struct Wrap { u8[] s; }
void f(out Wrap w) { u8[4] buf = { 0, 0, 0, 0 }; w = { .s = buf }; }
)rhn");
			ASSERT_FALSE(HasErrors(bad_struct_out.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_struct_out.model.diagnostics));

			Checked bad_indirect = TypeCheck(R"rhn(
void f(u8[][] outer) requires outer.len > 0 {
    u8[4] local = { 0, 0, 0, 0 };
    u8[][] alias = outer;
    alias[0] = local;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_indirect.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_indirect.model.diagnostics));

			Checked bad_backedge = TypeCheck(R"rhn(
usize f(u8[] p, usize n, bool cond) {
    u8[] x = p;
again:
    if (cond) { return x.len; }
    u8[n] temp else { return 0; };
    x = temp;
    cond = true;
    goto again;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_backedge.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_backedge.model.diagnostics));

			Checked bad_via_goto = TypeCheck(R"rhn(
u8[] f(u8[] inbuf, usize n) {
    u8[] v = inbuf;
start:
    u8[n] a else { return inbuf; };
    v = a;
    goto start;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_via_goto.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_via_goto.model.diagnostics));
		}

		// 2. Recursive aggregate disjointness and `reads;` / backedge frame soundness.
		{
			Checked bad_alias_struct = TypeCheck(R"rhn(
struct Pair { u8[] s; }
void touch(noalias Pair a, noalias Pair b) {}
void f(u8[] buf) {
    Pair p = { .s = buf };
    touch(p, p);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_alias_struct.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_alias_struct.model.diagnostics));

			Checked bad_reads_backedge = TypeCheck(R"rhn(
u8 f(u8[] a, u8[] b)
requires a.len > 0
requires b.len > 0
reads a
{
    u8[] cur = a;
    u8 acc = 0;
    for (u32 i = 0; i < 2; i++) {
        acc = cur[0];
        cur = b;
    }
    return acc;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_reads_backedge.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_reads_backedge.model.diagnostics));

			Checked bad_reads_callee = TypeCheck(R"rhn(
u8 peek(const u8[] s) requires s.len > 0 { return s[0]; }
u8 f(const u8[] a) requires a.len > 0 reads; { return peek(a); }
)rhn");
			ASSERT_FALSE(HasErrors(bad_reads_callee.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_reads_callee.model.diagnostics));
		}

		// 3. `old(...)` rejects indexing, pointer dereference, locals, and `result`.
		{
			Checked bad_old_idx = TypeCheck(R"rhn(
void f(u8[] a) requires a.len > 0 ensures a[0] == old(a[0]) { a[0] = 1; }
)rhn");
			ASSERT_FALSE(HasErrors(bad_old_idx.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_old_idx.model.diagnostics));

			Checked bad_old_res = TypeCheck(R"rhn(
u32 f(u32 x) ensures result == old(result) { return x; }
)rhn");
			ASSERT_FALSE(HasErrors(bad_old_res.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_old_res.model.diagnostics));
		}

		// 4. Untyped float unary and binary expressions specialize contextually.
		{
			Checked ok_fp = TypeCheck(R"rhn(
bool f(float32 x) { return x > (1.0 + 1.0) && -1.0 < x && x > +1.0; }
float32 g(float32 x) { return x + -1.0; }
)rhn");
			ASSERT_FALSE(HasErrors(ok_fp.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok_fp.model.diagnostics));
		}

		// 5. Mutual recursion cycle involving `spec` function is rejected.
		{
			Checked bad_spec_cycle = TypeCheck(R"rhn(
spec u32 a(u32 x) { return x == 0 ? 0 : b(x); }
spec u32 b(u32 x) { return a(x); }
)rhn");
			ASSERT_FALSE(HasErrors(bad_spec_cycle.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_spec_cycle.model.diagnostics));
		}
	}

	TEST(RheniumTypeChecker, Pass12SemanticsLifetimesLinearDisjointnessFramesAndFloatDiscard)
	{
		// BUG-06a: `old(spec_call(slice))` is rejected because `old(...)` cannot snapshot slice contents.
		{
			Checked bad = TypeCheck(R"rhn(
spec u8 first_elem(const u8[] a) requires a.len > 0 { return a[0]; }
void corrupt(u8[] a) requires a.len > 0 ensures first_elem(a) == old(first_elem(a)) {
    a[0] = 99;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad.model.diagnostics));
		}

		// BUG-09, BUG-10a, BUG-10b: Aliasing UAF across `goto` back-edge, stack escape via struct
		// holding `u8[][]`, and `modifies` frame bypass via struct-wrapped slice-of-slices.
		{
			Checked bad_goto_uaf = TypeCheck(R"rhn(
u8 goto_alias_uaf(u8[] init, usize n) requires init.len > 0 && n > 0 {
    u8[][1] box = { init };
    bool done = false;
again:
    if (done) {
        u8[] s = box[0];
        if (s.len > 0) { return s[0]; }
        return 0;
    }
    u8[][] alias = box;
    u8[n] arr else { return 0; };
    arr[0] = 77;
    alias[0] = arr;
    done = true;
    goto again;
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_goto_uaf.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_goto_uaf.model.diagnostics));

			Checked bad_slotbox_escape = TypeCheck(R"rhn(
struct SlotBox { u8[][] slots; }
void stash(SlotBox b, u8[] s) requires b.slots.len > 0 { b.slots[0] = s; }
void escape_local(u8[][] outer) requires outer.len > 0 {
    SlotBox box = { .slots = outer };
    u8[4] local = { 1, 2, 3, 4 };
    stash(box, local);
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_slotbox_escape.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_slotbox_escape.model.diagnostics));

			Checked bad_slotbox_modifies = TypeCheck(R"rhn(
struct SlotBox { u8[][] slots; }
void stash(SlotBox b, u8[] s) requires b.slots.len > 0 modifies b { b.slots[0] = s; }
void caller(u8[] a, u8[] b) requires a.len > 0 && b.len > 0 modifies a {
    u8[][1] arr = { a };
    SlotBox box = { .slots = arr };
    stash(box, b);
    u8[] v = arr[0];
    if (v.len > 0) { v[0] = 99; }
}
)rhn");
			ASSERT_FALSE(HasErrors(bad_slotbox_modifies.parsed.diagnostics));
			EXPECT_TRUE(HasErrors(bad_slotbox_modifies.model.diagnostics));
		}

		// BUG-11a/b/c: Linear `consume` handles cannot be double-consumed or leaked across `goto`.
		{
			Checked bad_back = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void double_consume(consume Handle h) {
    u32 i = 0;
again:
    close_h(h);
    if (i == 0) { i = 1; goto again; }
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_back.model.diagnostics));

			Checked bad_leak = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void leak_linear(bool c, consume Handle h) {
    if (c) { goto done; }
    close_h(h);
done:
    return;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_leak.model.diagnostics));

			Checked bad_fwd = TypeCheck(R"rhn(
consume struct Handle { u32 fd; }
void close_h(consume Handle h) {}
void double_fwd(bool c, consume Handle h) {
    if (c) { close_h(h); goto second; }
second:
    close_h(h);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_fwd.model.diagnostics));
		}

		// BUG-12a/b/c/d: `noalias` disjointness enforced across struct wrappers, `out` structs,
		// slice-of-slices, and loop rebinding.
		{
			Checked bad_wrap = TypeCheck(R"rhn(
struct Wrap { u8[] buf; }
void callee(Wrap a, noalias u8[] b) requires a.buf.len >= 1 && b.len >= 1 { a.buf[0] = 1; b[0] = 2; }
void caller(Wrap x, u8[] y) requires x.buf.len >= 1 && y.len >= 1 { callee(x, y); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_wrap.model.diagnostics));

			Checked bad_out_wrap = TypeCheck(R"rhn(
struct Wrap { u8[] buf; }
void callee(out Wrap a, noalias u8[] b) requires a.buf.len >= 1 && b.len >= 1 { a.buf[0] = 1; b[0] = 2; }
void caller(u8[] arr) requires arr.len >= 1 { Wrap w = { .buf = arr }; callee(w, arr); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_out_wrap.model.diagnostics));

			Checked bad_nested_slice = TypeCheck(R"rhn(
void callee(u8[][] a, noalias u8[] b) requires a.len >= 1 && b.len >= 1 { b[0] = 2; }
void caller(u8[] arr) requires arr.len >= 1 { u8[][1] box = { arr }; callee(box, arr); }
)rhn");
			EXPECT_TRUE(HasErrors(bad_nested_slice.model.diagnostics));

			Checked bad_loop_wrap = TypeCheck(R"rhn(
struct Wrap { u8[] buf; }
void callee(Wrap a, noalias u8[] b) requires a.buf.len >= 1 && b.len >= 1 { a.buf[0] = 1; b[0] = 2; }
void caller(noalias u8[] a, noalias u8[] b) requires a.len >= 1 && b.len >= 1 {
    Wrap w = { .buf = a };
    for (u32 i = 0; i < 2; i++) {
        callee(w, b);
        w.buf = b;
    }
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_loop_wrap.model.diagnostics));
		}

		// BUG-13a/b/c: `defer` and overlapping `goto` cycles cannot bypass `modifies` / `reads`.
		{
			Checked bad_defer_mod = TypeCheck(R"rhn(
void f(u8[] a, u8[] b) requires a.len >= 1 && b.len >= 1 modifies a {
    u8[] v = a;
    defer { v[0] = 42; }
    v = b;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_defer_mod.model.diagnostics));

			Checked bad_defer_read = TypeCheck(R"rhn(
u8 f(u8[] a, u8[] b) requires a.len >= 1 && b.len >= 1 reads a {
    u8[] v = a;
    u8 r = 0;
    defer { r = v[0]; }
    v = b;
    return r;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_defer_read.model.diagnostics));

			Checked bad_goto_mod = TypeCheck(R"rhn(
void f(u8[] a, u8[] b) requires a.len >= 1 && b.len >= 1 modifies a {
    u8[] v = a;
    u32 step = 0;
L1:
    v[0] = 1;
    if (step == 0) { step = 1; goto L3; }
    return;
L2:
    goto L1;
L3:
    v = b;
    goto L2;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_goto_mod.model.diagnostics));
		}

		// BUG-14: Discarding untyped floating-point expressions (`_ = 1.0 + 2.0; _ = -1.0;`) works cleanly.
		{
			Checked ok_discard = TypeCheck(R"rhn(
void f() {
    _ = 1.0 + 2.0;
    _ = -1.0;
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_discard.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok_discard.model.diagnostics));
		}

		// Immutable byte-string / string literals (and subslices / conditionals over them) are
		// always disjoint from writable `noalias` / `out` arguments, while aliased branches of
		// a conditional remain rejected.
		{
			Checked ok_lit = TypeCheck(R"rhn(
void copy_bytes(noalias u8[] dst, noalias const u8[] src)
requires dst.len >= src.len
{
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    {
        dst[i] = src[i];
    }
}
void caller(u8[] dst, bool flag)
requires dst.len >= 8
{
    copy_bytes(dst, b"&amp;");
    copy_bytes(dst, b"abcdef"[0..3]);
    copy_bytes(dst, flag ? b"yes" : b"nop");
}
)rhn");
			ASSERT_FALSE(HasErrors(ok_lit.parsed.diagnostics));
			EXPECT_FALSE(HasErrors(ok_lit.model.diagnostics));

			Checked bad_cond_alias = TypeCheck(R"rhn(
void copy_bytes(noalias u8[] dst, noalias const u8[] src)
requires dst.len >= src.len
{
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    {
        dst[i] = src[i];
    }
}
void caller(u8[] dst, bool flag)
requires dst.len >= 4
{
    copy_bytes(dst, flag ? b"yes" : dst);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_cond_alias.model.diagnostics));
		}
	}

	TEST(RheniumTypeChecker, RejectsRefinementLaunderingAndExternMutableRefinedViews)
	{
		// Blocker A1: conditional joining refined and unrefined const slice strips refinement.
		Checked bad_const_slice_ternary = TypeCheck(R"rhn(
type A = u32 where self % 12 == 0 && self <= 4095;
u32 f(bool b) {
    A[1] x = {12};
    u32[1] y = {5000};
    const A[] z = b ? x[0..1] : y[0..1];
    if (z.len > 0) { return z[0] / 12; }
    return 0;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_const_slice_ternary.model.diagnostics));

		// Blocker A2: conditional joining mutable refined and unrefined slices is rejected.
		Checked bad_mut_slice_ternary = TypeCheck(R"rhn(
type Small = u16 where 0..=9;
void f(bool c, Small[] s, u16[] r)
requires s.len > 0
requires r.len > 0
{
    u16[] v = c ? r : s;
    v[0] = 500;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_mut_slice_ternary.model.diagnostics));

		// Blocker C: extern function cannot accept mutable refined slice.
		Checked bad_extern_mut_ref = TypeCheck(R"rhn(
type Small = u16 where 0..=9;
extern void fill(Small[] a);
)rhn");
		EXPECT_TRUE(HasErrors(bad_extern_mut_ref.model.diagnostics));

		// Blocker B: refinement alias chains deeper than 32 hops remain enforced.
		std::string deep = "type A0 = u32 where self <= 4095;\n";
		for (int i = 1; i <= 35; ++i)
			deep += "type A" + std::to_string(i) + " = A" + std::to_string(i - 1) + ";\n";
		deep += "void g(const u32[] raw) { const A35[] bad = raw; }\n";
		Checked deep_checked = TypeCheck(deep);
		EXPECT_TRUE(HasErrors(deep_checked.model.diagnostics));

		// Range-for cannot silently strengthen unrefined elements to a refined loop variable.
		Checked bad_range_for = TypeCheck(R"rhn(
type ByteOff = u32 where self % 12 == 0;
u32 f(const u32[] raw) {
    for (ByteOff x in raw) { return x / 12; }
    return 0;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_range_for.model.diagnostics));

		// Reading refined elements by value as unrefined scalar in range-for remains allowed.
		Checked ok_range_for = TypeCheck(R"rhn(
type ByteOff = u32 where self % 12 == 0;
u32 f(const ByteOff[] xs) {
    for (u32 x in xs) { return x; }
    return 0;
}
)rhn");
		EXPECT_FALSE(HasErrors(ok_range_for.model.diagnostics));

		// Explicit container type-alias conversions cannot launder or strip mutable refinements.
		Checked bad_arr_alias_cast = TypeCheck(R"rhn(
type ByteOff = u32 where self % 12 == 0;
type List = ByteOff[1];
u32 f() {
    u32[1] raw = {50};
    List xs = List(raw);
    return xs[0] / 12;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_arr_alias_cast.model.diagnostics));

		Checked bad_slice_alias_cast = TypeCheck(R"rhn(
type ByteOff = u32 where self % 12 == 0;
type List = const ByteOff[];
u32 f(const u32[] raw) {
    const ByteOff[] xs = List(raw);
    if (xs.len > 0) { return xs[0] / 12; }
    return 0;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_slice_alias_cast.model.diagnostics));

		Checked bad_mut_slice_alias_cast = TypeCheck(R"rhn(
type ByteOff = u32 where self % 12 == 0;
type RawMut = u32[];
u32 f(ByteOff[] xs) requires xs.len > 0 {
    u32[] v = RawMut(xs);
    if (v.len > 0) { v[0] = 50; }
    return xs[0] / 12;
}
)rhn");
		EXPECT_TRUE(HasErrors(bad_mut_slice_alias_cast.model.diagnostics));
	}

	TEST(RheniumTypeChecker, RejectsExcessiveNestingDepthWithoutCrashing)
	{
		std::vector<std::string> pathological;
		{
			std::string s = "module p1; pub u32 f(u32 x) { return x";
			for (int i = 0; i < 2000; ++i)
				s += " + x";
			s += "; }";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p2; struct S { u32 x; } pub u32 f(S s) { return s";
			for (int i = 0; i < 2000; ++i)
				s += ".x";
			s += "; }";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p3; pub u32 g(u32 x) { return x; } pub u32 f(u32 x) { return ";
			for (int i = 0; i < 2000; ++i)
				s += "g(";
			s += "x";
			for (int i = 0; i < 2000; ++i)
				s += ")";
			s += "; }";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p4; pub bool f(bool a) { return a";
			for (int i = 0; i < 2000; ++i)
				s += " && a";
			s += "; }";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p5; pub void f(";
			s += "u8";
			for (int i = 0; i < 2000; ++i)
				s += "*";
			s += " p) {}";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p6; pub u32 f(u32 x) { if (x == 0) { return 0; }";
			for (int i = 1; i < 1500; ++i)
				s += " else if (x == " + std::to_string(i) + ") { return 1; }";
			s += " else { return 2; } }";
			pathological.push_back(std::move(s));
		}
		{
			std::string s = "module p7; pub void f() { ";
			for (int i = 0; i < 1500; ++i)
				s += "defer ";
			s += "{} }";
			pathological.push_back(std::move(s));
		}
		{
			// P1-7 regression: interleaved parens + member + binary chains must be bounded by
			// true AST height (<= 256), never multiplying to O(256^2) tree depth.
			std::string s = "module p8; struct S { u32 a; } pub u32 f(S x) { return ";
			for (int i = 0; i < 120; ++i)
				s += "(";
			s += "x";
			for (int i = 0; i < 120; ++i)
			{
				for (int j = 0; j < 20; ++j)
					s += ".a";
				for (int j = 0; j < 20; ++j)
					s += "+1";
				s += ")";
			}
			s += "; }";
			pathological.push_back(std::move(s));
		}
		for (const std::string& src: pathological)
		{
			Checked c = TypeCheck(src);
			EXPECT_TRUE(HasErrors(c.parsed.diagnostics) || HasErrors(c.model.diagnostics));
		}
	}

	TEST(RheniumTypeChecker, LocalSubSliceBindingsPreserveNoaliasProvenanceSoundly)
	{
		// Positive cases: provably disjoint local sub-slice bindings succeed.
		const std::vector<std::string> valid_cases = {
			// Sub-slices of enclosing `noalias` parameters.
			R"rhn(
void copy2(noalias const u8[] a, noalias u8[] b) {}
pub void ok_noalias_params(noalias const u8[] src, noalias u8[] dst)
requires src.len >= 4 && dst.len >= 4
{
    const u8[] s = src[1..4];
    u8[] d = dst[0..4];
    copy2(s, d);
}
)rhn",
			// Local sub-slice binding paired with fresh local stack array.
			R"rhn(
void copy2(noalias const u8[] a, noalias u8[] b) {}
pub u8 ok_param_and_local_arr(const u8[] data) requires data.len >= 4 {
    const u8[] sub = data[1..4];
    u8[4] local_buf = {0, 0, 0, 0};
    copy2(sub, local_buf[0..4]);
    return local_buf[0];
}
)rhn",
			// Local sub-slice binding paired with `out` scalar.
			R"rhn(
void fill_out(noalias const u8[] src, out usize n) { n = src.len; }
pub usize ok_subslice_and_out(const u8[] data) requires data.len >= 4 {
    const u8[] sub = data[0..4];
    usize n = 0;
    fill_out(sub, n);
    return n;
}
)rhn",
			// Chained sub-slices of distinct local arrays.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void ok_two_local_arrays() {
    u8[8] a = {0, 0, 0, 0, 0, 0, 0, 0};
    u8[8] b = {0, 0, 0, 0, 0, 0, 0, 0};
    u8[] sa = a[0..6];
    u8[] sa2 = sa[1..4];
    u8[] sb = b[0..4];
    take2(sa2, sb);
}
)rhn",
		};
		for (const std::string& src: valid_cases)
		{
			Checked c = TypeCheck(src);
			ASSERT_FALSE(HasErrors(c.parsed.diagnostics)) << src;
			EXPECT_FALSE(HasErrors(c.model.diagnostics))
				<< (c.model.diagnostics.empty() ? "" : c.model.diagnostics.front().message)
				<< "\n" << src;
		}

		// Adversarial negative cases: MUST ALL STILL BE REJECTED!
		const std::vector<std::string> invalid_cases = {
			// Two sub-slices from the same parameter root.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_same_root(u8[] x) requires x.len >= 8 {
    u8[] a = x[0..6];
    u8[] b = x[4..8];
    take2(a, b);
}
)rhn",
			// Two sub-slices from the same local array.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_same_local() {
    u8[8] a = {0, 0, 0, 0, 0, 0, 0, 0};
    u8[] sa = a[0..4];
    u8[] sb = a[2..6];
    take2(sa, sb);
}
)rhn",
			// Reassigned local sub-slice aliasing destination.
			R"rhn(
void take2(noalias const u8[] a, noalias u8[] b) {}
pub void bad_reassigned(noalias const u8[] src, noalias u8[] dst)
requires src.len >= 4 && dst.len >= 4
{
    const u8[] sub = src[0..4];
    sub = dst[0..4];
    take2(sub, dst);
}
)rhn",
			// Conditional reassignment in loop backedge.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_loop_backedge(noalias u8[] x, noalias u8[] y) {
    u8[] cur = x;
    usize i = 0;
    while (i < 2) decreases 2 - i {
        take2(cur, y);
        cur = y;
        i = i + 1;
    }
}
)rhn",
			// Defer call observes subsequent reassignment.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_defer_reassign(noalias u8[] x, noalias u8[] y) {
    u8[] cur = x;
    defer { take2(cur, y); }
    cur = y;
}
)rhn",
			// Ternary merges an aliasing branch.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_ternary(noalias u8[] x, noalias u8[] y, bool c) {
    u8[] s = c ? x : y;
    take2(s, y);
}
)rhn",
			// Non-noalias borrowed parameters remain rejected even via local bindings.
			R"rhn(
void take2(noalias const u8[] a, noalias u8[] b) {}
pub void bad_non_noalias_params(const u8[] x, u8[] y)
requires x.len >= 4 && y.len >= 4
{
    const u8[] sx = x[0..4];
    u8[] sy = y[0..4];
    take2(sx, sy);
}
)rhn",
			// Address-taken local slice poisons provenance fail-closed.
			R"rhn(
void take2(noalias const u8[] a, noalias u8[] b) {}
pub void bad_addr_taken(noalias const u8[] src, noalias u8[] dst)
requires src.len >= 4 && dst.len >= 4
{
    const u8[] sub = src[0..4];
    unsafe {
        const u8[]* p = &sub;
        *p = dst[0..4];
    }
    take2(sub, dst);
}
)rhn",
			// `const Struct` parameter with inline array is borrowed, so it cannot alias a
			// non-noalias mutable slice parameter.
			R"rhn(
struct BufHolder { u8[8] buf; }
void take2(noalias const u8[] a, noalias u8[] b) {}
pub void bad_const_struct_alias(const BufHolder h, u8[] dst) requires dst.len >= 4 {
    const u8[] sub = h.buf[0..4];
    take2(sub, dst);
}
)rhn",
			// P0-1 regression: `defer` inside a block that exits via backward `goto` BEFORE
			// scope exit runs on the jump, so `take2(cur, y)` aliases on the second pass.
			R"rhn(
void take2(noalias u8[] a, noalias u8[] b) {}
pub void bad_defer_backward_goto(noalias u8[] x, noalias u8[] y, bool c) {
    u8[] cur = x;
    u32 n = 0;
    bool go = c;
    again:
    take2(cur, y);
    if (n == 0) {
        defer { cur = y; }
        if (go) { go = false; goto again; }
        n = 2;
    }
}
)rhn",
			// P0-2 regression: reassigning an `out` slice parameter (`o = b"lit"`) cannot erase
			// the unknown caller-supplied value `o` held on entry when read earlier into `s`.
			R"rhn(
void take2(noalias const u8[] a, noalias u8[] b) {}
void bad_out_slice_reassign(out const u8[] o, u8[] z) {
    const u8[] s = o;
    o = b"lit";
    take2(s, z);
}
pub void caller(u8[] z) {
    const u8[] v = z;
    bad_out_slice_reassign(v, z);
}
)rhn",
			// P0-2 corollary: passing an `out` slice parameter's value directly to a non-`out`
			// `noalias` parameter must fail closed (`out` only guarantees the slot, not contents).
			R"rhn(
void take2(noalias const u8[] a, noalias u8[] b) {}
void bad_out_slice_direct(out const u8[] o, u8[] z) {
    take2(o, z);
}
)rhn",
		};
		for (const std::string& src: invalid_cases)
		{
			Checked c = TypeCheck(src);
			ASSERT_FALSE(HasErrors(c.parsed.diagnostics)) << src;
			EXPECT_TRUE(HasErrors(c.model.diagnostics)) << "Expected alias rejection:\n" << src;
		}
	}
}  // namespace
