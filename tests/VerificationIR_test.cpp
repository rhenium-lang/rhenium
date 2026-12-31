#include "Parser.h"
#include "Semantics.h"
#include "VerificationIR.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <string>
#include <string_view>
#include <vector>

namespace
{
	using namespace Rhenium;

	struct LoweredSource
	{
		std::string             source;
		ParseResult             parsed;
		SemanticModel           semantics;
		VerificationBuildResult verification;
	};

	LoweredSource Lower(std::string source)
	{
		LoweredSource lowered;
		lowered.source = std::move(source);
		lowered.parsed = Parser(lowered.source).ParseModule();
		if (lowered.parsed.module && !HasErrors(lowered.parsed.diagnostics))
		{
			lowered.semantics = TypeChecker().Check(*lowered.parsed.module);
			if (!HasErrors(lowered.semantics.diagnostics))
				lowered.verification = BuildVerificationIR(
					*lowered.parsed.module,
					lowered.semantics
				);
		}
		return lowered;
	}

	const VerificationFunction& Function(
		const VerificationModule& module,
		std::string_view          name
	)
	{
		const auto found = std::find_if(
			module.functions.begin(),
			module.functions.end(),
			[&](const VerificationFunction& function) { return module.String(function.name) == name; }
		);
		EXPECT_NE(found, module.functions.end());
		return *found;
	}

	std::size_t CountOperation(
		const VerificationFunction& function,
		VerificationOperation       operation
	)
	{
		return static_cast<std::size_t>(std::count_if(
			function.instructions.begin(),
			function.instructions.end(),
			[&](const VerificationInstruction& instruction)
			{ return instruction.operation == operation; }
		));
	}

	std::size_t CountEdge(const VerificationFunction& function, VerificationEdgeKind kind)
	{
		return static_cast<std::size_t>(std::count_if(
			function.edges.begin(),
			function.edges.end(),
			[&](const VerificationEdge& edge) { return edge.kind == kind; }
		));
	}

	bool HasIssue(const std::vector<VerificationIRIssue>& issues, std::string_view text)
	{
		return std::any_of(
			issues.begin(),
			issues.end(),
			[&](const VerificationIRIssue& issue)
			{ return issue.message.find(text) != std::string::npos; }
		);
	}

	std::vector<std::string> EdgeSummary(
		const VerificationModule&   module,
		const VerificationFunction& function
	)
	{
		auto name = [](VerificationEdgeKind kind)
		{
			switch (kind)
			{
				case VerificationEdgeKind::Normal: return "normal";
				case VerificationEdgeKind::True: return "true";
				case VerificationEdgeKind::False: return "false";
				case VerificationEdgeKind::Case: return "case";
				case VerificationEdgeKind::Default: return "default";
				case VerificationEdgeKind::Break: return "break";
				case VerificationEdgeKind::Continue: return "continue";
				case VerificationEdgeKind::Goto: return "goto";
			}
			return "invalid";
		};
		std::vector<std::string> result;
		result.reserve(function.edges.size());
		for (const VerificationEdge& edge: function.edges)
			result.push_back(
				std::string(module.String(function.blocks[edge.from.value].name)) + " --"
				+ name(edge.kind) + "--> "
				+ std::string(module.String(function.blocks[edge.to.value].name))
			);
		return result;
	}

	TEST(RheniumVerificationIR, ContextualIntegerExpressionsReachIrWithConcreteTypes)
	{
		LoweredSource lowered = Lower(R"rhn(
u32 sum() { return (1 + 2) + (3 + 4); }
u8 first(const u8[] values) { return values[0]; }
u8 middle_byte(u16 value) { return value.bits[1 + 1..8 + 2]; }
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(lowered.verification.diagnostics.empty());
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		for (const VerificationType& type: lowered.verification.module.types)
			EXPECT_NE(type.kind, VerificationTypeKind::UntypedInteger);

		const VerificationFunction& sum = Function(lowered.verification.module, "sum");
		EXPECT_EQ(CountOperation(sum, VerificationOperation::CheckedAdd), 3u);
		const VerificationFunction& first = Function(lowered.verification.module, "first");
		EXPECT_EQ(CountOperation(first, VerificationOperation::Index), 1u);
	}

	TEST(RheniumVerificationIR, BuildsDenseCfgSsaAndSourceProvenance)
	{
		LoweredSource lowered = Lower(R"rhn(
module tests.verification_ir;

u8 select_next(u8 value, u8 fallback, bool choose)
requires value < u8.max
{
    const u8 next = value + 1u8;
    return choose ? next : fallback;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(lowered.verification.diagnostics.empty());
		const std::vector<VerificationIRIssue> issues =
			VerifyVerificationIR(lowered.verification.module);
		for (const VerificationIRIssue& issue: issues)
			ADD_FAILURE() << issue.message;
		ASSERT_TRUE(issues.empty());

		const VerificationFunction& function =
			Function(lowered.verification.module, "select_next");
		EXPECT_EQ(function.id.value, 0u);
		ASSERT_FALSE(function.blocks.empty());
		EXPECT_EQ(function.entry.value, 0u);
		EXPECT_EQ(function.symbols.size(), 4u);
		EXPECT_EQ(function.places.size(), function.symbols.size());
		EXPECT_EQ(CountOperation(function, VerificationOperation::Assume), 1u);
		EXPECT_EQ(CountOperation(function, VerificationOperation::CheckedAdd), 1u);
		EXPECT_EQ(CountOperation(function, VerificationOperation::Phi), 1u);

		const auto addition = std::find_if(
			function.instructions.begin(),
			function.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::CheckedAdd; }
		);
		ASSERT_NE(addition, function.instructions.end());
		ASSERT_TRUE(addition->origin);
		const SourceSpan span = lowered.verification.module.origins[addition->origin.value].span;
		EXPECT_EQ(span.begin.offset, lowered.source.find("value + 1u8"));

		const std::string dump = DumpVerificationIR(lowered.verification.module);
		EXPECT_NE(dump.find("verification_module tests.verification_ir"), std::string::npos);
		EXPECT_NE(dump.find("checked.add"), std::string::npos);
		EXPECT_NE(dump.find("phi"), std::string::npos);
	}

	TEST(RheniumVerificationIR, MakesStructuredAndUnstructuredEdgesExplicit)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 flow(u8 limit) {
    u8 value = 0u8;
again:
    while (value < limit) {
        value += 1u8;
        if (value == 2u8) { continue; }
        if (value == 3u8) { break; }
    }
    if (value == 4u8) { goto again; }
    match value {
        0u8 => { return 1u8; }
        _ => { return value; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		const std::vector<VerificationIRIssue> issues =
			VerifyVerificationIR(lowered.verification.module);
		for (const VerificationIRIssue& issue: issues)
			ADD_FAILURE() << issue.message;
		ASSERT_TRUE(issues.empty());

		const VerificationFunction& function = Function(lowered.verification.module, "flow");
		EXPECT_GE(CountEdge(function, VerificationEdgeKind::True), 3u);
		EXPECT_GE(CountEdge(function, VerificationEdgeKind::False), 3u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Break), 1u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Continue), 1u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Goto), 1u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Case), 1u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Default), 1u);
		EXPECT_EQ(
			EdgeSummary(lowered.verification.module, function),
			(std::vector<std::string>{
				"entry.0 --normal--> label.1",
				"label.1 --normal--> while.header.2",
				"while.header.2 --true--> while.body.3",
				"while.header.2 --false--> while.exit.4",
				"while.body.3 --true--> if.then.5",
				"while.body.3 --false--> if.else.6",
				"if.then.5 --continue--> while.header.2",
				"if.else.6 --normal--> if.merge.7",
				"if.merge.7 --true--> if.then.8",
				"if.merge.7 --false--> if.else.9",
				"if.then.8 --break--> while.exit.4",
				"if.else.9 --normal--> if.merge.10",
				"if.merge.10 --normal--> while.header.2",
				"while.exit.4 --true--> if.then.11",
				"while.exit.4 --false--> if.else.12",
				"if.then.11 --goto--> label.1",
				"if.else.12 --normal--> if.merge.13",
				"if.merge.13 --case--> match.arm.15",
				"if.merge.13 --default--> match.arm.16",
			})
		);
	}

	TEST(RheniumVerificationIR, LowersCForRangeForAndShortCircuitControlFlow)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 scan(const u8[] bytes, u8 limit) {
    u8 result = 0u8;
    for (u8 index = 0u8; index < limit; index += 1u8) {
        if (index != 0u8 && result == 0u8) { result = index; }
    }
    for (u8 byte in bytes) {
        if (byte == result || byte == limit) { break; }
    }
    return result;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		const std::vector<VerificationIRIssue> issues =
			VerifyVerificationIR(lowered.verification.module);
		for (const VerificationIRIssue& issue: issues)
			ADD_FAILURE() << issue.message;
		ASSERT_TRUE(issues.empty());

		const VerificationFunction& function = Function(lowered.verification.module, "scan");
		EXPECT_EQ(CountOperation(function, VerificationOperation::RangeHasNext), 1u);
		EXPECT_EQ(CountOperation(function, VerificationOperation::RangeElement), 1u);
		EXPECT_GE(CountOperation(function, VerificationOperation::Phi), 2u);
		EXPECT_EQ(CountEdge(function, VerificationEdgeKind::Break), 1u);
	}

	TEST(RheniumVerificationIR, KeepsCheckedAndWrappingArithmeticStructurallyDistinct)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 arithmetic(u8 value)
requires value < u8.max
{
    u8 result = value + 1u8;
    wrapping {
        result += 1u8;
        result <<= 1u8;
    }
    return result;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& function = Function(lowered.verification.module, "arithmetic");
		EXPECT_EQ(CountOperation(function, VerificationOperation::CheckedAdd), 1u);
		EXPECT_EQ(CountOperation(function, VerificationOperation::WrappingAdd), 1u);
		EXPECT_EQ(CountOperation(function, VerificationOperation::WrappingShiftLeft), 1u);
		for (const VerificationInstruction& instruction: function.instructions)
		{
			if (instruction.operation == VerificationOperation::CheckedAdd)
			{
				EXPECT_FALSE(instruction.in_wrapping);
			}
			if (instruction.operation == VerificationOperation::WrappingAdd
			    || instruction.operation == VerificationOperation::WrappingShiftLeft)
			{
				EXPECT_TRUE(instruction.in_wrapping);
			}
		}
	}

	TEST(RheniumVerificationIR, KeepsFloatingPointOperationsOpaqueToIntegerProofRules)
	{
		LoweredSource lowered = Lower(R"rhn(
float64 calculate(float64 left, float64 right) {
    float64 result = left + right;
    result /= right;
    return -result;
}
float32 convert(u32 value) { return float32(value); }
bool compare(float64 left, float64 right) { return left < right; }
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& calculate = Function(lowered.verification.module, "calculate");
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::FloatConstant), 0u);
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::FloatingAdd), 1u);
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::FloatingDivide), 1u);
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::FloatingNegate), 1u);
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::CheckedAdd), 0u);
		EXPECT_EQ(CountOperation(calculate, VerificationOperation::Divide), 0u);
		const VerificationFunction& convert = Function(lowered.verification.module, "convert");
		EXPECT_EQ(CountOperation(convert, VerificationOperation::FloatingConvert), 1u);
		EXPECT_EQ(CountOperation(convert, VerificationOperation::Convert), 0u);
		const VerificationFunction& compare = Function(lowered.verification.module, "compare");
		EXPECT_EQ(CountOperation(compare, VerificationOperation::FloatingLess), 1u);
		const std::string dump = DumpVerificationIR(lowered.verification.module);
		EXPECT_NE(dump.find("float.add"), std::string::npos);
		EXPECT_NE(dump.find("float.divide"), std::string::npos);
		EXPECT_NE(dump.find("float.less"), std::string::npos);
		EXPECT_NE(dump.find("float.convert"), std::string::npos);
	}

	TEST(RheniumVerificationIR, RecordsCallPlaceAndRegionEffects)
	{
		LoweredSource lowered = Lower(R"rhn(
void fill(noalias u8[] destination, out usize written) {
    written = destination.len;
}
usize invoke() {
    u8[4] bytes;
    usize count = 0usize;
    fill(bytes, count);
    return count;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& function = Function(lowered.verification.module, "invoke");
		const auto call = std::find_if(
			function.instructions.begin(),
			function.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::Call; }
		);
		ASSERT_NE(call, function.instructions.end());
		ASSERT_TRUE(call->callee);
		EXPECT_EQ(lowered.verification.module.String(
			lowered.verification.module.functions[call->callee.value].name
		), "fill");
		ASSERT_GE(call->effect_count, 2u);
		bool writes_place  = false;
		bool writes_region = false;
		for (std::uint32_t index = call->first_effect;
		     index < call->first_effect + call->effect_count;
		     ++index)
		{
			writes_place = writes_place
			            || function.effects[index].kind == VerificationEffectKind::WritePlace;
			writes_region = writes_region
			             || function.effects[index].kind == VerificationEffectKind::WriteRegion;
		}
		EXPECT_TRUE(writes_place);
		EXPECT_TRUE(writes_region);
	}

	TEST(RheniumVerificationIR, CarriesResolvedTransitivePurityIntoVerificationIR)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 pure_leaf(bool first) {
    if (first) { return 1u8; }
    return 2u8;
}

u8 pure_caller(bool first) {
    return pure_leaf(first);
}

void writes_out(out u8 value) {
    value = 1u8;
}

u8 calls_writer(bool first) {
    u8 value = 0u8;
    writes_out(value);
    return first ? value : 2u8;
}

u8 has_loop(bool first) {
    while (first) { return 1u8; }
    return 2u8;
}

u8 allocates(bool first, u8 count) {
    u8[count] bytes;
    if (first) { return 1u8; }
    return 2u8;
}

u8 recurses(bool first) {
    if (first) { return 1u8; }
    return recurses(true);
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		EXPECT_TRUE(Function(lowered.verification.module, "pure_leaf").is_contract_pure);
		EXPECT_TRUE(Function(lowered.verification.module, "pure_caller").is_contract_pure);
		EXPECT_FALSE(Function(lowered.verification.module, "writes_out").is_contract_pure);
		EXPECT_FALSE(Function(lowered.verification.module, "calls_writer").is_contract_pure);
		EXPECT_FALSE(Function(lowered.verification.module, "has_loop").is_contract_pure);
		EXPECT_FALSE(Function(lowered.verification.module, "allocates").is_contract_pure);
		EXPECT_FALSE(Function(lowered.verification.module, "recurses").is_contract_pure);
	}

	TEST(RheniumVerificationIR, VerifierRejectsMalformedCfgSsaAndWrappingCalls)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 identity(u8 value) { return value; }
u8 caller(u8 value, bool choose) {
    const u8 selected = choose ? value : 0u8;
    return identity(selected);
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());

		VerificationModule malformed = lowered.verification.module;
		VerificationFunction& caller = malformed.functions[1];
		ASSERT_FALSE(caller.edges.empty());
		caller.edges.front().to = BlockId::FromIndex(
			static_cast<std::uint32_t>(caller.blocks.size() + 10)
		);
		caller.edges.front().kind = VerificationEdgeKind::Normal;
		auto call = std::find_if(
			caller.instructions.begin(),
			caller.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::Call; }
		);
		ASSERT_NE(call, caller.instructions.end());
		call->in_wrapping = true;
		auto phi = std::find_if(
			caller.instructions.begin(),
			caller.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::Phi; }
		);
		ASSERT_NE(phi, caller.instructions.end());
		phi->phi_input_count = 1;

		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(malformed);
		EXPECT_TRUE(HasIssue(issues, "invalid destination"));
		EXPECT_TRUE(HasIssue(issues, "one true and one false edge"));
		EXPECT_TRUE(HasIssue(issues, "call instruction occurs inside a wrapping region"));
		EXPECT_TRUE(HasIssue(issues, "exactly one input per predecessor"));
	}

	TEST(RheniumVerificationIR, VerifierRejectsInvalidIdsAndMissingProvenance)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 identity(u8 value) { return value; }
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());

		VerificationModule malformed = lowered.verification.module;
		VerificationFunction& function = malformed.functions.front();
		malformed.origin = OriginId::Invalid();
		ASSERT_GT(malformed.origins.size(), 1u);
		malformed.origins.back().parent = OriginId::FromIndex(
			static_cast<std::uint32_t>(malformed.origins.size() - 1)
		);
		function.return_type = VerificationTypeId::FromIndex(
			static_cast<std::uint32_t>(malformed.types.size() + 1)
		);
		ASSERT_FALSE(function.symbols.empty());
		function.symbols.front().place = PlaceId::FromIndex(
			static_cast<std::uint32_t>(function.places.size() + 1)
		);
		ASSERT_FALSE(function.places.empty());
		function.places.front().type = VerificationTypeId::Invalid();
		ASSERT_FALSE(function.instructions.empty());
		function.instructions.front().origin = OriginId::Invalid();
		ASSERT_FALSE(function.values.empty());
		function.values.front().type = VerificationTypeId::Invalid();

		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(malformed);
		EXPECT_TRUE(HasIssue(issues, "module has no valid source provenance"));
		EXPECT_TRUE(HasIssue(issues, "source provenance has an invalid parent"));
		EXPECT_TRUE(HasIssue(issues, "function has an invalid return type ID"));
		EXPECT_TRUE(HasIssue(issues, "symbol has an invalid place ID"));
		EXPECT_TRUE(HasIssue(issues, "place has an invalid type ID"));
		EXPECT_TRUE(HasIssue(issues, "instruction has no valid source provenance"));
		EXPECT_TRUE(HasIssue(issues, "SSA value has an invalid type"));
	}

	TEST(RheniumVerificationIR, VerifierRejectsMissingTerminatorsAndUseBeforeDefinition)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 order(u8 value)
requires value < 253u8
{
    const u8 first = value + 1u8;
    return first + 1u8;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());

		VerificationModule malformed = lowered.verification.module;
		VerificationFunction& function = malformed.functions.front();
		function.blocks.front().terminator.kind = VerificationTerminatorKind::Invalid;
		std::vector<VerificationInstruction*> additions;
		for (VerificationInstruction& instruction: function.instructions)
			if (instruction.operation == VerificationOperation::CheckedAdd)
				additions.push_back(&instruction);
		ASSERT_EQ(additions.size(), 2u);
		ASSERT_GT(additions.front()->operand_count, 0u);
		function.operands[additions.front()->first_operand] = additions.back()->result;

		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(malformed);
		EXPECT_TRUE(HasIssue(issues, "block has no terminator"));
		EXPECT_TRUE(HasIssue(issues, "SSA operand does not dominate its use"));
	}

	TEST(RheniumVerificationIR, VerifierRejectsInvalidAugmentedAndInvariantMetadata)
	{
		LoweredSource lowered = Lower(R"rhn(
void count(u8 limit) {
    u8 index = 0u8;
    while (index < limit)
    invariant index <= limit
    { index += 1u8; }
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());

		VerificationModule malformed = lowered.verification.module;
		VerificationFunction& function = malformed.functions.front();
		auto constant = std::find_if(
			function.instructions.begin(),
			function.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::IntegerConstant; }
		);
		ASSERT_NE(constant, function.instructions.end());
		constant->is_augmented_assignment = true;
		constant->invariant_role = VerificationInvariantRole::Entry;
		auto invariant = std::find_if(
			function.instructions.begin(),
			function.instructions.end(),
			[](const VerificationInstruction& instruction)
			{ return instruction.operation == VerificationOperation::LoopInvariant; }
		);
		ASSERT_NE(invariant, function.instructions.end());
		invariant->invariant_role = VerificationInvariantRole::None;
		invariant->operand_count = 0;

		const std::vector<VerificationIRIssue> issues = VerifyVerificationIR(malformed);
		EXPECT_TRUE(HasIssue(issues, "augmented-assignment marker is on an invalid operation"));
		EXPECT_TRUE(HasIssue(issues, "non-invariant instruction has a loop-invariant role"));
		EXPECT_TRUE(HasIssue(issues, "loop invariant has no edge role"));
		EXPECT_TRUE(HasIssue(issues, "loop invariant must have one condition operand"));
	}

	TEST(RheniumVerificationIR, GivesShadowedLocalsDistinctDenseIdentities)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 shadow(u8 input) {
    u8 value = input;
    {
        u8 value = 1u8;
        value += 1u8;
    }
    return value;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& function = Function(lowered.verification.module, "shadow");
		std::vector<PlaceId> value_places;
		for (const VerificationSymbol& symbol: function.symbols)
			if (lowered.verification.module.String(symbol.name) == "value")
				value_places.push_back(symbol.place);
		ASSERT_EQ(value_places.size(), 2u);
		EXPECT_NE(value_places[0], value_places[1]);
	}

	TEST(RheniumVerificationIR, LowersSpecCallsLemmaCallsAndBoundedForall)
	{
		LoweredSource lowered = Lower(R"rhn(
spec u32 double_spec(u32 x)
requires x <= 100
{
    return x + x;
}

lemma double_lemma(u32 x)
requires x <= 100
ensures double_spec(x) == x + x
{
}

u32 use_specs(const u32[] xs, u32 x)
requires x <= 100
requires forall (usize i in 0..xs.len) xs[i] <= double_spec(x)
{
    double_lemma(x);
    return x;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& spec_fn  = Function(lowered.verification.module, "double_spec");
		const VerificationFunction& lemma_fn = Function(lowered.verification.module, "double_lemma");
		const VerificationFunction& user_fn  = Function(lowered.verification.module, "use_specs");
		EXPECT_TRUE(spec_fn.is_spec);
		EXPECT_FALSE(spec_fn.is_lemma);
		EXPECT_TRUE(lemma_fn.is_lemma);
		EXPECT_FALSE(lemma_fn.is_spec);
		EXPECT_EQ(CountOperation(user_fn, VerificationOperation::Forall), 1u);
		EXPECT_EQ(CountOperation(user_fn, VerificationOperation::LemmaCall), 1u);
		EXPECT_EQ(CountOperation(user_fn, VerificationOperation::SpecCall), 1u);
		EXPECT_EQ(CountOperation(user_fn, VerificationOperation::Call), 0u);
		const std::string dumped = DumpVerificationIR(lowered.verification.module);
		EXPECT_NE(dumped.find("spec.call"), std::string::npos);
		EXPECT_NE(dumped.find("lemma.call"), std::string::npos);
		EXPECT_NE(dumped.find("forall"), std::string::npos);

		VerificationModule malformed = lowered.verification.module;
		for (VerificationFunction& fn: malformed.functions)
			for (VerificationInstruction& ins: fn.instructions)
				if (ins.operation == VerificationOperation::Forall)
					ins.operand_count = 1;
		EXPECT_FALSE(VerifyVerificationIR(malformed).empty());
	}

	TEST(RheniumVerificationIR, DumpIsDeterministicAcrossIndependentFrontends)
	{
		const std::string source = R"rhn(
u8 choose(u8 left, u8 right, bool first) {
    return first ? left : right;
}
)rhn";
		LoweredSource first  = Lower(source);
		LoweredSource second = Lower(source);
		ASSERT_FALSE(HasErrors(first.semantics.diagnostics));
		ASSERT_FALSE(HasErrors(second.semantics.diagnostics));
		EXPECT_EQ(
			DumpVerificationIR(first.verification.module),
			DumpVerificationIR(second.verification.module)
		);
	}

	TEST(RheniumVerificationIR, SnapshotsDecreasesBeforeSideEffectingLoopCondition)
	{
		LoweredSource lowered_while = Lower(R"rhn(
bool bump(out u64 x) {
    x = 10;
    return true;
}
void loop_while() {
    u64 x = 10;
    while (bump(x))
    decreases x
    {
        if (x > 0) { x -= 1; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered_while.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered_while.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered_while.verification.module).empty());
		const VerificationFunction& while_fn = Function(lowered_while.verification.module, "loop_while");
		// Find first TerminationCheck (entry snapshot) and first Call in the loop header block.
		bool seen_entry_before_call = false;
		for (const VerificationBlock& block: while_fn.blocks)
		{
			if (lowered_while.verification.module.String(block.name).find("while.header") == std::string_view::npos)
				continue;
			int first_term_idx = -1;
			int first_call_idx = -1;
			int idx            = 0;
			for (InstructionId id = block.first_instruction; id.IsValid();
			     id = while_fn.instructions[id.value].next, ++idx)
			{
				const VerificationInstruction& ins = while_fn.instructions[id.value];
				if (ins.operation == VerificationOperation::TerminationCheck && first_term_idx < 0)
					first_term_idx = idx;
				if (ins.operation == VerificationOperation::Call && first_call_idx < 0)
					first_call_idx = idx;
			}
			if (first_term_idx >= 0 && first_call_idx >= 0 && first_term_idx < first_call_idx)
				seen_entry_before_call = true;
		}
		EXPECT_TRUE(seen_entry_before_call) << DumpVerificationIR(lowered_while.verification.module);

		LoweredSource lowered_for = Lower(R"rhn(
bool bump(out u64 x) {
    x = 10;
    return true;
}
void loop_for() {
    for (u64 x = 10; bump(x); )
    decreases x
    {
        if (x > 0) { x -= 1; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered_for.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered_for.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered_for.verification.module).empty());
		const VerificationFunction& for_fn = Function(lowered_for.verification.module, "loop_for");
		bool for_entry_before_call = false;
		for (const VerificationBlock& block: for_fn.blocks)
		{
			if (lowered_for.verification.module.String(block.name).find("for.header") == std::string_view::npos)
				continue;
			int first_term_idx = -1;
			int first_call_idx = -1;
			int idx            = 0;
			for (InstructionId id = block.first_instruction; id.IsValid();
			     id = for_fn.instructions[id.value].next, ++idx)
			{
				const VerificationInstruction& ins = for_fn.instructions[id.value];
				if (ins.operation == VerificationOperation::TerminationCheck && first_term_idx < 0)
					first_term_idx = idx;
				if (ins.operation == VerificationOperation::Call && first_call_idx < 0)
					first_call_idx = idx;
			}
			if (first_term_idx >= 0 && first_call_idx >= 0 && first_term_idx < first_call_idx)
				for_entry_before_call = true;
		}
		EXPECT_TRUE(for_entry_before_call) << DumpVerificationIR(lowered_for.verification.module);
	}

	TEST(RheniumVerificationIR, PreservesDeferWrappingModeFromDeclarationSite)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 outside_defer(u8 x) {
    u8 y = x;
    defer { y = y + 1; }
    wrapping {
        return y;
    }
}

u8 inside_defer(u8 x) {
    u8 y = x;
    wrapping {
        defer { y = y + 1; }
    }
    return y;
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());

		const VerificationFunction& outside_fn = Function(lowered.verification.module, "outside_defer");
		bool found_outside_checked_add = false;
		for (const VerificationInstruction& ins: outside_fn.instructions)
		{
			if (ins.operation == VerificationOperation::CheckedAdd)
			{
				found_outside_checked_add = true;
				EXPECT_FALSE(ins.in_wrapping);
			}
			EXPECT_NE(ins.operation, VerificationOperation::WrappingAdd);
		}
		EXPECT_TRUE(found_outside_checked_add);

		const VerificationFunction& inside_fn = Function(lowered.verification.module, "inside_defer");
		bool found_inside_wrapping_add = false;
		for (const VerificationInstruction& ins: inside_fn.instructions)
		{
			if (ins.operation == VerificationOperation::WrappingAdd)
			{
				found_inside_wrapping_add = true;
				EXPECT_TRUE(ins.in_wrapping);
			}
			EXPECT_NE(ins.operation, VerificationOperation::CheckedAdd);
		}
		EXPECT_TRUE(found_inside_wrapping_add);
	}

	TEST(RheniumVerificationIR, MarksNestedSliceBindingsInUnknownAliasRegions)
	{
		LoweredSource lowered = Lower(R"rhn(
union U { u8[] s; void none; }
void inspect(u8[][] arr, U u, U[] u_arr)
requires arr.len >= 1 && u_arr.len >= 1
{
    u8[] z = arr[0];
    _ = z;
    for (u8[] elem in arr) {
        _ = elem;
    }
    match (u) {
        U.s(v) => { _ = v; }
        U.none => {}
    }
    match (u_arr[0]) {
        U.s(w) => { _ = w; }
        U.none => {}
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(lowered.parsed.diagnostics));
		ASSERT_FALSE(HasErrors(lowered.semantics.diagnostics));
		ASSERT_TRUE(VerifyVerificationIR(lowered.verification.module).empty());
		const VerificationFunction& fn = Function(lowered.verification.module, "inspect");
		// z (`arr[0]`), elem (`for`), and w (`match (u_arr[0])`) go into unknown_alias_regions;
		// v (`match (u)` on a parameter union) gets a region_alias_edge to u's payload region.
		EXPECT_GE(fn.unknown_alias_regions.size(), 3u);
		EXPECT_FALSE(fn.region_alias_edges.empty());
	}
}  // namespace
