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
    var u8 value = 0u8;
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
	}

	TEST(RheniumVerificationIR, LowersCForRangeForAndShortCircuitControlFlow)
	{
		LoweredSource lowered = Lower(R"rhn(
u8 scan(const u8[] bytes, u8 limit) {
    var u8 result = 0u8;
    for (var u8 index = 0u8; index < limit; index += 1u8) {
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
    var u8 result = value + 1u8;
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

	TEST(RheniumVerificationIR, RecordsCallPlaceAndRegionEffects)
	{
		LoweredSource lowered = Lower(R"rhn(
void fill(noalias u8[] destination, out usize written) {
    written = destination.len;
}
usize invoke() {
    var u8[4] bytes;
    var usize count = 0usize;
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
		auto has = [&](std::string_view needle)
		{
			return std::any_of(
				issues.begin(),
				issues.end(),
				[&](const VerificationIRIssue& issue)
				{ return issue.message.find(needle) != std::string::npos; }
			);
		};
		EXPECT_TRUE(has("invalid destination"));
		EXPECT_TRUE(has("call instruction occurs inside a wrapping region"));
		EXPECT_TRUE(has("exactly one input per predecessor"));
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
}  // namespace
