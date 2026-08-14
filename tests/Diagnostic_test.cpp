#include "Parser.h"
#include "Semantics.h"
#include "Source.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium;

	TEST(RheniumDiagnostic, RendersTypeErrorsWithAnExactSourceUnderline)
	{
		const std::string source = R"rhn(u16 add(u8 narrow, u16 wide) {
    return narrow + wide;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "mixed_width.rhn", source),
			R"diag(mixed_width.rhn:2:12: error[type]: integer operator requires operands of the same exact type
 2 |     return narrow + wide;
   |            ^~~~~~~~~~~~~
   = note: left is u8, right is u16)diag"
		);
	}

	TEST(RheniumDiagnostic, UnderlinesAnUnrepresentableContextualLiteral)
	{
		const std::string source = R"rhn(u8 value() {
    return 256;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);
		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "literal.rhn", source),
			R"diag(literal.rhn:2:12: error[type]: integer literal `256` does not fit u8
 2 |     return 256;
   |            ^~~)diag"
		);
	}

	TEST(RheniumDiagnostic, ExplainsAnIntegerExpressionWithoutATypeContext)
	{
		const std::string source = R"rhn(void ambiguous() {
    1 + 2;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);
		const std::string rendered =
			FormatDiagnostic(semantics.diagnostics.front(), "ambiguous.rhn", source);
		EXPECT_NE(
			rendered.find(
				"ambiguous.rhn:2:5: error[type]: cannot infer a concrete type for ideal integer "
				"expression"
			),
			std::string::npos
		);
		EXPECT_NE(rendered.find(" 2 |     1 + 2;"), std::string::npos);
		EXPECT_NE(rendered.find("   |     ^~~~~"), std::string::npos);
		EXPECT_NE(
			rendered.find("an expression statement provides no integer type"),
			std::string::npos
		);
	}

	TEST(RheniumDiagnostic, PlacesACaretAtEndOfFileForMissingSyntax)
	{
		const std::string source = R"rhn(i32 main() {
    return 0i32;
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_EQ(parsed.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(parsed.diagnostics.front(), "missing_brace.rhn", source),
			"missing_brace.rhn:3:1: error[parser]: expected `}` to close block\n"
			" 3 | \n"
			"   | ^\n"
			"   = note: found `end of file`"
		);
	}

	TEST(RheniumDiagnostic, RendersOverflowProofErrorsAtTheExactExpression)
	{
		const std::string source = R"rhn(u8 increment(u8 value) {
    return value + 1u8;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_TRUE(HasErrors(semantics.diagnostics));

		const std::string rendered =
			FormatDiagnostic(semantics.diagnostics.front(), "overflow.rhn", source);
		EXPECT_NE(
			rendered.find(
				"overflow.rhn:2:12: error[proof]: cannot establish that `+` does not overflow"
			),
			std::string::npos
		);
		EXPECT_NE(rendered.find(" 2 |     return value + 1u8;"), std::string::npos);
		EXPECT_NE(rendered.find("   |            ^~~~~~~~~~~"), std::string::npos);
	}

	TEST(RheniumDiagnostic, ExplainsAndUnderlinesAnImpossibleConditionTerm)
	{
		const std::string source = R"rhn(u32 classify(u32 n, u32 k) {
    if (k < 0 || k > n) {
        return 0u32;
    }
    return 1u32;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "condition.rhn", source),
			R"diag(condition.rhn:2:9: error[proof]: condition term is provably always false
 2 |     if (k < 0 || k > n) {
   |         ^~~~~
   = note: left operand range is 0..4294967295; right operand range is exactly 0; reaching facts prove the right operand is less than or equal to the left operand; therefore `<` cannot be true)diag"
		);
	}

	TEST(RheniumDiagnostic, UnderlinesAnUnprovedRuntimeAllocationExtent)
	{
		const std::string source = R"rhn(void allocate(usize count) {
    var u64[count] values;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "allocation.rhn", source),
			R"diag(allocation.rhn:2:13: error[proof]: cannot establish that runtime array allocation size fits usize
 2 |     var u64[count] values;
   |             ^~~~~
   = note: bound the extent so extent * element storage size is at most usize.max)diag"
		);
	}

	TEST(RheniumDiagnostic, ExplainsAConditionContradictedByAContractRelation)
	{
		const std::string source = R"rhn(u32 redundant(u32 n, u32 k)
requires k <= n
{
    if (k > n) {
        return 0;
    }
    return n - k;
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "relation.rhn", source),
			R"diag(relation.rhn:4:9: error[proof]: condition term is provably always false
 4 |     if (k > n) {
   |         ^~~~~
   = note: left operand range is 0..4294967295; right operand range is 0..4294967295; reaching facts prove the left operand is less than or equal to the right operand; therefore `>` cannot be true)diag"
		);
	}

	TEST(RheniumDiagnostic, ExplainsARequiresClauseImpliedByEarlierClauses)
	{
		const std::string source = R"rhn(void constrained(u32 n, u32 k)
requires k <= n
requires n < u32.max
requires k < u32.max
{
}
)rhn";
		ParseResult       parsed = Parser(source).ParseModule();
		ASSERT_NE(parsed.module, nullptr);
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel semantics = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(semantics.diagnostics));
		Prover().Prove(*parsed.module, semantics);
		ASSERT_EQ(semantics.diagnostics.size(), 1u);

		EXPECT_EQ(
			FormatDiagnostic(semantics.diagnostics.front(), "redundant-requires.rhn", source),
			R"diag(redundant-requires.rhn:4:10: error[proof]: redundant `requires` clause
 4 | requires k < u32.max
   |          ^~~~~~~~~~~
   = note: this condition already follows from the parameter types and preceding `requires` clauses)diag"
		);
	}

	TEST(RheniumDiagnostic, ExpandsTabsAndRendersMultilineSpansAndNotes)
	{
		const std::string source = "first\n\tsecond thing\nthird\n";
		const Diagnostic  diagnostic{
            DiagnosticSeverity::Warning,
            DiagnosticPhase::Parser,
            SourceSpan{
					   SourcePosition{7, 2, 2},
					   SourcePosition{25, 3, 6},
					   },
            "spans lines",
            "first detail line\nsecond detail line",
        };

		EXPECT_EQ(
			FormatDiagnostic(diagnostic, "multi.rhn", source),
			R"diag(multi.rhn:2:2: warning[parser]: spans lines
 2 |     second thing
   |     ^~~~~~~~~~~~
 3 | third
   | ~~~~~
   = note: first detail line
   =       second detail line)diag"
		);
	}

	TEST(RheniumDiagnostic, ElidesTheMiddleOfVeryLargeSpans)
	{
		const std::string source = "one\ntwo\nthree\nfour\nfive\nsix\n";
		const Diagnostic  diagnostic{
            DiagnosticSeverity::Error,
            DiagnosticPhase::Lexer,
            SourceSpan{
					   SourcePosition{0, 1, 1},
					   SourcePosition{27, 6, 4},
					   },
            "large span",
			 {  },
        };
		const std::string rendered = FormatDiagnostic(diagnostic, "large.rhn", source);
		EXPECT_NE(rendered.find(" 1 | one"), std::string::npos);
		EXPECT_NE(rendered.find("   | ..."), std::string::npos);
		EXPECT_NE(rendered.find(" 6 | six"), std::string::npos);
		EXPECT_EQ(rendered.find(" 3 | three"), std::string::npos);
	}

	TEST(RheniumDiagnostic, SupportsColorAndSuppressesFakeDriverLocations)
	{
		const Diagnostic diagnostic{
			DiagnosticSeverity::Error,
			DiagnosticPhase::Driver,
			SourceSpan{},
			"native linker failed",
			"exit status 1",
		};
		const std::string rendered =
			FormatDiagnostic(diagnostic, "program.rhn", "i32 main() {}", true);
		EXPECT_NE(rendered.find("\033[1;31merror[driver]\033[0m"), std::string::npos);
		EXPECT_NE(rendered.find("program.rhn\033[0m: "), std::string::npos);
		EXPECT_EQ(rendered.find("program.rhn:1:1"), std::string::npos);
		EXPECT_EQ(rendered.find(" | "), std::string::npos);
		EXPECT_NE(rendered.find("note\033[0m: exit status 1"), std::string::npos);
	}
}  // namespace
