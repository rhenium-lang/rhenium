#include "Parser.h"

#include <gtest/gtest.h>

#include <string>
#include <vector>

namespace
{
	using namespace Rhenium;

	struct Parsed
	{
		ParseResult result;
	};

	Parsed Parse(std::string source)
	{
		Parsed parsed;
		parsed.result = Parser(source).ParseModule();
		return parsed;
	}

	TEST(RheniumParser, EmptyTranslationUnitIsValid)
	{
		Parsed parsed = Parse("");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_NE(parsed.result.module, nullptr);
		EXPECT_TRUE(parsed.result.module->declarations.empty());
	}

	TEST(RheniumParser, DiagnosesMissingParenthesizedOperandsWithoutDereferencingThem)
	{
		for (const std::string expression: {"(;)", "((;))", "(,)", "(return)"})
		{
			SCOPED_TRACE(expression);
			Parsed parsed = Parse("i32 main() { return " + expression + "; }");
			ASSERT_NE(parsed.result.module, nullptr);
			EXPECT_TRUE(HasErrors(parsed.result.diagnostics));
		}
	}

	TEST(RheniumParser, DiagnosesMissingIndexRangeOperandsWithoutDereferencingThem)
	{
		for (const std::string expression: {
				 "values[0..]", "values[0..=]", "values[;..1]", "values[;..=1]",
				 "values[0..", "values[0..=", "values[;..]", "values[;..=]",
			 })
		{
			SCOPED_TRACE(expression);
			Parsed parsed = Parse("i32 main(u8[] values) { return " + expression + "; }");
			ASSERT_NE(parsed.result.module, nullptr);
			EXPECT_TRUE(HasErrors(parsed.result.diagnostics));
		}
	}

	TEST(RheniumParser, TruncatedEditsKeepOwnedDiagnosticsWithinTheSource)
	{
		for (const std::string source: {
				 "i32 main(u8[] values) { return values[0..1].len; }",
				 "i32 main() { return call((1 + 2), 3 ? 4 : 5); }",
				 "i32 main() { u8[count + 1] values; return 0; }",
				 "i32 main() { return lut(default = 0) { 1..3 => 5; }; }",
			 })
		{
			SCOPED_TRACE(source);
			ASSERT_FALSE(HasErrors(Parse(source).result.diagnostics));
			for (std::size_t end = 0; end <= source.size(); ++end)
			{
				SCOPED_TRACE(end);
				Parsed parsed = Parse(source.substr(0, end));
				ASSERT_NE(parsed.result.module, nullptr);
				for (const Diagnostic& diagnostic: parsed.result.diagnostics)
				{
					EXPECT_LE(diagnostic.span.begin.offset, diagnostic.span.end.offset);
					EXPECT_LE(diagnostic.span.end.offset, end);
					EXPECT_FALSE(diagnostic.message.empty());
				}
			}
		}
	}

	TEST(RheniumParser, StoresDecodedIntegerMagnitudeAndSuffixBoundaryOnTheAst)
	{
		Parsed parsed = Parse(R"rhn(
u32 suffixed() { return 4_294u32; }
u32 ideal() { return 400; }
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Expr& suffixed =
			*parsed.result.module->declarations[0]->function->body->statements[0]->expression;
		EXPECT_TRUE(suffixed.integer_literal_valid);
		EXPECT_EQ(suffixed.integer_value, 4294u);
		EXPECT_EQ(suffixed.integer_suffix_offset, 5u);
		EXPECT_EQ(suffixed.IntegerSuffix(), "u32");

		const Expr& ideal =
			*parsed.result.module->declarations[1]->function->body->statements[0]->expression;
		EXPECT_TRUE(ideal.integer_literal_valid);
		EXPECT_EQ(ideal.integer_value, 400u);
		EXPECT_EQ(ideal.integer_suffix_offset, ideal.text.size());
		EXPECT_TRUE(ideal.IntegerSuffix().empty());
	}

	TEST(RheniumParser, RecordsExactDeclarationAndBindingNameSpans)
	{
		const std::string source = R"rhn(enum Mode: u8 { first, second }
const Mode default_mode = .first;
Mode select(Mode input) {
    Mode local = input;
    for (Mode item in default_mode) { local = item; }
    return local;
}
)rhn";
		Parsed            parsed = Parse(source);
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const auto& declarations = parsed.result.module->declarations;
		ASSERT_EQ(declarations.size(), 3u);
		EXPECT_EQ(declarations[0]->enumeration->name_span.begin.offset, source.find("Mode"));
		EXPECT_EQ(
			declarations[0]->enumeration->cases[1].name_span.begin.offset,
			source.find("second")
		);
		EXPECT_EQ(declarations[1]->global->name_span.begin.offset, source.find("default_mode"));
		EXPECT_EQ(declarations[2]->function->name_span.begin.offset, source.find("select"));
		EXPECT_EQ(
			declarations[2]->function->parameters[0].name_span.begin.offset,
			source.find("input")
		);
		const Stmt& body = *declarations[2]->function->body;
		EXPECT_EQ(body.statements[0]->name_span.begin.offset, source.find("local"));
		EXPECT_EQ(body.statements[1]->name_span.begin.offset, source.find("item"));
	}

	TEST(RheniumParser, RepresentsEveryStatementForm)
	{
		Parsed parsed = Parse(R"rhn(extern void accept(u8 value);
i32 all(const u8[] input) {
    usize index = 0usize;
    accept(input[index]);
    index += 1usize;
    if (true) { index = 0usize; } else if (false) { index = 1usize; } else { index = 2usize; }
    while (index < input.len) invariant index == 0usize { break; }
    for (u8 byte in input) { if (byte == 0u8) { continue; } }
    goto finish;
finish:
    match (index) { 0usize => { return 0i32; } _ => { return 2i32; } }
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Stmt& body = *parsed.result.module->declarations[1]->function->body;
		ASSERT_EQ(body.statements.size(), 9u);
		const std::vector<Stmt::Kind> expected = {
			Stmt::Kind::Variable,
			Stmt::Kind::Expression,
			Stmt::Kind::Assignment,
			Stmt::Kind::If,
			Stmt::Kind::While,
			Stmt::Kind::RangeFor,
			Stmt::Kind::Goto,
			Stmt::Kind::Label,
			Stmt::Kind::Match,
		};
		for (std::size_t index = 0; index < expected.size(); ++index)
			EXPECT_EQ(body.statements[index]->kind, expected[index]);
		EXPECT_EQ(body.statements[2]->operation, "+=");
		EXPECT_NE(body.statements[3]->else_branch, nullptr);
		EXPECT_EQ(body.statements[3]->else_branch->kind, Stmt::Kind::If);
		EXPECT_FALSE(body.statements[4]->invariants.empty());
		EXPECT_EQ(body.statements[6]->name, "finish");
		EXPECT_EQ(body.statements[7]->name, "finish");
		EXPECT_EQ(body.statements[8]->patterns.size(), 2u);
		EXPECT_EQ(body.statements[8]->patterns[1], nullptr);
	}

	TEST(RheniumParser, DistinguishesRangeAndCStyleForLoopsWithoutBacktrackingTheAst)
	{
		Parsed parsed = Parse(R"rhn(void loops(const u8[] input) {
    for (u8 byte in input) { if (byte == 0u8) { continue; } }
    for (usize index = 0usize; index < input.len; index += 1usize) {
        if (input[index] == 0u8) { break; }
    }
    for (;;) { break; }
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Stmt& body = *parsed.result.module->declarations[0]->function->body;
		ASSERT_EQ(body.statements.size(), 3u);
		EXPECT_EQ(body.statements[0]->kind, Stmt::Kind::RangeFor);
		const Stmt& counted = *body.statements[1];
		ASSERT_EQ(counted.kind, Stmt::Kind::CFor);
		ASSERT_NE(counted.initializer, nullptr);
		EXPECT_EQ(counted.initializer->kind, Stmt::Kind::Variable);
		EXPECT_EQ(counted.initializer->name, "index");
		ASSERT_NE(counted.condition, nullptr);
		EXPECT_EQ(counted.condition->kind, Expr::Kind::Binary);
		EXPECT_EQ(counted.condition->text, "<");
		ASSERT_NE(counted.iteration, nullptr);
		EXPECT_EQ(counted.iteration->kind, Stmt::Kind::Assignment);
		EXPECT_EQ(counted.iteration->operation, "+=");
		const Stmt& infinite = *body.statements[2];
		EXPECT_EQ(infinite.kind, Stmt::Kind::CFor);
		EXPECT_EQ(infinite.initializer, nullptr);
		EXPECT_EQ(infinite.condition, nullptr);
		EXPECT_EQ(infinite.iteration, nullptr);
	}

	TEST(RheniumParser, AppliesTheDocumentedBinaryPrecedence)
	{
		Parsed parsed = Parse("i32 value() { return 1 + 2 * 3 << 1 == 7 && true || false; }");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Expr* expression =
			parsed.result.module->declarations[0]->function->body->statements[0]->expression.get();
		ASSERT_NE(expression, nullptr);
		EXPECT_EQ(expression->text, "||");
		ASSERT_NE(expression->first, nullptr);
		EXPECT_EQ(expression->first->text, "&&");
		ASSERT_NE(expression->first->first, nullptr);
		EXPECT_EQ(expression->first->first->text, "==");
		ASSERT_NE(expression->first->first->first, nullptr);
		EXPECT_EQ(expression->first->first->first->text, "<<");
		ASSERT_NE(expression->first->first->first->first, nullptr);
		EXPECT_EQ(expression->first->first->first->first->text, "+");
		EXPECT_EQ(expression->first->first->first->first->second->text, "*");
	}

	TEST(RheniumParser, ConditionalExpressionsAssociateToTheRight)
	{
		Parsed parsed = Parse("u8 choose(bool a, bool b) { return a ? 1u8 : b ? 2u8 : 3u8; }");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Expr* expression =
			parsed.result.module->declarations[0]->function->body->statements[0]->expression.get();
		ASSERT_EQ(expression->kind, Expr::Kind::Conditional);
		ASSERT_NE(expression->third, nullptr);
		EXPECT_EQ(expression->third->kind, Expr::Kind::Conditional);
	}

	TEST(RheniumParser, PreservesFloatingPointLiteralSpellingInTheOrdinaryExpressionAst)
	{
		Parsed parsed =
			Parse("float64 scale(float64 value) { return value * 1.25e-2float64 + .5; }");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Expr* expression =
			parsed.result.module->declarations[0]->function->body->statements[0]->expression.get();
		ASSERT_EQ(expression->kind, Expr::Kind::Binary);
		ASSERT_EQ(expression->first->kind, Expr::Kind::Binary);
		ASSERT_EQ(expression->first->second->kind, Expr::Kind::Float);
		EXPECT_EQ(expression->first->second->text, "1.25e-2float64");
		ASSERT_EQ(expression->second->kind, Expr::Kind::Float);
		EXPECT_EQ(expression->second->text, ".5");
	}

	TEST(RheniumParser, BuildsPostfixCallIndexMemberAndBitRangeTrees)
	{
		Parsed parsed = Parse(R"rhn(extern u32 source();
u8 value(const u8[] bytes, usize index) {
    source();
    return bytes[index].bits[0usize..8usize];
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Stmt& body = *parsed.result.module->declarations[1]->function->body;
		ASSERT_EQ(body.statements[0]->expression->kind, Expr::Kind::Call);
		const Expr* extraction = body.statements[1]->expression.get();
		ASSERT_EQ(extraction->kind, Expr::Kind::Index);
		ASSERT_EQ(extraction->first->kind, Expr::Kind::Member);
		EXPECT_EQ(extraction->first->text, "bits");
		ASSERT_EQ(extraction->first->first->kind, Expr::Kind::Index);
		ASSERT_EQ(extraction->second->kind, Expr::Kind::Range);
		EXPECT_EQ(extraction->second->text, "..");
	}

	TEST(RheniumParser, PreservesAllFunctionModifiersAndContracts)
	{
		Parsed parsed = Parse(R"rhn(export inline usize bounded(usize value)
requires value > 0usize;
requires value < usize.max
{
    return value;
}
extern void sink(noalias const u8[] input, out usize written);
extern usize constrained(usize value)
requires value > 0usize;
requires value < usize.max;
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_EQ(parsed.result.module->declarations.size(), 3u);
		const FunctionDecl& bounded = *parsed.result.module->declarations[0]->function;
		EXPECT_EQ(bounded.export_linkage, ExportLinkage::C);
		EXPECT_TRUE(bounded.is_inline);
		EXPECT_FALSE(bounded.is_extern);
		EXPECT_EQ(bounded.contracts.size(), 2u);
		const FunctionDecl& sink = *parsed.result.module->declarations[1]->function;
		EXPECT_TRUE(sink.is_extern);
		EXPECT_EQ(sink.body, nullptr);
		EXPECT_TRUE(sink.parameters[0].noalias);
		EXPECT_TRUE(sink.parameters[1].out);
		const FunctionDecl& constrained = *parsed.result.module->declarations[2]->function;
		EXPECT_TRUE(constrained.is_extern);
		EXPECT_EQ(constrained.contracts.size(), 2u);
	}

	TEST(RheniumParser, DistinguishesCAndCxxExportLinkage)
	{
		Parsed parsed = Parse(R"rhn(
export u32 legacy_c(u32 value) { return value; }
export c u32 explicit_c(u32 value) { return value; }
export c++ u32 namespaced_cpp(u32 value) { return value; }
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_EQ(parsed.result.module->declarations.size(), 3u);
		EXPECT_EQ(
			parsed.result.module->declarations[0]->function->export_linkage,
			ExportLinkage::C
		);
		EXPECT_EQ(
			parsed.result.module->declarations[1]->function->export_linkage,
			ExportLinkage::C
		);
		EXPECT_EQ(
			parsed.result.module->declarations[2]->function->export_linkage,
			ExportLinkage::Cxx
		);
	}

	TEST(RheniumParser, DiagnosesIncompleteCxxExportSpelling)
	{
		Parsed parsed = Parse("export c+ u32 broken(u32 value) { return value; }");
		EXPECT_TRUE(HasErrors(parsed.result.diagnostics));
	}

	TEST(RheniumParser, ParsesEveryAugmentedAssignmentOperator)
	{
		const std::vector<std::string> operations = {
			"+=",
			"-=",
			"*=",
			"/=",
			"%=",
			"&=",
			"|=",
			"^=",
			"<<=",
			">>=",
		};
		std::string source = "i32 update() { i32 value = 1i32;";
		for (const std::string& operation: operations)
			source += " value " + operation + " 1i32;";
		source        += " return value; }";
		Parsed parsed  = Parse(source);
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const auto& statements = parsed.result.module->declarations[0]->function->body->statements;
		ASSERT_EQ(statements.size(), operations.size() + 2);
		for (std::size_t index = 0; index < operations.size(); ++index)
		{
			EXPECT_EQ(statements[index + 1]->kind, Stmt::Kind::Assignment);
			EXPECT_EQ(statements[index + 1]->operation, operations[index]);
		}
	}

	TEST(RheniumParser, ParsesLexicalWrappingBlocks)
	{
		Parsed parsed = Parse(R"rhn(u8 increment(u8 input) {
    u8 value = input;
    wrapping {
        value += 1u8;
    }
    return value;
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Stmt& body = *parsed.result.module->declarations[0]->function->body;
		ASSERT_EQ(body.statements.size(), 3u);
		ASSERT_EQ(body.statements[1]->kind, Stmt::Kind::Wrapping);
		ASSERT_NE(body.statements[1]->then_branch, nullptr);
		ASSERT_EQ(body.statements[1]->then_branch->kind, Stmt::Kind::Block);
		ASSERT_EQ(body.statements[1]->then_branch->statements.size(), 1u);
		EXPECT_EQ(body.statements[1]->then_branch->statements[0]->kind, Stmt::Kind::Assignment);
	}

	TEST(RheniumParser, RejectsWildcardArmsThatAreNotLast)
	{
		Parsed parsed = Parse(R"rhn(i32 classify(u8 value) {
    match value {
        _ => { return 0i32; }
        1u8 => { return 1i32; }
    }
}
)rhn");
		ASSERT_TRUE(HasErrors(parsed.result.diagnostics));
		EXPECT_NE(parsed.result.diagnostics.front().message.find("wildcard"), std::string::npos);
	}

	TEST(RheniumParser, RecoversAtTheNextTopLevelDeclaration)
	{
		Parsed parsed = Parse(R"rhn(@@@
i32 good() { return 0i32; }
)rhn");
		ASSERT_TRUE(HasErrors(parsed.result.diagnostics));
		ASSERT_NE(parsed.result.module, nullptr);
		ASSERT_EQ(parsed.result.module->declarations.size(), 1u);
		EXPECT_EQ(parsed.result.module->declarations[0]->function->name, "good");
	}

	TEST(RheniumParser, ReportsOversizedArrayLengthsWithoutThrowing)
	{
		Parsed parsed =
			Parse("extern void use(u8[999999999999999999999999999999999999999999] value);");
		ASSERT_TRUE(HasErrors(parsed.result.diagnostics));
		EXPECT_NE(
			parsed.result.diagnostics.front().message.find("array length"),
			std::string::npos
		);
		EXPECT_NE(parsed.result.diagnostics.front().detail.find("64-bit"), std::string::npos);
	}

	TEST(RheniumParser, DecodesFixedArrayLengthsWithTheSharedLiteralRules)
	{
		Parsed parsed = Parse(R"rhn(
void arrays() {
    u8[0x10] hexadecimal;
    u8[0b100] binary;
    u8[1_024] separated;
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const auto& statements = parsed.result.module->declarations[0]->function->body->statements;
		ASSERT_EQ(statements.size(), 3u);
		EXPECT_EQ(statements[0]->type.array_length, 16u);
		EXPECT_EQ(statements[1]->type.array_length, 4u);
		EXPECT_EQ(statements[2]->type.array_length, 1024u);
	}

	TEST(RheniumParser, KeepsRuntimeArrayExtentAsAnAstExpression)
	{
		Parsed parsed = Parse(R"rhn(
u32 allocate(u32 count) {
    u32[count + 1u32] values;
    return values.len == usize(count + 1u32) ? count : 0u32;
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Stmt& declaration =
			*parsed.result.module->declarations[0]->function->body->statements[0];
		ASSERT_EQ(declaration.kind, Stmt::Kind::Variable);
		ASSERT_NE(declaration.array_extent, nullptr);
		EXPECT_EQ(declaration.array_extent->kind, Expr::Kind::Binary);
		EXPECT_EQ(declaration.array_extent->text, "+");
		ASSERT_NE(declaration.array_extent->first, nullptr);
		EXPECT_EQ(declaration.array_extent->first->text, "count");
		ASSERT_EQ(declaration.type.kind, TypeSyntax::Kind::Array);
		ASSERT_NE(declaration.type.element, nullptr);
		EXPECT_EQ(declaration.type.element->name, "u32");
	}

	TEST(RheniumParser, RestrictsRuntimeExtentsToTheOutermostLocalArrayDimension)
	{
		// Parameter array lengths accept constant expressions in the AST; non-constant
		// expressions are diagnosed during semantic analysis rather than parsing.
		Parsed parameter = Parse("extern void ok_ast(u32[N] values);");
		ASSERT_FALSE(HasErrors(parameter.result.diagnostics));
		ASSERT_EQ(parameter.result.module->declarations.size(), 1u);
		const TypeSyntax& param_type =
			parameter.result.module->declarations[0]->function->parameters[0].type;
		EXPECT_EQ(param_type.kind, TypeSyntax::Kind::Array);
		ASSERT_NE(param_type.array_length_expr, nullptr);
		EXPECT_EQ(param_type.array_length_expr->text, "N");

		Parsed inner = Parse(R"rhn(
void inner_expr(u32 count) {
    u32[count][4] values;
}
)rhn");
		ASSERT_FALSE(HasErrors(inner.result.diagnostics));
		const Stmt& inner_decl =
			*inner.result.module->declarations[0]->function->body->statements[0];
		EXPECT_EQ(inner_decl.array_extent, nullptr);
		ASSERT_EQ(inner_decl.type.kind, TypeSyntax::Kind::Array);
		ASSERT_NE(inner_decl.type.element, nullptr);
		EXPECT_EQ(inner_decl.type.element->kind, TypeSyntax::Kind::Array);
		ASSERT_NE(inner_decl.type.element->array_length_expr, nullptr);
		EXPECT_EQ(inner_decl.type.element->array_length_expr->text, "count");
	}

	TEST(RheniumParser, PlacesBitwiseOperatorsAboveComparisons)
	{
		Parsed parsed = Parse("bool test(u32 a, u32 b) { return a & 0x0f == 0 && a | b != 0; }");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const Expr* expr =
			parsed.result.module->declarations[0]->function->body->statements[0]->expression.get();
		ASSERT_NE(expr, nullptr);
		EXPECT_EQ(expr->text, "&&");
		ASSERT_NE(expr->first, nullptr);
		EXPECT_EQ(expr->first->text, "==");
		ASSERT_NE(expr->first->first, nullptr);
		EXPECT_EQ(expr->first->first->text, "&");
		ASSERT_NE(expr->second, nullptr);
		EXPECT_EQ(expr->second->text, "!=");
		ASSERT_NE(expr->second->first, nullptr);
		EXPECT_EQ(expr->second->first->text, "|");
	}

	TEST(RheniumParser, ParsesBareDeclarationsStatementIncrementDecrementAndSizeofAlignof)
	{
		Parsed parsed = Parse(R"rhn(
usize demo(usize n) {
    u32 x = 0;
    const u32 limit = 10;
    u32[4] fixed;
    u8* ptr;
    for (usize i = 0; i < n; i++) {
        x++;
        x--;
    }
    return sizeof(u32[4]) + alignof(const u8[]);
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		const auto& statements = parsed.result.module->declarations[0]->function->body->statements;
		ASSERT_EQ(statements.size(), 6u);
		EXPECT_EQ(statements[0]->kind, Stmt::Kind::Variable);
		EXPECT_FALSE(statements[0]->is_const);
		EXPECT_EQ(statements[1]->kind, Stmt::Kind::Variable);
		EXPECT_TRUE(statements[1]->is_const);
		EXPECT_EQ(statements[2]->kind, Stmt::Kind::Variable);
		EXPECT_EQ(statements[3]->kind, Stmt::Kind::Variable);
		EXPECT_EQ(statements[3]->type.kind, TypeSyntax::Kind::Pointer);
		ASSERT_EQ(statements[4]->kind, Stmt::Kind::CFor);
		ASSERT_NE(statements[4]->iteration, nullptr);
		EXPECT_EQ(statements[4]->iteration->kind, Stmt::Kind::Assignment);
		EXPECT_EQ(statements[4]->iteration->operation, "++");

		const Expr* ret = statements[5]->expression.get();
		ASSERT_NE(ret, nullptr);
		ASSERT_EQ(ret->kind, Expr::Kind::Binary);
		EXPECT_EQ(ret->first->kind, Expr::Kind::Sizeof);
		EXPECT_EQ(ret->second->kind, Expr::Kind::Alignof);

		Parsed prefix_inc = Parse("void bad(u32 x) { ++x; }");
		EXPECT_TRUE(HasErrors(prefix_inc.result.diagnostics));

		Parsed subexpr_inc = Parse("u32 bad(u32 x) { return x++; }");
		EXPECT_TRUE(HasErrors(subexpr_inc.result.diagnostics));
	}

	TEST(RheniumParser, ParsesStructsCompoundLiteralsAndDisambiguatesControlFlowBraces)
	{
		Parsed parsed = Parse(R"rhn(
struct Date {
    const u16 year;
    u8 month;
    u8 day;
    invariant month >= 1 && month <= 12;
    invariant day >= 1 && day <= 31;
};

Date make_date(bool flag)
requires flag
{
    Date d = { .year = 2026, .month = 5, .day = 15 };
    u8[3] arr = u8[3]{ 1, 2, 3 };
    if flag {
        return Date{ .year = 2026, .month = 6, .day = 1 };
    }
    while flag {
        break;
    }
    return { 2026, 1, 1 };
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_EQ(parsed.result.module->declarations.size(), 2u);
		const Decl& first = *parsed.result.module->declarations[0];
		ASSERT_EQ(first.kind, Decl::Kind::Struct);
		ASSERT_NE(first.structure, nullptr);
		EXPECT_EQ(first.structure->name, "Date");
		ASSERT_EQ(first.structure->fields.size(), 3u);
		EXPECT_TRUE(first.structure->fields[0].is_const);
		EXPECT_FALSE(first.structure->fields[1].is_const);
		ASSERT_EQ(first.structure->invariants.size(), 2u);

		const auto& stmts = parsed.result.module->declarations[1]->function->body->statements;
		ASSERT_EQ(stmts.size(), 5u);
		ASSERT_EQ(stmts[0]->expression->kind, Expr::Kind::CompoundLiteral);
		EXPECT_EQ(stmts[0]->expression->type_operand, nullptr);
		EXPECT_EQ(stmts[0]->expression->initializers.size(), 3u);
		EXPECT_EQ(stmts[0]->expression->initializers[0].field_name, "year");
		ASSERT_EQ(stmts[1]->expression->kind, Expr::Kind::CompoundLiteral);
		ASSERT_NE(stmts[1]->expression->type_operand, nullptr);
		EXPECT_EQ(stmts[1]->expression->type_operand->kind, TypeSyntax::Kind::Array);
		EXPECT_EQ(stmts[2]->kind, Stmt::Kind::If);
		EXPECT_EQ(stmts[2]->condition->kind, Expr::Kind::Name);
		EXPECT_EQ(stmts[3]->kind, Stmt::Kind::While);
		EXPECT_EQ(stmts[3]->condition->kind, Expr::Kind::Name);
	}

	TEST(RheniumParser, ParsesTaggedUnionsConstructorsAndPayloadMatchArms)
	{
		Parsed parsed = Parse(R"rhn(
union ParseResult {
    void empty;
    u32 ok;
    u8 err;
};

u32 unpack(ParseResult res) {
    ParseResult a = .empty;
    ParseResult b = ParseResult.ok(42);
    ParseResult c = { .err = 7 };
    match res {
        .empty => { return 0; }
        .ok(v) => { return v; }
        ParseResult.err(_) => { return 1; }
    }
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_EQ(parsed.result.module->declarations.size(), 2u);
		const Decl& first = *parsed.result.module->declarations[0];
		ASSERT_EQ(first.kind, Decl::Kind::Union);
		ASSERT_NE(first.tagged_union, nullptr);
		EXPECT_EQ(first.tagged_union->name, "ParseResult");
		ASSERT_EQ(first.tagged_union->variants.size(), 3u);
		EXPECT_EQ(first.tagged_union->variants[0].type.name, "void");
		EXPECT_EQ(first.tagged_union->variants[0].name, "empty");
	}

	TEST(RheniumParser, ParsesImportsPubVisibilityAndQualifiedTypes)
	{
		Parsed parsed = Parse(R"rhn(
module app.main;

import math.bounds;
import core.util as u;

pub enum Flag: u8 { off = 0, on = 1, };
pub struct Pair { bounds.Span span; u.Item item; };
pub consume struct Handle { u32 fd; };
pub union Outcome { void empty; bounds.Span ok; };
pub const u32 k_ver = 1;
pub spec u32 id(u32 x) { return x; }
pub lemma id_ok(u32 x) ensures id(x) == x {}

pub bounds.Span make(u.Item item) {
    bounds.Span s = bounds.Span { .lo = 0, .hi = 1 };
    return s;
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics));
		ASSERT_EQ(parsed.result.module->name, "app.main");
		ASSERT_EQ(parsed.result.module->imports.size(), 2u);
		EXPECT_EQ(parsed.result.module->imports[0].module_name, "math.bounds");
		EXPECT_EQ(parsed.result.module->imports[0].alias, "bounds");
		EXPECT_FALSE(parsed.result.module->imports[0].has_explicit_alias);
		EXPECT_EQ(parsed.result.module->imports[1].module_name, "core.util");
		EXPECT_EQ(parsed.result.module->imports[1].alias, "u");
		EXPECT_TRUE(parsed.result.module->imports[1].has_explicit_alias);

		ASSERT_EQ(parsed.result.module->declarations.size(), 8u);
		EXPECT_TRUE(parsed.result.module->declarations[0]->enumeration->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[1]->structure->is_pub);
		EXPECT_EQ(parsed.result.module->declarations[1]->structure->fields[0].type.name, "bounds.Span");
		EXPECT_TRUE(parsed.result.module->declarations[2]->structure->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[2]->structure->is_consume);
		EXPECT_TRUE(parsed.result.module->declarations[3]->tagged_union->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[4]->global->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[5]->function->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[6]->function->is_pub);
		EXPECT_TRUE(parsed.result.module->declarations[7]->function->is_pub);
		EXPECT_EQ(parsed.result.module->declarations[7]->function->return_type.name, "bounds.Span");

		Parsed late_import = Parse(R"rhn(
u32 f() { return 0; }
import math.bounds;
)rhn");
		EXPECT_TRUE(HasErrors(late_import.result.diagnostics));

		Parsed dup_pub = Parse("pub pub u32 f() { return 0; }\n");
		EXPECT_TRUE(HasErrors(dup_pub.result.diagnostics));
	}

	TEST(RheniumParser, ParsesPass9TargetFeatureSecretAndSimdSyntax)
	{
		Parsed parsed = Parse(R"rhn(
module pass9.syntax;

pub target_feature("avx2,pclmul") secret u32x8 fast_mix(
    const secret u8[] key,
    secret const u32[] extra,
    out secret u32x4 state
) {
    const secret u32x8 a = u32x8(1);
    secret u32x8 b = u32x8{ 1, 2, 3, 4, 5, 6, 7, 8 };
    secret const u64 k = 0;
    _ = key.len + extra.len + state.lanes + k;
    return a ^ b;
}
)rhn");
		ASSERT_FALSE(HasErrors(parsed.result.diagnostics)) << parsed.result.diagnostics.front().message;
		ASSERT_EQ(parsed.result.module->declarations.size(), 1u);
		const FunctionDecl& fn = *parsed.result.module->declarations[0]->function;
		EXPECT_TRUE(fn.is_pub);
		ASSERT_EQ(fn.target_features.size(), 2u);
		EXPECT_EQ(fn.target_features[0], "avx2");
		EXPECT_EQ(fn.target_features[1], "pclmul");
		EXPECT_TRUE(fn.return_type.is_secret);
		EXPECT_EQ(fn.return_type.name, "u32x8");
		ASSERT_EQ(fn.parameters.size(), 3u);
		EXPECT_TRUE(fn.parameters[0].type.is_const);
		ASSERT_NE(fn.parameters[0].type.element, nullptr);
		EXPECT_TRUE(fn.parameters[0].type.element->is_secret);
		EXPECT_TRUE(fn.parameters[1].type.is_const);
		EXPECT_TRUE(fn.parameters[1].type.element->is_secret);
		EXPECT_TRUE(fn.parameters[2].out);
		EXPECT_TRUE(fn.parameters[2].type.is_secret);

		Parsed bad_tf = Parse("target_feature(\"\") u32 f() { return 0; }\n");
		EXPECT_TRUE(HasErrors(bad_tf.result.diagnostics));

		Parsed tf_on_struct = Parse("target_feature(\"avx2\") struct S { u32 x; }\n");
		EXPECT_TRUE(HasErrors(tf_on_struct.result.diagnostics));
	}

	TEST(RheniumParser, Pass11ConditionsClausesEmptyDeclsAndTargetFeatureEscapes)
	{
		// Parenthesized subexpression leading a condition must not drop the trailing `&& b`.
		{
			Parsed ok_cond = Parse(R"rhn(
void f(bool a, bool b) {
    if (a) && b {}
    while (a) && b { break; }
    match (a) && b { _ => {} }
}
)rhn");
			EXPECT_FALSE(HasErrors(ok_cond.result.diagnostics));
		}

		// Empty `reads;` / `modifies;` clauses may precede `stack_limit`.
		{
			Parsed ok_clauses = Parse(R"rhn(
void f() reads; stack_limit 64 {}
void g() modifies; stack_limit 64 {}
)rhn");
			EXPECT_FALSE(HasErrors(ok_clauses.result.diagnostics));
		}

		// Empty `enum` and empty `match` are rejected cleanly.
		{
			Parsed bad_enum  = Parse("enum E {}\n");
			Parsed bad_match = Parse("void f() { match true {} }\n");
			EXPECT_TRUE(HasErrors(bad_enum.result.diagnostics));
			EXPECT_TRUE(HasErrors(bad_match.result.diagnostics));
		}

		// Invalid escape inside `target_feature("...")` is rejected by parser.
		{
			Parsed bad_tf = Parse("target_feature(\"a\\q\") u32 f() { return 1; }\n");
			EXPECT_TRUE(HasErrors(bad_tf.result.diagnostics));
		}
	}

	TEST(RheniumParser, TerminatesCleanlyOnMalformedLutStructUnionAndMatch)
	{
		// Using keyword `lut` as an identifier must emit diagnostics and terminate (never hang).
		{
			Parsed bad_lut = Parse("u8 f(const u8[64] lut, u6 idx) { return lut[usize(idx)]; }\n");
			EXPECT_TRUE(HasErrors(bad_lut.result.diagnostics));
		}
		{
			Parsed bad_lut_body = Parse("u8 f() { return lut(default = 0) { @@@ }; }\n");
			EXPECT_TRUE(HasErrors(bad_lut_body.result.diagnostics));
		}
		{
			Parsed bad_struct = Parse("struct S { @@@ }\n");
			EXPECT_TRUE(HasErrors(bad_struct.result.diagnostics));
		}
		{
			Parsed bad_union = Parse("union U { @@@ }\n");
			EXPECT_TRUE(HasErrors(bad_union.result.diagnostics));
		}
		{
			Parsed bad_match = Parse("void f(u8 x) { match x { @@@ } }\n");
			EXPECT_TRUE(HasErrors(bad_match.result.diagnostics));
		}
	}

	TEST(RheniumParser, ParsesContextualNoinlineColdAndNounrollWithoutKeywordCollisions)
	{
		// 1. Contextual `noinline`, `cold`, and `nounroll` parse cleanly onto AST flags.
		{
			Parsed ok = Parse(R"rhn(
noinline u32 engine_a(u32 n) {
    u32 s = 0;
    nounroll while (s < n) {
        s += 1;
    }
    return s;
}

cold u32 slow_err(const u8[] xs) {
    u32 acc = 0;
    nounroll for (u8 b in xs) {
        acc += u32(b);
    }
    nounroll for (usize i = 0; i < xs.len; i += 1) {
        acc += u32(xs[i]);
    }
    return acc;
}

pub cold noinline u32 combined_mod(u32 x) { return x; }
)rhn");
			ASSERT_FALSE(HasErrors(ok.result.diagnostics));
			ASSERT_EQ(ok.result.module->declarations.size(), 3u);
			const auto& f0 = *ok.result.module->declarations[0]->function;
			EXPECT_TRUE(f0.is_noinline);
			EXPECT_FALSE(f0.is_cold);
			ASSERT_EQ(f0.body->statements.size(), 3u);
			EXPECT_TRUE(f0.body->statements[1]->no_unroll);

			const auto& f1 = *ok.result.module->declarations[1]->function;
			EXPECT_FALSE(f1.is_noinline);
			EXPECT_TRUE(f1.is_cold);
			ASSERT_EQ(f1.body->statements.size(), 4u);
			EXPECT_TRUE(f1.body->statements[1]->no_unroll);
			EXPECT_TRUE(f1.body->statements[2]->no_unroll);

			const auto& f2 = *ok.result.module->declarations[2]->function;
			EXPECT_TRUE(f2.is_pub);
			EXPECT_TRUE(f2.is_cold);
			EXPECT_TRUE(f2.is_noinline);
		}

		// 2. Contextual modifiers NEVER break existing identifiers named `cold`, `noinline`,
		//    or `nounroll` (types, return types, variables, or function calls).
		{
			Parsed compat = Parse(R"rhn(
struct cold { u32 v; }
struct noinline { u32 v; }

cold make_cold(u32 x) { return cold { .v = x }; }
noinline make_noinline(u32 x) { return noinline { .v = x }; }
u32 nounroll(u32 x) { return x; }
u32 use_names(u32 x) {
    u32 cold = x;
    u32 noinline = cold + 1;
    return nounroll(noinline);
}
)rhn");
			EXPECT_FALSE(HasErrors(compat.result.diagnostics));
		}

		// 3. Invalid modifier combinations are rejected cleanly.
		for (const char* bad: {
				 "inline noinline u32 f() { return 1; }\n",
				 "inline cold u32 f() { return 1; }\n",
				 "noinline noinline u32 f() { return 1; }\n",
				 "cold cold u32 f() { return 1; }\n",
				 "cold struct S { u32 x; }\n",
				 "noinline enum E { A }\n",
				 "cold lemma l() {}\n",
				 "noinline spec u32 s() { return 1; }\n",
			 })
		{
			Parsed p = Parse(bad);
			EXPECT_TRUE(HasErrors(p.result.diagnostics)) << bad;
		}
	}
}  // namespace
