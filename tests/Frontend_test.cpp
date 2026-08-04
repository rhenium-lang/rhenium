#include "Lexer.h"
#include "Parser.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium::Native;

	TEST(NativeFrontend, ParsesCStyleFunctionsContractsAndControlFlow)
	{
		const std::string source = R"rhn(
module tests.frontend;

inline usize bounded_add(usize left, usize right)
requires left <= usize.max - right
{
    return left + right;
}

export i32 main() {
    var usize value = 1usize;
    value += 2usize;
    guard (value == 3usize) else {
        return 1i32;
    }
    return 0i32;
}
)rhn";

		TokenBuffer tokens = Lexer(source).Lex();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_NE(parsed.module, nullptr);
		EXPECT_EQ(parsed.module->name, "tests.frontend");
		ASSERT_EQ(parsed.module->declarations.size(), 2u);
		EXPECT_EQ(parsed.module->declarations[0]->function->name, "bounded_add");
		EXPECT_EQ(parsed.module->declarations[0]->function->contracts.size(), 1u);
		EXPECT_EQ(parsed.module->declarations[1]->function->name, "main");
	}

	TEST(NativeFrontend, ParsesStoneOrderDuringMigration)
	{
		const std::string source = R"rhn(
fn encoded_len(n: usize) -> usize
requires n <= 1024usize
{
    return ((n + 2usize) / 3usize) * 4usize;
}
)rhn";

		TokenBuffer tokens = Lexer(source).Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		EXPECT_FALSE(HasErrors(tokens.diagnostics));
		EXPECT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_EQ(parsed.module->declarations.size(), 1u);
		EXPECT_EQ(parsed.module->declarations[0]->function->return_type.name, "usize");
	}

	TEST(NativeFrontend, RetainsTriviaAndParsesExplicitMemoryTypes)
	{
		const std::string source = R"rhn(
// Views are pointer/length pairs.
extern void consume(noalias const u8[] source, out usize written);

const u8[4] magic = b"TN\0\1";
)rhn";

		TokenBuffer tokens = Lexer(source).Lex();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(tokens.tokens.empty());
		EXPECT_NE(tokens.tokens.front().leading_trivia.find("Views"), std::string::npos);

		ParseResult parsed = Parser(tokens).ParseModule();
		EXPECT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_EQ(parsed.module->declarations.size(), 2u);
		const Parameter& source_parameter = parsed.module->declarations[0]->function->parameters[0];
		EXPECT_TRUE(source_parameter.noalias);
		EXPECT_EQ(source_parameter.type.kind, TypeSyntax::Kind::Slice);
		EXPECT_TRUE(source_parameter.type.is_const);
	}

	TEST(NativeFrontend, PostfixTypesComposeLeftToRightWithoutCDeclarators)
	{
		const std::string source = R"rhn(
extern void shapes(
    u8 byte,
    u8[64] bytes,
    u8[] slice,
    u8* pointer,
    u8*[64] pointer_array,
    u8[64]* array_pointer,
    u8[4][64] rows
);
)rhn";

		TokenBuffer tokens = Lexer(source).Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_EQ(parsed.module->declarations.size(), 1u);
		const auto& parameters = parsed.module->declarations.front()->function->parameters;
		ASSERT_EQ(parameters.size(), 7u);
		EXPECT_EQ(parameters[1].type.kind, TypeSyntax::Kind::Array);
		EXPECT_EQ(parameters[1].type.array_length, 64u);
		EXPECT_EQ(parameters[2].type.kind, TypeSyntax::Kind::Slice);
		EXPECT_EQ(parameters[3].type.kind, TypeSyntax::Kind::Pointer);
		EXPECT_EQ(parameters[4].type.kind, TypeSyntax::Kind::Array);
		ASSERT_NE(parameters[4].type.element, nullptr);
		EXPECT_EQ(parameters[4].type.element->kind, TypeSyntax::Kind::Pointer);
		EXPECT_EQ(parameters[5].type.kind, TypeSyntax::Kind::Pointer);
		ASSERT_NE(parameters[5].type.element, nullptr);
		EXPECT_EQ(parameters[5].type.element->kind, TypeSyntax::Kind::Array);
		EXPECT_EQ(parameters[6].type.kind, TypeSyntax::Kind::Array);
		EXPECT_EQ(parameters[6].type.array_length, 64u);
		ASSERT_NE(parameters[6].type.element, nullptr);
		EXPECT_EQ(parameters[6].type.element->array_length, 4u);
	}

	TEST(NativeFrontend, DistinguishesConstPointerResultFromGlobalConst)
	{
		TokenBuffer tokens = Lexer(R"rhn(
extern const u8* bytes();
const u8[2] marker = b"TN";
)rhn")
		                         .Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		ASSERT_EQ(parsed.module->declarations.size(), 2u);
		ASSERT_NE(parsed.module->declarations[0]->function, nullptr);
		EXPECT_EQ(
			parsed.module->declarations[0]->function->return_type.kind,
			TypeSyntax::Kind::Pointer
		);
		EXPECT_TRUE(parsed.module->declarations[0]->function->return_type.is_const);
		ASSERT_NE(parsed.module->declarations[1]->global, nullptr);
	}
}  // namespace
