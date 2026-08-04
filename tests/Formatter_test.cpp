#include "Formatter.h"
#include "Lexer.h"
#include "Parser.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium::Native;

	TEST(RheniumFormatter, IsParseStableIdempotentAndPreservesComments)
	{
		const std::string source = R"rhn(module formatting.test; // module comment
i32 main(){var i32 x=1i32;x+=2i32; // keep this
if(x==3i32){return 0i32;}else{return -1i32;}})rhn";
		TokenBuffer       tokens = Lexer(source).Lex();
		ParseResult       parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(tokens, *parsed.module);
		EXPECT_NE(formatted.find("// module comment"), std::string::npos);
		EXPECT_NE(formatted.find("// keep this"), std::string::npos);
		EXPECT_NE(formatted.find("x += 2i32;"), std::string::npos);

		TokenBuffer second_tokens = Lexer(formatted).Lex();
		ParseResult second_parsed = Parser(second_tokens).ParseModule();
		ASSERT_FALSE(HasErrors(second_tokens.diagnostics));
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(second_tokens, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, PreservesPostfixTypeCompositionWithoutCDeclaratorSpacing)
	{
		TokenBuffer tokens = Lexer(R"rhn(
extern void use(noalias const u8[]bytes,u8*pointer,u8*[64]table,u8[64]*block);
)rhn")
		                         .Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(tokens, *parsed.module);
		EXPECT_NE(formatted.find("const u8[] bytes"), std::string::npos);
		EXPECT_NE(formatted.find("u8* pointer"), std::string::npos);
		EXPECT_NE(formatted.find("u8*[64] table"), std::string::npos);
		EXPECT_NE(formatted.find("u8[64]* block"), std::string::npos);
		TokenBuffer second_tokens = Lexer(formatted).Lex();
		ParseResult second_parsed = Parser(second_tokens).ParseModule();
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(second_tokens, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, FormatsLookupTablesAndMatchArmsIdempotently)
	{
		TokenBuffer tokens = Lexer(R"rhn(
const u8[4]map=lut(default=9u8){0usize..=1usize=>2u8..=3u8;};
i32 main(){match(map[0usize]){2u8=>{return 0i32;}_=>{return 1i32;}}}
)rhn")
		                         .Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(tokens.diagnostics));
		ASSERT_FALSE(HasErrors(parsed.diagnostics));

		const std::string formatted = Formatter().Format(tokens, *parsed.module);
		EXPECT_NE(formatted.find("lut(default = 9u8)"), std::string::npos);
		EXPECT_NE(formatted.find("0usize ..= 1usize => 2u8 ..= 3u8;"), std::string::npos);
		EXPECT_NE(formatted.find("match (map[0usize])"), std::string::npos);
		TokenBuffer second_tokens = Lexer(formatted).Lex();
		ParseResult second_parsed = Parser(second_tokens).ParseModule();
		ASSERT_FALSE(HasErrors(second_tokens.diagnostics));
		ASSERT_FALSE(HasErrors(second_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(second_tokens, *second_parsed.module), formatted);
	}

	TEST(RheniumFormatter, WrapsLongParameterAndArgumentListsAtTheRequestedWidth)
	{
		const std::string source =
			R"rhn(extern i32 combine(i32 first_value,i32 second_value,i32 third_value,i32 fourth_value);
i32 main(){return combine(1i32,2i32,3i32,4i32);}
)rhn";
		TokenBuffer tokens = Lexer(source).Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string narrow = Formatter().Format(tokens, *parsed.module, 32);
		EXPECT_NE(narrow.find("combine(\n    i32 first_value,"), std::string::npos);
		EXPECT_NE(narrow.find("return combine(\n        1i32,"), std::string::npos);
		EXPECT_NE(narrow.find("\n    );"), std::string::npos);

		TokenBuffer narrow_tokens = Lexer(narrow).Lex();
		ParseResult narrow_parsed = Parser(narrow_tokens).ParseModule();
		ASSERT_FALSE(HasErrors(narrow_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(narrow_tokens, *narrow_parsed.module, 32), narrow);

		const std::string wide = Formatter().Format(tokens, *parsed.module, 240);
		EXPECT_NE(wide.find("combine(i32 first_value, i32 second_value"), std::string::npos);
	}

	TEST(RheniumFormatter, FormatsUnaryBinaryConditionalAndAssignmentOperatorsUnambiguously)
	{
		TokenBuffer tokens =
			Lexer(
				R"rhn(i32 calculate(i32 value){var i32 result=-value;result<<=1u8;result=(result>0i32)?~result:+result;return result;})rhn"
			)
				.Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(tokens, *parsed.module);
		EXPECT_NE(formatted.find("result = -value;"), std::string::npos);
		EXPECT_NE(formatted.find("result <<= 1u8;"), std::string::npos);
		EXPECT_NE(formatted.find("(result > 0i32) ? ~result : +result"), std::string::npos);
	}

	TEST(RheniumFormatter, RetainsLineAndBlockCommentsAtStableIndentation)
	{
		TokenBuffer tokens = Lexer(R"rhn(/* module */
i32 main(){/* body */var i32 value=0i32;// inline
// standalone
return value;}
)rhn")
		                         .Lex();
		ParseResult parsed = Parser(tokens).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		const std::string formatted = Formatter().Format(tokens, *parsed.module);
		EXPECT_NE(formatted.find("/* module */\n"), std::string::npos);
		EXPECT_NE(formatted.find("    /* body */\n"), std::string::npos);
		EXPECT_NE(formatted.find("// inline\n"), std::string::npos);
		EXPECT_NE(formatted.find("    // standalone\n"), std::string::npos);
		TokenBuffer again_tokens = Lexer(formatted).Lex();
		ParseResult again_parsed = Parser(again_tokens).ParseModule();
		ASSERT_FALSE(HasErrors(again_parsed.diagnostics));
		EXPECT_EQ(Formatter().Format(again_tokens, *again_parsed.module), formatted);
	}
}  // namespace
