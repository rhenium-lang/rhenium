#include "Formatter.h"
#include "Lexer.h"
#include "Parser.h"

#include <gtest/gtest.h>

#include <string>

namespace
{
	using namespace Rhenium::Native;

	TEST(NativeFormatter, IsParseStableIdempotentAndPreservesComments)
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

	TEST(NativeFormatter, PreservesPostfixTypeCompositionWithoutCDeclaratorSpacing)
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

	TEST(NativeFormatter, FormatsLookupTablesAndMatchArmsIdempotently)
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
}  // namespace
