#include "Lexer.h"

#include <gtest/gtest.h>

#include <array>
#include <string>
#include <utility>
#include <vector>

namespace
{
	using namespace Rhenium::Native;

	std::vector<TokenKind> Kinds(const TokenBuffer& buffer)
	{
		std::vector<TokenKind> result;
		for (const Token& token: buffer.tokens)
			result.push_back(token.kind);
		return result;
	}

	TEST(RheniumLexer, RecognizesEveryKeywordWithoutPrefixGuessing)
	{
		const std::array<std::pair<const char*, TokenKind>, 27> keywords = {
			{
             {"module", TokenKind::KwModule},
             {"export", TokenKind::KwExport},
             {"inline", TokenKind::KwInline},
             {"extern", TokenKind::KwExtern},
             {"enum", TokenKind::KwEnum},
             {"const", TokenKind::KwConst},
             {"var", TokenKind::KwVar},
             {"noalias", TokenKind::KwNoAlias},
             {"out", TokenKind::KwOut},
             {"requires", TokenKind::KwRequires},
             {"invariant", TokenKind::KwInvariant},
             {"if", TokenKind::KwIf},
             {"else", TokenKind::KwElse},
             {"while", TokenKind::KwWhile},
             {"for", TokenKind::KwFor},
             {"in", TokenKind::KwIn},
             {"return", TokenKind::KwReturn},
             {"break", TokenKind::KwBreak},
             {"continue", TokenKind::KwContinue},
             {"guard", TokenKind::KwGuard},
             {"match", TokenKind::KwMatch},
             {"lut", TokenKind::KwLut},
             {"default", TokenKind::KwDefault},
             {"true", TokenKind::KwTrue},
             {"false", TokenKind::KwFalse},
             {"module_name", TokenKind::Identifier},
             {"requires_more", TokenKind::Identifier},
			 }
		};
		std::string source;
		for (const auto& keyword: keywords)
			source += std::string(keyword.first) + ' ';
		const TokenBuffer buffer = Lexer(source).Lex();
		ASSERT_FALSE(HasErrors(buffer.diagnostics));
		ASSERT_EQ(buffer.tokens.size(), keywords.size() + 1);
		for (std::size_t index = 0; index < keywords.size(); ++index)
		{
			EXPECT_EQ(buffer.tokens[index].text, keywords[index].first);
			EXPECT_EQ(buffer.tokens[index].kind, keywords[index].second);
		}
		EXPECT_EQ(buffer.tokens.back().kind, TokenKind::End);
	}

	TEST(RheniumLexer, UsesLongestMatchForEveryOperator)
	{
		const std::string            source   = R"rhn(( ) { } [ ] , ; : . ?
+ - * / % & | ^ ~ ! = < >
+= -= *= /= %= &= |= ^= <<= >>= == != <= >= && || << >> => .. ..=
)rhn";
		const std::vector<TokenKind> expected = {
			TokenKind::LeftParen,      TokenKind::RightParen,
			TokenKind::LeftBrace,      TokenKind::RightBrace,
			TokenKind::LeftBracket,    TokenKind::RightBracket,
			TokenKind::Comma,          TokenKind::Semicolon,
			TokenKind::Colon,          TokenKind::Dot,
			TokenKind::Question,       TokenKind::Plus,
			TokenKind::Minus,          TokenKind::Star,
			TokenKind::Slash,          TokenKind::Percent,
			TokenKind::Ampersand,      TokenKind::Pipe,
			TokenKind::Caret,          TokenKind::Tilde,
			TokenKind::Bang,           TokenKind::Equal,
			TokenKind::Less,           TokenKind::Greater,
			TokenKind::PlusEqual,      TokenKind::MinusEqual,
			TokenKind::StarEqual,      TokenKind::SlashEqual,
			TokenKind::PercentEqual,   TokenKind::AmpersandEqual,
			TokenKind::PipeEqual,      TokenKind::CaretEqual,
			TokenKind::ShiftLeftEqual, TokenKind::ShiftRightEqual,
			TokenKind::EqualEqual,     TokenKind::BangEqual,
			TokenKind::LessEqual,      TokenKind::GreaterEqual,
			TokenKind::AndAnd,         TokenKind::OrOr,
			TokenKind::ShiftLeft,      TokenKind::ShiftRight,
			TokenKind::FatArrow,       TokenKind::DotDot,
			TokenKind::DotDotEqual,    TokenKind::End,
		};
		const TokenBuffer buffer = Lexer(source).Lex();
		EXPECT_FALSE(HasErrors(buffer.diagnostics));
		EXPECT_EQ(Kinds(buffer), expected);
		for (const Token& token: buffer.tokens)
			EXPECT_STRNE(TokenKindName(token.kind), "");
	}

	TEST(RheniumLexer, KeepsNumericSpellingForSemanticValidation)
	{
		const TokenBuffer buffer = Lexer("0 1_000 0xffu8 0XCA_FEusize 0b1010u6 42i17 7isize").Lex();
		ASSERT_FALSE(HasErrors(buffer.diagnostics));
		ASSERT_EQ(buffer.tokens.size(), 8u);
		for (std::size_t index = 0; index + 1 < buffer.tokens.size(); ++index)
			EXPECT_EQ(buffer.tokens[index].kind, TokenKind::Integer);
		EXPECT_EQ(buffer.tokens[1].text, "1_000");
		EXPECT_EQ(buffer.tokens[4].text, "0b1010u6");
	}

	TEST(RheniumLexer, DistinguishesStringsByteStringsAndByteCharacters)
	{
		const TokenBuffer buffer =
			Lexer(R"rhn("text\n" 'x' b"bytes\x00" b'\n' b'\'' "quote\"")rhn").Lex();
		ASSERT_FALSE(HasErrors(buffer.diagnostics));
		EXPECT_EQ(
			Kinds(buffer),
			(std::vector<TokenKind>{
				TokenKind::String,
				TokenKind::String,
				TokenKind::ByteString,
				TokenKind::ByteCharacter,
				TokenKind::ByteCharacter,
				TokenKind::String,
				TokenKind::End,
			})
		);
	}

	TEST(RheniumLexer, RetainsAllLeadingTriviaOnTheFollowingToken)
	{
		const std::string source = "// first\n/* second\nline */  \n\tvalue // eof";
		const TokenBuffer buffer = Lexer(source).Lex();
		ASSERT_FALSE(HasErrors(buffer.diagnostics));
		ASSERT_EQ(buffer.tokens.size(), 2u);
		EXPECT_EQ(buffer.tokens.front().text, "value");
		EXPECT_EQ(buffer.tokens.front().span.begin.line, 4u);
		EXPECT_EQ(buffer.tokens.front().span.begin.column, 2u);
		EXPECT_NE(buffer.tokens.front().leading_trivia.find("first"), std::string::npos);
		EXPECT_NE(buffer.tokens.front().leading_trivia.find("second"), std::string::npos);
		EXPECT_EQ(buffer.tokens.back().leading_trivia, " // eof");
	}

	TEST(RheniumLexer, ReportsUnterminatedCommentsAndQuotedLiterals)
	{
		for (const auto& sample: std::vector<std::pair<std::string, std::string>>{
				 {"/* never closed",  "unterminated block comment"},
				 { "\"never closed", "unterminated quoted literal"},
				 {    "b'newline\n", "unterminated quoted literal"},
        })
		{
			const TokenBuffer buffer = Lexer(sample.first).Lex();
			ASSERT_TRUE(HasErrors(buffer.diagnostics));
			ASSERT_FALSE(buffer.diagnostics.empty());
			EXPECT_NE(buffer.diagnostics.front().message.find(sample.second), std::string::npos);
			EXPECT_EQ(buffer.tokens.back().kind, TokenKind::End);
		}
	}

	TEST(RheniumLexer, ReportsUnexpectedBytesAndContinuesLexing)
	{
		const TokenBuffer buffer = Lexer("left @ right").Lex();
		ASSERT_EQ(buffer.diagnostics.size(), 1u);
		EXPECT_EQ(buffer.diagnostics.front().phase, DiagnosticPhase::Lexer);
		EXPECT_NE(buffer.diagnostics.front().message.find("@"), std::string::npos);
		ASSERT_EQ(buffer.tokens.size(), 3u);
		EXPECT_EQ(buffer.tokens[0].text, "left");
		EXPECT_EQ(buffer.tokens[1].text, "right");
	}

	TEST(RheniumLexer, EmptyInputStillProducesAStableEndToken)
	{
		const TokenBuffer buffer = Lexer("").Lex();
		ASSERT_EQ(buffer.tokens.size(), 1u);
		EXPECT_EQ(buffer.tokens.front().kind, TokenKind::End);
		EXPECT_EQ(buffer.tokens.front().span.begin.offset, 0u);
		EXPECT_EQ(buffer.tokens.front().span.begin.line, 1u);
		EXPECT_EQ(buffer.tokens.front().span.begin.column, 1u);
	}
}  // namespace
