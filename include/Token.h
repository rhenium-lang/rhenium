#pragma once

#include "Source.h"

#include <string>
#include <vector>

namespace Rhenium::Native
{
	enum class TokenKind
	{
		End,
		Identifier,
		Integer,
		String,
		ByteString,
		ByteCharacter,

		KwModule,
		KwExport,
		KwInline,
		KwExtern,
		KwFn,
		KwEnum,
		KwConst,
		KwVar,
		KwNoAlias,
		KwOut,
		KwRequires,
		KwInvariant,
		KwIf,
		KwElse,
		KwWhile,
		KwFor,
		KwIn,
		KwReturn,
		KwBreak,
		KwContinue,
		KwGuard,
		KwSwitch,
		KwCase,
		KwDefault,
		KwTrue,
		KwFalse,

		LeftParen,
		RightParen,
		LeftBrace,
		RightBrace,
		LeftBracket,
		RightBracket,
		Comma,
		Semicolon,
		Colon,
		Dot,
		Question,

		Plus,
		Minus,
		Star,
		Slash,
		Percent,
		Ampersand,
		Pipe,
		Caret,
		Tilde,
		Bang,
		Equal,
		Less,
		Greater,

		PlusEqual,
		MinusEqual,
		StarEqual,
		SlashEqual,
		PercentEqual,
		AmpersandEqual,
		PipeEqual,
		CaretEqual,
		ShiftLeftEqual,
		ShiftRightEqual,
		EqualEqual,
		BangEqual,
		LessEqual,
		GreaterEqual,
		AndAnd,
		OrOr,
		ShiftLeft,
		ShiftRight,
		Arrow,
		DotDot,
		DotDotEqual,
	};

	struct Token
	{
		TokenKind   kind = TokenKind::End;
		SourceSpan  span;
		std::string text;
		std::string leading_trivia;
	};

	const char* TokenKindName(TokenKind kind);

	struct TokenBuffer
	{
		std::string             source;
		std::vector<Token>      tokens;
		std::vector<Diagnostic> diagnostics;
	};
}  // namespace Rhenium::Native
