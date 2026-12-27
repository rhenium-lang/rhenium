#pragma once

#include "Source.h"

#include <string_view>

namespace Rhenium
{
	enum class TokenKind
	{
		End,
		Identifier,
		Integer,
		Float,
		String,
		ByteString,
		ByteCharacter,

		KwModule,
		KwImport,
		KwPub,
		KwExport,
		KwInline,
		KwExtern,
		KwTargetFeature,
		KwSpec,
		KwLemma,
		KwForall,
		KwEnum,
		KwStruct,
		KwUnion,
		KwType,
		KwWhere,
		KwMustUse,
		KwConst,
		KwSecret,
		KwNoAlias,
		KwOut,
		KwConsume,
		KwDefer,
		KwRequires,
		KwEnsures,
		KwModifies,
		KwReads,
		KwDecreases,
		KwInvariant,
		KwAssert,
		KwOld,
		KwIf,
		KwElse,
		KwWhile,
		KwFor,
		KwIn,
		KwReturn,
		KwBreak,
		KwContinue,
		KwGoto,
		KwWrapping,
		KwUnsafe,
		KwMatch,
		KwLut,
		KwDefault,
		KwSizeof,
		KwAlignof,
		KwTrue,
		KwFalse,
		KwNull,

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

		PlusPlus,
		MinusMinus,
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
		FatArrow,
		DotDot,
		DotDotEqual,
	};

	struct Token
	{
		TokenKind        kind = TokenKind::End;
		SourceSpan       span;
		std::string_view text;
		std::string_view leading_trivia;
	};

	const char* TokenKindName(TokenKind kind);
}  // namespace Rhenium
