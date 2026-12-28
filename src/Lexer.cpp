#include "Lexer.h"

#include <cctype>
#include <string>
#include <utility>

namespace Rhenium
{
	namespace
	{
		constexpr std::pair<std::string_view, TokenKind> keywords[] = {
			{   "module",    TokenKind::KwModule},
			{   "import",    TokenKind::KwImport},
			{      "pub",       TokenKind::KwPub},
			{        "export",        TokenKind::KwExport},
			{        "inline",        TokenKind::KwInline},
			{        "extern",        TokenKind::KwExtern},
			{"target_feature", TokenKind::KwTargetFeature},
			{          "spec",          TokenKind::KwSpec},
			{         "lemma",         TokenKind::KwLemma},
			{        "forall",        TokenKind::KwForall},
			{          "enum",          TokenKind::KwEnum},
			{        "struct",        TokenKind::KwStruct},
			{         "union",         TokenKind::KwUnion},
			{          "type",          TokenKind::KwType},
			{         "where",         TokenKind::KwWhere},
			{      "must_use",       TokenKind::KwMustUse},
			{         "const",         TokenKind::KwConst},
			{        "secret",        TokenKind::KwSecret},
			{       "noalias",       TokenKind::KwNoAlias},
			{      "out",       TokenKind::KwOut},
			{  "consume",   TokenKind::KwConsume},
			{    "defer",     TokenKind::KwDefer},
			{ "requires",  TokenKind::KwRequires},
			{  "ensures",   TokenKind::KwEnsures},
			{ "modifies",  TokenKind::KwModifies},
			{    "reads",     TokenKind::KwReads},
			{"decreases", TokenKind::KwDecreases},
			{"invariant", TokenKind::KwInvariant},
			{   "assert",    TokenKind::KwAssert},
			{      "old",       TokenKind::KwOld},
			{       "if",        TokenKind::KwIf},
			{     "else",      TokenKind::KwElse},
			{    "while",     TokenKind::KwWhile},
			{      "for",       TokenKind::KwFor},
			{       "in",        TokenKind::KwIn},
			{   "return",    TokenKind::KwReturn},
			{    "break",     TokenKind::KwBreak},
			{ "continue",  TokenKind::KwContinue},
			{     "goto",      TokenKind::KwGoto},
			{ "wrapping",  TokenKind::KwWrapping},
			{   "unsafe",    TokenKind::KwUnsafe},
			{    "match",     TokenKind::KwMatch},
			{      "lut",       TokenKind::KwLut},
			{  "default",   TokenKind::KwDefault},
			{   "sizeof",    TokenKind::KwSizeof},
			{  "alignof",   TokenKind::KwAlignof},
			{     "true",      TokenKind::KwTrue},
			{    "false",     TokenKind::KwFalse},
			{     "null",      TokenKind::KwNull},
		};

		bool IsIdentifierStart(char value)
		{
			return value == '_' || std::isalpha(static_cast<unsigned char>(value)) != 0;
		}

		bool IsIdentifierContinue(char value)
		{
			return value == '_' || std::isalnum(static_cast<unsigned char>(value)) != 0;
		}
	}  // namespace

	TokenKind Lexer::ClassifyIdentifier(std::string_view text)
	{
		for (const auto& [keyword, kind]: keywords)
		{
			if (text == keyword)
				return kind;
		}
		return TokenKind::Identifier;
	}

	const char* TokenKindName(TokenKind kind)
	{
		switch (kind)
		{
			case TokenKind::End: return "end of file";
			case TokenKind::Identifier: return "identifier";
			case TokenKind::Integer: return "integer";
			case TokenKind::Float: return "floating-point number";
			case TokenKind::String: return "string";
			case TokenKind::ByteString: return "byte string";
			case TokenKind::ByteCharacter: return "byte character";
			case TokenKind::KwModule: return "module";
			case TokenKind::KwImport: return "import";
			case TokenKind::KwPub: return "pub";
			case TokenKind::KwExport: return "export";
			case TokenKind::KwInline: return "inline";
			case TokenKind::KwExtern: return "extern";
			case TokenKind::KwTargetFeature: return "target_feature";
			case TokenKind::KwSpec: return "spec";
			case TokenKind::KwLemma: return "lemma";
			case TokenKind::KwForall: return "forall";
			case TokenKind::KwEnum: return "enum";
			case TokenKind::KwStruct: return "struct";
			case TokenKind::KwUnion: return "union";
			case TokenKind::KwType: return "type";
			case TokenKind::KwWhere: return "where";
			case TokenKind::KwMustUse: return "must_use";
			case TokenKind::KwConst: return "const";
			case TokenKind::KwSecret: return "secret";
			case TokenKind::KwNoAlias: return "noalias";
			case TokenKind::KwOut: return "out";
			case TokenKind::KwConsume: return "consume";
			case TokenKind::KwDefer: return "defer";
			case TokenKind::KwRequires: return "requires";
			case TokenKind::KwEnsures: return "ensures";
			case TokenKind::KwModifies: return "modifies";
			case TokenKind::KwReads: return "reads";
			case TokenKind::KwDecreases: return "decreases";
			case TokenKind::KwInvariant: return "invariant";
			case TokenKind::KwAssert: return "assert";
			case TokenKind::KwOld: return "old";
			case TokenKind::KwIf: return "if";
			case TokenKind::KwElse: return "else";
			case TokenKind::KwWhile: return "while";
			case TokenKind::KwFor: return "for";
			case TokenKind::KwIn: return "in";
			case TokenKind::KwReturn: return "return";
			case TokenKind::KwBreak: return "break";
			case TokenKind::KwContinue: return "continue";
			case TokenKind::KwGoto: return "goto";
			case TokenKind::KwWrapping: return "wrapping";
			case TokenKind::KwUnsafe: return "unsafe";
			case TokenKind::KwMatch: return "match";
			case TokenKind::KwLut: return "lut";
			case TokenKind::KwDefault: return "default";
			case TokenKind::KwSizeof: return "sizeof";
			case TokenKind::KwAlignof: return "alignof";
			case TokenKind::KwTrue: return "true";
			case TokenKind::KwFalse: return "false";
			case TokenKind::KwNull: return "null";
			case TokenKind::LeftParen: return "(";
			case TokenKind::RightParen: return ")";
			case TokenKind::LeftBrace: return "{";
			case TokenKind::RightBrace: return "}";
			case TokenKind::LeftBracket: return "[";
			case TokenKind::RightBracket: return "]";
			case TokenKind::Comma: return ",";
			case TokenKind::Semicolon: return ";";
			case TokenKind::Colon: return ":";
			case TokenKind::Dot: return ".";
			case TokenKind::Question: return "?";
			case TokenKind::Plus: return "+";
			case TokenKind::Minus: return "-";
			case TokenKind::Star: return "*";
			case TokenKind::Slash: return "/";
			case TokenKind::Percent: return "%";
			case TokenKind::Ampersand: return "&";
			case TokenKind::Pipe: return "|";
			case TokenKind::Caret: return "^";
			case TokenKind::Tilde: return "~";
			case TokenKind::Bang: return "!";
			case TokenKind::Equal: return "=";
			case TokenKind::Less: return "<";
			case TokenKind::Greater: return ">";
			case TokenKind::PlusPlus: return "++";
			case TokenKind::MinusMinus: return "--";
			case TokenKind::PlusEqual: return "+=";
			case TokenKind::MinusEqual: return "-=";
			case TokenKind::StarEqual: return "*=";
			case TokenKind::SlashEqual: return "/=";
			case TokenKind::PercentEqual: return "%=";
			case TokenKind::AmpersandEqual: return "&=";
			case TokenKind::PipeEqual: return "|=";
			case TokenKind::CaretEqual: return "^=";
			case TokenKind::ShiftLeftEqual: return "<<=";
			case TokenKind::ShiftRightEqual: return ">>=";
			case TokenKind::EqualEqual: return "==";
			case TokenKind::BangEqual: return "!=";
			case TokenKind::LessEqual: return "<=";
			case TokenKind::GreaterEqual: return ">=";
			case TokenKind::AndAnd: return "&&";
			case TokenKind::OrOr: return "||";
			case TokenKind::ShiftLeft: return "<<";
			case TokenKind::ShiftRight: return ">>";
			case TokenKind::FatArrow: return "=>";
			case TokenKind::DotDot: return "..";
			case TokenKind::DotDotEqual: return "..=";
		}
		return "token";
	}

	char Lexer::Peek(std::size_t lookahead) const
	{
		const std::size_t index = m_offset + lookahead;
		return index < m_source.size() ? m_source[index] : '\0';
	}

	bool Lexer::AtEnd() const { return m_offset >= m_source.size(); }

	char Lexer::Advance()
	{
		if (AtEnd())
		{
			return '\0';
		}
		const char value = m_source[m_offset++];
		if (value == '\n')
		{
			++m_line;
			m_column = 1;
		}
		else if (value == '\r')
		{
			if (Peek() != '\n')
			{
				++m_line;
				m_column = 1;
			}
			else
				++m_column;
		}
		else
		{
			++m_column;
		}
		return value;
	}

	bool Lexer::Match(char expected)
	{
		if (Peek() != expected)
		{
			return false;
		}
		Advance();
		return true;
	}

	SourcePosition Lexer::Position() const
	{
		return SourcePosition{static_cast<std::uint32_t>(m_offset), m_line, m_column};
	}

	Token Lexer::MakeToken(
		TokenKind        kind,
		SourcePosition   begin,
		std::string_view leading_trivia
	) const
	{
		const SourcePosition end = Position();
		return Token{
			kind,
			SourceSpan{begin, end},
			m_source.substr(begin.offset, end.offset - begin.offset),
			leading_trivia,
		};
	}

	void Lexer::AddDiagnostic(SourcePosition begin, std::string message)
	{
		m_diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Lexer,
				SourceSpan{begin, Position()},
				message,
				{},
        }
		);
	}

	std::string_view Lexer::ConsumeTrivia()
	{
		const std::size_t begin = m_offset;
		for (;;)
		{
			while (std::isspace(static_cast<unsigned char>(Peek())) != 0)
			{
				Advance();
			}
			if (Peek() == '/' && Peek(1) == '/')
			{
				Advance();
				Advance();
				while (!AtEnd() && Peek() != '\n' && Peek() != '\r')
				{
					Advance();
				}
				continue;
			}
			if (Peek() == '/' && Peek(1) == '*')
			{
				const SourcePosition comment_begin = Position();
				Advance();
				Advance();
				while (!AtEnd() && !(Peek() == '*' && Peek(1) == '/'))
				{
					Advance();
				}
				if (AtEnd())
				{
					AddDiagnostic(comment_begin, "unterminated block comment");
					break;
				}
				Advance();
				Advance();
				continue;
			}
			break;
		}
		return m_source.substr(begin, m_offset - begin);
	}

	Token Lexer::LexIdentifier(SourcePosition begin, std::string_view leading_trivia)
	{
		while (IsIdentifierContinue(Peek()))
		{
			Advance();
		}
		const std::string_view text = m_source.substr(begin.offset, m_offset - begin.offset);
		return MakeToken(ClassifyIdentifier(text), begin, leading_trivia);
	}

	Token Lexer::LexNumber(SourcePosition begin, std::string_view leading_trivia)
	{
		bool floating = m_source[begin.offset] == '.';
		bool decimal  = floating;
		if (floating)
		{
			while (std::isdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
				Advance();
		}
		else if (m_source[begin.offset] == '0' && (Peek() == 'x' || Peek() == 'X'))
		{
			Advance();
			while (std::isxdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
			{
				Advance();
			}
		}
		else if (m_source[begin.offset] == '0' && (Peek() == 'b' || Peek() == 'B'))
		{
			Advance();
			while (Peek() == '0' || Peek() == '1' || Peek() == '_')
			{
				Advance();
			}
		}
		else
		{
			decimal = true;
			while (std::isdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
			{
				Advance();
			}
			if (Peek() == '.' && Peek(1) != '.')
			{
				floating = true;
				Advance();
				while (std::isdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
					Advance();
			}
		}
		if (decimal && (floating || Peek() == 'e' || Peek() == 'E'))
		{
			if (Peek() == 'e' || Peek() == 'E')
			{
				floating = true;
				Advance();
				if (Peek() == '+' || Peek() == '-')
					Advance();
				while (std::isdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
					Advance();
			}
		}
		while (IsIdentifierContinue(Peek()))
		{
			Advance();
		}
		return MakeToken(floating ? TokenKind::Float : TokenKind::Integer, begin, leading_trivia);
	}

	Token
	Lexer::LexQuoted(SourcePosition begin, std::string_view leading_trivia, bool bytes, char quote)
	{
		bool escaped = false;
		while (!AtEnd())
		{
			const char value = Advance();
			if (escaped)
			{
				escaped = false;
				continue;
			}
			if (value == '\\')
			{
				escaped = true;
				continue;
			}
			if (value == quote)
			{
				return MakeToken(
					bytes ? (quote == '\'' ? TokenKind::ByteCharacter : TokenKind::ByteString)
						  : TokenKind::String,
					begin,
					leading_trivia
				);
			}
			if (value == '\n' && quote == '\'')
			{
				break;
			}
		}
		AddDiagnostic(begin, "unterminated quoted literal");
		return MakeToken(bytes ? TokenKind::ByteString : TokenKind::String, begin, leading_trivia);
	}

	Token Lexer::Next()
	{
		for (;;)
		{
			const std::string_view leading_trivia = ConsumeTrivia();
			if (AtEnd())
			{
				return Token{
					TokenKind::End,
					SourceSpan{Position(), Position()},
					{},
					leading_trivia,
				};
			}

			const SourcePosition begin = Position();
			const char           value = Advance();
			if (IsIdentifierStart(value))
			{
				if (value == 'b' && (Peek() == '\'' || Peek() == '"'))
				{
					const char quote = Advance();
					return LexQuoted(begin, leading_trivia, true, quote);
				}
				return LexIdentifier(begin, leading_trivia);
			}
			if (std::isdigit(static_cast<unsigned char>(value)) != 0)
			{
				return LexNumber(begin, leading_trivia);
			}
			if (value == '\'' || value == '"')
			{
				return LexQuoted(begin, leading_trivia, false, value);
			}

			TokenKind kind  = TokenKind::End;
			bool      valid = true;
			switch (value)
			{
				case '(': kind = TokenKind::LeftParen; break;
				case ')': kind = TokenKind::RightParen; break;
				case '{': kind = TokenKind::LeftBrace; break;
				case '}': kind = TokenKind::RightBrace; break;
				case '[': kind = TokenKind::LeftBracket; break;
				case ']': kind = TokenKind::RightBracket; break;
				case ',': kind = TokenKind::Comma; break;
				case ';': kind = TokenKind::Semicolon; break;
				case ':': kind = TokenKind::Colon; break;
				case '?': kind = TokenKind::Question; break;
				case '~': kind = TokenKind::Tilde; break;
				case '.':
					if (std::isdigit(static_cast<unsigned char>(Peek())) != 0)
						return LexNumber(begin, leading_trivia);
					if (Match('.'))
						kind = Match('=') ? TokenKind::DotDotEqual : TokenKind::DotDot;
					else
						kind = TokenKind::Dot;
					break;
				case '+':
					if (Match('='))
						kind = TokenKind::PlusEqual;
					else
						kind = Match('+') ? TokenKind::PlusPlus : TokenKind::Plus;
					break;
				case '-':
					if (Match('='))
						kind = TokenKind::MinusEqual;
					else
						kind = Match('-') ? TokenKind::MinusMinus : TokenKind::Minus;
					break;
				case '*': kind = Match('=') ? TokenKind::StarEqual : TokenKind::Star; break;
				case '/': kind = Match('=') ? TokenKind::SlashEqual : TokenKind::Slash; break;
				case '%': kind = Match('=') ? TokenKind::PercentEqual : TokenKind::Percent; break;
				case '^': kind = Match('=') ? TokenKind::CaretEqual : TokenKind::Caret; break;
				case '&':
					if (Match('&'))
						kind = TokenKind::AndAnd;
					else
						kind = Match('=') ? TokenKind::AmpersandEqual : TokenKind::Ampersand;
					break;
				case '|':
					if (Match('|'))
						kind = TokenKind::OrOr;
					else
						kind = Match('=') ? TokenKind::PipeEqual : TokenKind::Pipe;
					break;
				case '!': kind = Match('=') ? TokenKind::BangEqual : TokenKind::Bang; break;
				case '=':
					if (Match('='))
						kind = TokenKind::EqualEqual;
					else
						kind = Match('>') ? TokenKind::FatArrow : TokenKind::Equal;
					break;
				case '<':
					if (Match('<'))
						kind = Match('=') ? TokenKind::ShiftLeftEqual : TokenKind::ShiftLeft;
					else
						kind = Match('=') ? TokenKind::LessEqual : TokenKind::Less;
					break;
				case '>':
					if (Match('>'))
						kind = Match('=') ? TokenKind::ShiftRightEqual : TokenKind::ShiftRight;
					else
						kind = Match('=') ? TokenKind::GreaterEqual : TokenKind::Greater;
					break;
				default: valid = false; break;
			}
			if (!valid)
			{
				const unsigned char first = static_cast<unsigned char>(value);
				if (first >= 0x80u)
				{
					// Attempt to consume a valid UTF-8 scalar so diagnostics never split
					// multi-byte UTF-8 characters into invalid JSON byte sequences.
					std::size_t expected_len = 0;
					if ((first & 0xE0u) == 0xC0u && first >= 0xC2u)
						expected_len = 2;
					else if ((first & 0xF0u) == 0xE0u)
						expected_len = 3;
					else if ((first & 0xF8u) == 0xF0u && first <= 0xF4u)
						expected_len = 4;
					bool utf8_ok = expected_len >= 2;
					if (utf8_ok)
					{
						for (std::size_t k = 0; k + 1 < expected_len; ++k)
						{
							const unsigned char c = static_cast<unsigned char>(Peek(k));
							if ((c & 0xC0u) != 0x80u)
							{
								utf8_ok = false;
								break;
							}
						}
						if (utf8_ok && expected_len == 3)
						{
							const unsigned char c1 = static_cast<unsigned char>(Peek(0));
							if ((first == 0xE0u && c1 < 0xA0u) || (first == 0xEDu && c1 >= 0xA0u))
								utf8_ok = false;
						}
						else if (utf8_ok && expected_len == 4)
						{
							const unsigned char c1 = static_cast<unsigned char>(Peek(0));
							if ((first == 0xF0u && c1 < 0x90u) || (first == 0xF4u && c1 >= 0x90u))
								utf8_ok = false;
						}
					}
					if (utf8_ok)
					{
						std::string scalar(1, value);
						for (std::size_t k = 1; k < expected_len; ++k)
							scalar.push_back(Advance());
						AddDiagnostic(begin, "unexpected character `" + scalar + '`');
						continue;
					}
				}
				if (first < 0x20u || first >= 0x7fu)
				{
					static constexpr char kHex[] = "0123456789abcdef";
					std::string           hex    = "0x";
					hex.push_back(kHex[first >> 4]);
					hex.push_back(kHex[first & 0x0fu]);
					AddDiagnostic(begin, "unexpected byte `" + hex + '`');
					continue;
				}
				AddDiagnostic(begin, std::string("unexpected character `") + value + '`');
				continue;
			}
			return MakeToken(kind, begin, leading_trivia);
		}
	}
}  // namespace Rhenium
