#include "Lexer.h"

#include <cctype>
#include <unordered_map>

namespace Rhenium::Native
{
	namespace
	{
		const std::unordered_map<std::string, TokenKind> keywords = {
			{   "module",    TokenKind::KwModule},
			{   "export",    TokenKind::KwExport},
			{   "inline",    TokenKind::KwInline},
			{   "extern",    TokenKind::KwExtern},
			{       "fn",        TokenKind::KwFn},
			{     "enum",      TokenKind::KwEnum},
			{    "const",     TokenKind::KwConst},
			{      "var",       TokenKind::KwVar},
			{  "noalias",   TokenKind::KwNoAlias},
			{      "out",       TokenKind::KwOut},
			{ "requires",  TokenKind::KwRequires},
			{"invariant", TokenKind::KwInvariant},
			{       "if",        TokenKind::KwIf},
			{     "else",      TokenKind::KwElse},
			{    "while",     TokenKind::KwWhile},
			{      "for",       TokenKind::KwFor},
			{       "in",        TokenKind::KwIn},
			{   "return",    TokenKind::KwReturn},
			{    "break",     TokenKind::KwBreak},
			{ "continue",  TokenKind::KwContinue},
			{    "guard",     TokenKind::KwGuard},
			{   "switch",    TokenKind::KwSwitch},
			{     "case",      TokenKind::KwCase},
			{  "default",   TokenKind::KwDefault},
			{     "true",      TokenKind::KwTrue},
			{    "false",     TokenKind::KwFalse},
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

	const char* TokenKindName(TokenKind kind)
	{
		switch (kind)
		{
			case TokenKind::End: return "end of file";
			case TokenKind::Identifier: return "identifier";
			case TokenKind::Integer: return "integer";
			case TokenKind::String: return "string";
			case TokenKind::ByteString: return "byte string";
			case TokenKind::ByteCharacter: return "byte character";
			case TokenKind::KwModule: return "module";
			case TokenKind::KwExport: return "export";
			case TokenKind::KwInline: return "inline";
			case TokenKind::KwExtern: return "extern";
			case TokenKind::KwFn: return "fn";
			case TokenKind::KwEnum: return "enum";
			case TokenKind::KwConst: return "const";
			case TokenKind::KwVar: return "var";
			case TokenKind::KwNoAlias: return "noalias";
			case TokenKind::KwOut: return "out";
			case TokenKind::KwRequires: return "requires";
			case TokenKind::KwInvariant: return "invariant";
			case TokenKind::KwIf: return "if";
			case TokenKind::KwElse: return "else";
			case TokenKind::KwWhile: return "while";
			case TokenKind::KwFor: return "for";
			case TokenKind::KwIn: return "in";
			case TokenKind::KwReturn: return "return";
			case TokenKind::KwBreak: return "break";
			case TokenKind::KwContinue: return "continue";
			case TokenKind::KwGuard: return "guard";
			case TokenKind::KwSwitch: return "switch";
			case TokenKind::KwCase: return "case";
			case TokenKind::KwDefault: return "default";
			case TokenKind::KwTrue: return "true";
			case TokenKind::KwFalse: return "false";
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
			case TokenKind::Arrow: return "->";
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

	void Lexer::AddToken(TokenKind kind, SourcePosition begin, std::string leading_trivia)
	{
		const SourcePosition end = Position();
		m_tokens.push_back(
			Token{
				kind,
				SourceSpan{begin, end},
				m_source.substr(begin.offset, end.offset - begin.offset),
				std::move(leading_trivia),
        }
		);
	}

	void Lexer::AddDiagnostic(SourcePosition begin, const std::string& message)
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

	std::string Lexer::ConsumeTrivia()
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
				while (!AtEnd() && Peek() != '\n')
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

	void Lexer::LexIdentifier(SourcePosition begin, std::string leading_trivia)
	{
		while (IsIdentifierContinue(Peek()))
		{
			Advance();
		}
		const std::string text  = m_source.substr(begin.offset, m_offset - begin.offset);
		const auto        found = keywords.find(text);
		AddToken(
			found == keywords.end() ? TokenKind::Identifier : found->second,
			begin,
			std::move(leading_trivia)
		);
	}

	void Lexer::LexNumber(SourcePosition begin, std::string leading_trivia)
	{
		if (m_source[begin.offset] == '0' && (Peek() == 'x' || Peek() == 'X'))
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
			while (std::isdigit(static_cast<unsigned char>(Peek())) != 0 || Peek() == '_')
			{
				Advance();
			}
		}
		while (IsIdentifierContinue(Peek()))
		{
			Advance();
		}
		AddToken(TokenKind::Integer, begin, std::move(leading_trivia));
	}

	void Lexer::LexQuoted(SourcePosition begin, std::string leading_trivia, bool bytes, char quote)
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
				AddToken(
					bytes ? (quote == '\'' ? TokenKind::ByteCharacter : TokenKind::ByteString)
						  : TokenKind::String,
					begin,
					std::move(leading_trivia)
				);
				return;
			}
			if (value == '\n' && quote == '\'')
			{
				break;
			}
		}
		AddDiagnostic(begin, "unterminated quoted literal");
		AddToken(
			bytes ? TokenKind::ByteString : TokenKind::String,
			begin,
			std::move(leading_trivia)
		);
	}

	TokenBuffer Lexer::Lex()
	{
		while (!AtEnd())
		{
			std::string leading_trivia = ConsumeTrivia();
			if (AtEnd())
			{
				m_tokens.push_back(
					Token{
						TokenKind::End,
						SourceSpan{Position(), Position()},
						{},
						std::move(leading_trivia)
                }
				);
				return TokenBuffer{
					std::move(m_source),
					std::move(m_tokens),
					std::move(m_diagnostics)
				};
			}

			const SourcePosition begin = Position();
			const char           value = Advance();
			if (IsIdentifierStart(value))
			{
				if (value == 'b' && (Peek() == '\'' || Peek() == '"'))
				{
					const char quote = Advance();
					LexQuoted(begin, std::move(leading_trivia), true, quote);
				}
				else
				{
					LexIdentifier(begin, std::move(leading_trivia));
				}
				continue;
			}
			if (std::isdigit(static_cast<unsigned char>(value)) != 0)
			{
				LexNumber(begin, std::move(leading_trivia));
				continue;
			}
			if (value == '\'' || value == '"')
			{
				LexQuoted(begin, std::move(leading_trivia), false, value);
				continue;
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
					if (Match('.'))
						kind = Match('=') ? TokenKind::DotDotEqual : TokenKind::DotDot;
					else
						kind = TokenKind::Dot;
					break;
				case '+': kind = Match('=') ? TokenKind::PlusEqual : TokenKind::Plus; break;
				case '-':
					if (Match('='))
						kind = TokenKind::MinusEqual;
					else if (Match('>'))
						kind = TokenKind::Arrow;
					else
						kind = TokenKind::Minus;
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
				case '=': kind = Match('=') ? TokenKind::EqualEqual : TokenKind::Equal; break;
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
				AddDiagnostic(begin, std::string("unexpected character `") + value + '`');
				continue;
			}
			AddToken(kind, begin, std::move(leading_trivia));
		}

		m_tokens.push_back(
			Token{
				TokenKind::End,
				SourceSpan{Position(), Position()},
				{},
				{}
        }
		);
		return TokenBuffer{std::move(m_source), std::move(m_tokens), std::move(m_diagnostics)};
	}
}  // namespace Rhenium::Native
