#pragma once

#include "Token.h"

#include <string>

namespace Rhenium::Native
{
	class Lexer
	{
	public:
		explicit Lexer(std::string source)
			: m_source(std::move(source))
		{}

		TokenBuffer Lex();

	private:
		char           Peek(std::size_t lookahead = 0) const;
		bool           AtEnd() const;
		char           Advance();
		bool           Match(char expected);
		SourcePosition Position() const;
		void           AddToken(TokenKind kind, SourcePosition begin, std::string leading_trivia);
		void           AddDiagnostic(SourcePosition begin, const std::string& message);
		std::string    ConsumeTrivia();
		void           LexIdentifier(SourcePosition begin, std::string leading_trivia);
		void           LexNumber(SourcePosition begin, std::string leading_trivia);
		void LexQuoted(SourcePosition begin, std::string leading_trivia, bool bytes, char quote);

		std::string             m_source;
		std::vector<Token>      m_tokens;
		std::vector<Diagnostic> m_diagnostics;
		std::size_t             m_offset = 0;
		std::uint32_t           m_line   = 1;
		std::uint32_t           m_column = 1;
	};
}  // namespace Rhenium::Native
