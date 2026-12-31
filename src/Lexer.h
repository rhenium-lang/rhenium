#pragma once

#include "Token.h"

#include <cstddef>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace Rhenium
{
	class Lexer
	{
	public:
		explicit Lexer(std::string_view source)
			: m_source(source)
		{}
		template<std::size_t Size>
		explicit Lexer(const char (&source)[Size])
			: Lexer(std::string_view(source, Size - 1))
		{}
		Lexer(std::string&&) = delete;

		// Tokens and trivia are non-owning views into `source`. The caller keeps the
		// source alive while consuming them.
		Token                   Next();
		std::vector<Diagnostic> TakeDiagnostics() { return std::move(m_diagnostics); }
		static TokenKind        ClassifyIdentifier(std::string_view text);

	private:
		char           Peek(std::size_t lookahead = 0) const;
		bool           AtEnd() const;
		char           Advance();
		bool           Match(char expected);
		SourcePosition Position() const;
		Token MakeToken(TokenKind kind, SourcePosition begin, std::string_view trivia) const;
		void  AddDiagnostic(SourcePosition begin, std::string message);
		std::string_view ConsumeTrivia();
		Token            LexIdentifier(SourcePosition begin, std::string_view trivia);
		Token            LexNumber(SourcePosition begin, std::string_view trivia);
		Token LexQuoted(SourcePosition begin, std::string_view trivia, bool bytes, char quote);

		std::string_view        m_source;
		std::vector<Diagnostic> m_diagnostics;
		std::size_t             m_offset = 0;
		std::uint32_t           m_line   = 1;
		std::uint32_t           m_column = 1;
	};
}  // namespace Rhenium
