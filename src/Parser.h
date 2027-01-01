#pragma once

#include "AST.h"
#include "Lexer.h"

#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace Rhenium
{
	struct ParseResult
	{
		std::unique_ptr<Module> module;
		std::vector<Diagnostic> diagnostics;
	};

	class Parser
	{
	public:
		explicit Parser(std::string_view source);
		template<std::size_t Size>
		explicit Parser(const char (&source)[Size])
			: Parser(std::string_view(source, Size - 1))
		{}
		Parser(std::string&&) = delete;

		ParseResult ParseModule();

	private:
		const Token&         Current() const;
		const Token&         Previous() const;
		bool                 AtEnd() const;
		bool                 Check(TokenKind kind) const;
		bool                 Match(TokenKind kind);
		Token                Advance();
		std::optional<Token> Expect(TokenKind kind, std::string_view message);
		void Error(const Token& token, std::string_view message, std::string detail = {});
		bool ReportNestingLimitExceeded(const Token& token);
		void SynchronizeDeclaration();

		std::unique_ptr<Decl> ParseDeclaration();
		std::unique_ptr<Decl> ParseEnumDeclaration(bool is_pub, bool is_must_use, SourceSpan begin);
		std::unique_ptr<Decl> ParseStructDeclaration(
			bool       is_consume,
			bool       is_opaque,
			bool       is_pub,
			bool       is_must_use,
			SourceSpan begin
		);
		std::unique_ptr<Decl> ParseUnionDeclaration(bool is_pub, bool is_must_use, SourceSpan begin);
		std::unique_ptr<Decl> ParseTypeAliasDeclaration(
			bool       is_pub,
			bool       is_must_use,
			SourceSpan begin
		);
		std::unique_ptr<Decl> ParseGlobalDeclaration(
			bool       is_pub,
			SourceSpan begin,
			TypeSyntax type,
			Token      name
		);
		std::unique_ptr<Decl> ParseFunctionDeclaration(
			ExportLinkage            export_linkage,
			bool                     is_pub,
			bool                     is_must_use,
			bool                     is_inline,
			bool                     is_noinline,
			bool                     is_cold,
			bool                     is_extern,
			bool                     is_unsafe,
			bool                     is_spec,
			bool                     is_lemma,
			std::vector<std::string> target_features,
			SourceSpan               begin,
			TypeSyntax               return_type,
			Token                    name
		);
		TypeSyntax ParseType(
			bool                   leading_const        = false,
			std::unique_ptr<Expr>* runtime_array_extent = nullptr,
			bool                   leading_secret       = false
		);
		Parameter ParseParameter();

		std::unique_ptr<Stmt> ParseBlock();
		std::unique_ptr<Stmt> ParseStatement();
		std::unique_ptr<Stmt> ParseVariableStatement(bool is_const);
		std::unique_ptr<Stmt> ParseIfStatement();
		std::unique_ptr<Stmt> ParseWhileStatement();
		std::unique_ptr<Stmt> ParseForStatement();
		std::unique_ptr<Stmt> ParseCForStatement(SourceSpan begin);
		std::unique_ptr<Stmt> ParseMatchStatement();
		std::unique_ptr<Stmt> ParseReturnStatement();
		std::unique_ptr<Stmt> ParseGotoStatement();
		std::unique_ptr<Stmt> ParseWrappingStatement();
		std::unique_ptr<Stmt> ParseUnsafeStatement();
		std::unique_ptr<Stmt> ParseDeferStatement();
		std::unique_ptr<Stmt> ParseAssertStatement();
		std::unique_ptr<Stmt> ParseExpressionOrAssignmentStatement();
		std::unique_ptr<Stmt> ParseExpressionOrAssignmentClause(bool allow_label);
		bool                  IsVariableDeclarationStart() const;
		bool                  IsTypedCompoundLiteralStart() const;
		bool                  IsCForClause() const;

		std::unique_ptr<Expr> ParseExpression();
		std::unique_ptr<Expr> ParseConditional();
		std::unique_ptr<Expr> ParseBinary(int minimum_precedence);
		std::unique_ptr<Expr> ParseUnary();
		std::unique_ptr<Expr> ParsePostfix();
		std::unique_ptr<Expr> ParsePrimary();
		std::unique_ptr<Expr> ParseCompoundLiteral(
			SourceSpan                  begin,
			std::unique_ptr<TypeSyntax> explicit_type
		);
		std::unique_ptr<Expr> ParsePatternExpression();
		std::unique_ptr<Expr> ParseLutExpression();
		int                   BinaryPrecedence(TokenKind kind) const;
		bool                  IsAssignmentOperator(TokenKind kind) const;

		std::string_view        m_source;
		Lexer                   m_lexer;
		Token                   m_current;
		Token                   m_previous;
		std::size_t             m_consumed_tokens        = 0;
		std::size_t             m_nesting_depth          = 0;
		std::size_t             m_last_expr_height       = 0;
		bool                    m_nesting_error_reported = false;
		bool                    m_allow_struct_literal   = true;
		SourceSpan              m_last_paren_outer_span;
		SourceSpan              m_last_paren_inner_span;
		std::vector<Diagnostic> m_diagnostics;
	};
}  // namespace Rhenium
