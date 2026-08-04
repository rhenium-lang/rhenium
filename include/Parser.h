#pragma once

#include "AST.h"
#include "Token.h"

#include <memory>
#include <string>
#include <vector>

namespace Rhenium::Native
{
	struct ParseResult
	{
		std::unique_ptr<Module> module;
		std::vector<Diagnostic> diagnostics;
	};

	class Parser
	{
	public:
		explicit Parser(const TokenBuffer& tokens);

		ParseResult ParseModule();

	private:
		const Token& Current() const;
		const Token& Previous() const;
		const Token& Peek(std::size_t lookahead) const;
		bool         AtEnd() const;
		bool         Check(TokenKind kind) const;
		bool         Match(TokenKind kind);
		const Token& Advance();
		const Token* Expect(TokenKind kind, const std::string& message);
		void Error(const Token& token, const std::string& message, const std::string& detail = {});
		void SynchronizeDeclaration();

		std::unique_ptr<Decl> ParseDeclaration();
		std::unique_ptr<Decl> ParseEnumDeclaration();
		std::unique_ptr<Decl> ParseGlobalDeclaration();
		std::unique_ptr<Decl> ParseFunctionDeclaration(
			bool is_export,
			bool is_inline,
			bool is_extern
		);
		TypeSyntax ParseType();
		Parameter  ParseParameter();

		std::unique_ptr<Stmt> ParseBlock();
		std::unique_ptr<Stmt> ParseStatement();
		std::unique_ptr<Stmt> ParseVariableStatement(bool is_const);
		std::unique_ptr<Stmt> ParseIfStatement();
		std::unique_ptr<Stmt> ParseWhileStatement();
		std::unique_ptr<Stmt> ParseForStatement();
		std::unique_ptr<Stmt> ParseGuardStatement();
		std::unique_ptr<Stmt> ParseMatchStatement();
		std::unique_ptr<Stmt> ParseReturnStatement();
		std::unique_ptr<Stmt> ParseExpressionOrAssignmentStatement();

		std::unique_ptr<Expr> ParseExpression();
		std::unique_ptr<Expr> ParseConditional();
		std::unique_ptr<Expr> ParseBinary(int minimum_precedence);
		std::unique_ptr<Expr> ParseUnary();
		std::unique_ptr<Expr> ParsePostfix();
		std::unique_ptr<Expr> ParsePrimary();
		std::unique_ptr<Expr> ParsePatternExpression();
		std::unique_ptr<Expr> ParseLutExpression();
		int                   BinaryPrecedence(TokenKind kind) const;
		bool                  IsAssignmentOperator(TokenKind kind) const;

		const TokenBuffer&      m_tokens;
		std::size_t             m_index = 0;
		std::vector<Diagnostic> m_diagnostics;
	};
}  // namespace Rhenium::Native
