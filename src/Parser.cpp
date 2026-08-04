#include "Parser.h"

#include <algorithm>
#include <cstdlib>
#include <limits>

namespace Rhenium::Native
{
	Parser::Parser(const TokenBuffer& tokens)
		: m_tokens(tokens)
	{}

	const Token& Parser::Current() const
	{
		return m_tokens.tokens[std::min(m_index, m_tokens.tokens.size() - 1)];
	}

	const Token& Parser::Previous() const
	{
		return m_tokens
		    .tokens[m_index == 0 ? 0 : std::min(m_index - 1, m_tokens.tokens.size() - 1)];
	}

	const Token& Parser::Peek(std::size_t lookahead) const
	{
		return m_tokens.tokens[std::min(m_index + lookahead, m_tokens.tokens.size() - 1)];
	}

	bool Parser::AtEnd() const { return Current().kind == TokenKind::End; }

	bool Parser::Check(TokenKind kind) const { return Current().kind == kind; }

	bool Parser::Match(TokenKind kind)
	{
		if (!Check(kind))
		{
			return false;
		}
		Advance();
		return true;
	}

	const Token& Parser::Advance()
	{
		if (!AtEnd())
		{
			++m_index;
		}
		return Previous();
	}

	const Token* Parser::Expect(TokenKind kind, const std::string& message)
	{
		if (Check(kind))
		{
			return &Advance();
		}
		Error(Current(), message, std::string("found `") + TokenKindName(Current().kind) + "`");
		return nullptr;
	}

	void Parser::Error(const Token& token, const std::string& message, const std::string& detail)
	{
		m_diagnostics.push_back(
			Diagnostic{
				DiagnosticSeverity::Error,
				DiagnosticPhase::Parser,
				token.span,
				message,
				detail,
			}
		);
	}

	void Parser::SynchronizeDeclaration()
	{
		while (!AtEnd())
		{
			if (Previous().kind == TokenKind::Semicolon)
			{
				return;
			}
			switch (Current().kind)
			{
				case TokenKind::KwModule:
				case TokenKind::KwExport:
				case TokenKind::KwInline:
				case TokenKind::KwExtern:
				case TokenKind::KwEnum:
				case TokenKind::KwConst:
				case TokenKind::Identifier: return;
				default: Advance(); break;
			}
		}
	}

	ParseResult Parser::ParseModule()
	{
		auto module        = std::make_unique<Module>();
		module->span.begin = Current().span.begin;
		if (Match(TokenKind::KwModule))
		{
			const Token* component = Expect(TokenKind::Identifier, "expected a module name");
			if (component != nullptr)
			{
				module->name = component->text;
				while (Match(TokenKind::Dot))
				{
					component =
						Expect(TokenKind::Identifier, "expected a module-name component after `.`");
					if (component == nullptr)
					{
						break;
					}
					module->name += '.';
					module->name += component->text;
				}
			}
			Expect(TokenKind::Semicolon, "expected `;` after module declaration");
		}

		while (!AtEnd())
		{
			const std::size_t     before      = m_index;
			std::unique_ptr<Decl> declaration = ParseDeclaration();
			if (declaration)
			{
				module->declarations.push_back(std::move(declaration));
			}
			else
			{
				SynchronizeDeclaration();
			}
			if (m_index == before)
			{
				Advance();
			}
		}
		module->span.end = Current().span.end;
		return ParseResult{std::move(module), std::move(m_diagnostics)};
	}

	std::unique_ptr<Decl> Parser::ParseDeclaration()
	{
		bool is_export = false;
		bool is_inline = false;
		bool is_extern = false;
		bool consumed_modifier;
		do
		{
			consumed_modifier = false;
			if (Match(TokenKind::KwExport))
			{
				is_export         = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwInline))
			{
				is_inline         = true;
				consumed_modifier = true;
			}
			else if (Match(TokenKind::KwExtern))
			{
				is_extern         = true;
				consumed_modifier = true;
			}
		}
		while (consumed_modifier);

		if (Match(TokenKind::KwEnum))
		{
			return ParseEnumDeclaration();
		}
		bool const_starts_function = false;
		if (Check(TokenKind::KwConst))
		{
			std::size_t scan = m_index + 1;
			if (scan < m_tokens.tokens.size()
			    && m_tokens.tokens[scan].kind == TokenKind::Identifier)
			{
				++scan;
				while (scan < m_tokens.tokens.size())
				{
					if (m_tokens.tokens[scan].kind == TokenKind::Star)
					{
						++scan;
						continue;
					}
					if (m_tokens.tokens[scan].kind == TokenKind::LeftBracket)
					{
						++scan;
						if (scan < m_tokens.tokens.size()
						    && m_tokens.tokens[scan].kind == TokenKind::Integer)
							++scan;
						if (scan < m_tokens.tokens.size()
						    && m_tokens.tokens[scan].kind == TokenKind::RightBracket)
						{
							++scan;
							continue;
						}
					}
					break;
				}
				const_starts_function = scan + 1 < m_tokens.tokens.size()
				                     && m_tokens.tokens[scan].kind == TokenKind::Identifier
				                     && m_tokens.tokens[scan + 1].kind == TokenKind::LeftParen;
			}
		}
		if (Check(TokenKind::KwConst) && !const_starts_function)
		{
			Advance();
			return ParseGlobalDeclaration();
		}
		if (Check(TokenKind::Identifier) || Check(TokenKind::KwConst))
		{
			return ParseFunctionDeclaration(is_export, is_inline, is_extern);
		}
		if (is_export || is_inline || is_extern)
		{
			Error(Current(), "function modifier must be followed by a return type");
			return nullptr;
		}
		Error(Current(), "expected a declaration");
		return nullptr;
	}

	std::unique_ptr<Decl> Parser::ParseEnumDeclaration()
	{
		const SourceSpan begin       = Previous().span;
		auto             enumeration = std::make_unique<EnumDecl>();
		const Token*     name        = Expect(TokenKind::Identifier, "expected enum name");
		enumeration->name            = name == nullptr ? "<error>" : name->text;
		enumeration->name_span       = name == nullptr ? Current().span : name->span;
		if (Match(TokenKind::Colon))
		{
			enumeration->underlying_type = ParseType();
		}
		else
		{
			enumeration->underlying_type =
				TypeSyntax::Named("u32", name == nullptr ? Current().span : name->span);
		}
		Expect(TokenKind::LeftBrace, "expected `{` before enum cases");
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const Token* case_name = Expect(TokenKind::Identifier, "expected enum case name");
			EnumCase     item;
			item.span.begin = case_name == nullptr ? Current().span.begin : case_name->span.begin;
			item.name       = case_name == nullptr ? "<error>" : case_name->text;
			item.name_span  = case_name == nullptr ? Current().span : case_name->span;
			if (Match(TokenKind::Equal))
			{
				item.value = ParseExpression();
			}
			item.span.end = item.value ? item.value->span.end : Previous().span.end;
			enumeration->cases.push_back(std::move(item));
			if (!Match(TokenKind::Comma) && !Match(TokenKind::Semicolon)
			    && !Check(TokenKind::RightBrace))
			{
				Error(Current(), "expected `,` or `}` after enum case");
				Advance();
			}
		}
		const Token* close = Expect(TokenKind::RightBrace, "expected `}` after enum declaration");
		Match(TokenKind::Semicolon);
		enumeration->span =
			SourceSpan::Join(begin, close == nullptr ? Previous().span : close->span);
		auto declaration         = std::make_unique<Decl>();
		declaration->kind        = Decl::Kind::Enum;
		declaration->span        = enumeration->span;
		declaration->enumeration = std::move(enumeration);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseGlobalDeclaration()
	{
		const SourceSpan begin  = Previous().span;
		auto             global = std::make_unique<GlobalDecl>();
		global->type            = ParseType();
		const Token* name       = Expect(TokenKind::Identifier, "expected global constant name");
		global->name            = name == nullptr ? "<error>" : name->text;
		global->name_span       = name == nullptr ? Current().span : name->span;
		Expect(TokenKind::Equal, "expected `=` in global constant declaration");
		global->value       = ParseExpression();
		const Token* end    = Expect(TokenKind::Semicolon, "expected `;` after global constant");
		global->span        = SourceSpan::Join(begin, end == nullptr ? Previous().span : end->span);
		auto declaration    = std::make_unique<Decl>();
		declaration->kind   = Decl::Kind::Global;
		declaration->span   = global->span;
		declaration->global = std::move(global);
		return declaration;
	}

	std::unique_ptr<Decl> Parser::ParseFunctionDeclaration(
		bool is_export,
		bool is_inline,
		bool is_extern
	)
	{
		const SourceSpan begin    = Current().span;
		auto             function = std::make_unique<FunctionDecl>();
		function->is_export       = is_export;
		function->is_inline       = is_inline;
		function->is_extern       = is_extern;

		function->return_type = ParseType();
		const Token* name =
			Expect(TokenKind::Identifier, "expected function name after return type");
		function->name      = name == nullptr ? "<error>" : name->text;
		function->name_span = name == nullptr ? Current().span : name->span;

		Expect(TokenKind::LeftParen, "expected `(` after function name");
		if (!Check(TokenKind::RightParen))
		{
			do
			{
				function->parameters.push_back(ParseParameter());
			}
			while (Match(TokenKind::Comma) && !Check(TokenKind::RightParen));
		}
		Expect(TokenKind::RightParen, "expected `)` after function parameters");
		while (Match(TokenKind::KwRequires))
		{
			function->contracts.push_back(ParseExpression());
			Match(TokenKind::Semicolon);
		}

		if (is_extern)
		{
			const Token* end =
				Expect(TokenKind::Semicolon, "expected `;` after extern function declaration");
			function->span = SourceSpan::Join(begin, end == nullptr ? Previous().span : end->span);
		}
		else
		{
			function->body = ParseBlock();
			function->span =
				SourceSpan::Join(begin, function->body ? function->body->span : Previous().span);
		}

		auto declaration      = std::make_unique<Decl>();
		declaration->kind     = Decl::Kind::Function;
		declaration->span     = function->span;
		declaration->function = std::move(function);
		return declaration;
	}

	TypeSyntax Parser::ParseType()
	{
		const bool   leading_const = Match(TokenKind::KwConst);
		const Token* name          = Expect(TokenKind::Identifier, "expected a type");
		TypeSyntax   type          = TypeSyntax::Named(
            name == nullptr ? "<error>" : name->text,
			name == nullptr ? Current().span : name->span
		);
		bool pending_const = leading_const;
		while (Check(TokenKind::Star) || Check(TokenKind::LeftBracket))
		{
			if (Match(TokenKind::Star))
			{
				TypeSyntax pointer;
				pointer.kind     = TypeSyntax::Kind::Pointer;
				pointer.is_const = pending_const;
				pending_const    = false;
				pointer.element  = std::make_shared<TypeSyntax>(std::move(type));
				pointer.span     = SourceSpan::Join(pointer.element->span, Previous().span);
				type             = std::move(pointer);
				continue;
			}

			Advance();  // `[`.
			const SourceSpan open = Previous().span;
			TypeSyntax       sequence;
			if (Match(TokenKind::RightBracket))
			{
				sequence.kind     = TypeSyntax::Kind::Slice;
				sequence.is_const = pending_const;
				pending_const     = false;
				sequence.element  = std::make_shared<TypeSyntax>(std::move(type));
				sequence.span     = SourceSpan::Join(sequence.element->span, Previous().span);
				type              = std::move(sequence);
				continue;
			}

			const Token* length =
				Expect(TokenKind::Integer, "expected array length or `]` in type");
			std::string       digits = length == nullptr ? "0" : length->text;
			const std::size_t suffix = digits.find_first_not_of("0123456789_");
			if (suffix != std::string::npos)
				digits.resize(suffix);
			digits.erase(std::remove(digits.begin(), digits.end(), '_'), digits.end());
			try
			{
				sequence.array_length = digits.empty() ? 0 : std::stoull(digits);
			}
			catch (...)
			{
				Error(length == nullptr ? Current() : *length, "array length is too large");
				sequence.array_length = 0;
			}
			const Token* close = Expect(TokenKind::RightBracket, "expected `]` after array length");
			sequence.kind      = TypeSyntax::Kind::Array;
			sequence.element   = std::make_shared<TypeSyntax>(std::move(type));
			sequence.span =
				SourceSpan::Join(sequence.element->span, close == nullptr ? open : close->span);
			type = std::move(sequence);
		}
		type.is_const = type.is_const || pending_const;
		return type;
	}

	Parameter Parser::ParseParameter()
	{
		Parameter parameter;
		parameter.span.begin = Current().span.begin;
		bool consumed_qualifier;
		do
		{
			consumed_qualifier = false;
			if (Match(TokenKind::KwNoAlias))
			{
				parameter.noalias  = true;
				consumed_qualifier = true;
			}
			else if (Match(TokenKind::KwOut))
			{
				parameter.out      = true;
				consumed_qualifier = true;
			}
		}
		while (consumed_qualifier);

		parameter.type      = ParseType();
		const Token* name   = Expect(TokenKind::Identifier, "expected parameter name");
		parameter.name      = name == nullptr ? "<error>" : name->text;
		parameter.name_span = name == nullptr ? Current().span : name->span;
		parameter.span.end  = Previous().span.end;
		return parameter;
	}

	std::unique_ptr<Stmt> Parser::ParseBlock()
	{
		const Token* open  = Expect(TokenKind::LeftBrace, "expected `{` to start a block");
		auto         block = std::make_unique<Stmt>(Stmt::Kind::Block);
		block->span.begin  = open == nullptr ? Current().span.begin : open->span.begin;
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			const std::size_t     before    = m_index;
			std::unique_ptr<Stmt> statement = ParseStatement();
			if (statement)
			{
				block->statements.push_back(std::move(statement));
			}
			if (m_index == before)
			{
				Advance();
			}
		}
		const Token* close = Expect(TokenKind::RightBrace, "expected `}` to close block");
		block->span.end    = close == nullptr ? Previous().span.end : close->span.end;
		return block;
	}

	std::unique_ptr<Stmt> Parser::ParseStatement()
	{
		if (Match(TokenKind::KwConst))
			return ParseVariableStatement(true);
		if (Match(TokenKind::KwVar))
			return ParseVariableStatement(false);
		if (Match(TokenKind::KwIf))
			return ParseIfStatement();
		if (Match(TokenKind::KwWhile))
			return ParseWhileStatement();
		if (Match(TokenKind::KwFor))
			return ParseForStatement();
		if (Match(TokenKind::KwGuard))
			return ParseGuardStatement();
		if (Match(TokenKind::KwMatch))
			return ParseMatchStatement();
		if (Match(TokenKind::KwReturn))
			return ParseReturnStatement();
		if (Match(TokenKind::KwBreak))
		{
			auto statement        = std::make_unique<Stmt>(Stmt::Kind::Break);
			statement->span.begin = Previous().span.begin;
			const Token* end      = Expect(TokenKind::Semicolon, "expected `;` after `break`");
			statement->span.end   = end == nullptr ? Previous().span.end : end->span.end;
			return statement;
		}
		if (Match(TokenKind::KwContinue))
		{
			auto statement        = std::make_unique<Stmt>(Stmt::Kind::Continue);
			statement->span.begin = Previous().span.begin;
			const Token* end      = Expect(TokenKind::Semicolon, "expected `;` after `continue`");
			statement->span.end   = end == nullptr ? Previous().span.end : end->span.end;
			return statement;
		}
		if (Check(TokenKind::LeftBrace))
			return ParseBlock();
		if (Match(TokenKind::Semicolon))
		{
			auto statement  = std::make_unique<Stmt>(Stmt::Kind::Expression);
			statement->span = Previous().span;
			return statement;
		}
		return ParseExpressionOrAssignmentStatement();
	}

	std::unique_ptr<Stmt> Parser::ParseVariableStatement(bool is_const)
	{
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::Variable);
		statement->is_const        = is_const;
		statement->type            = ParseType();
		const Token* name          = Expect(TokenKind::Identifier, "expected variable name");
		statement->name            = name == nullptr ? "<error>" : name->text;
		statement->name_span       = name == nullptr ? Current().span : name->span;
		if (Match(TokenKind::Equal))
		{
			statement->expression = ParseExpression();
		}
		else if (is_const)
		{
			Error(Current(), "a `const` declaration requires an initializer");
		}
		const Token* end = Expect(TokenKind::Semicolon, "expected `;` after variable declaration");
		statement->span  = SourceSpan::Join(begin, end == nullptr ? Previous().span : end->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseIfStatement()
	{
		const SourceSpan begin         = Previous().span;
		auto             statement     = std::make_unique<Stmt>(Stmt::Kind::If);
		const bool       parenthesized = Match(TokenKind::LeftParen);
		statement->condition           = ParseExpression();
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after if condition");
		statement->then_branch = ParseBlock();
		if (Match(TokenKind::KwElse))
		{
			if (Match(TokenKind::KwIf))
				statement->else_branch = ParseIfStatement();
			else
				statement->else_branch = ParseBlock();
		}
		statement->span = SourceSpan::Join(
			begin,
			statement->else_branch ? statement->else_branch->span : statement->then_branch->span
		);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseWhileStatement()
	{
		const SourceSpan begin         = Previous().span;
		auto             statement     = std::make_unique<Stmt>(Stmt::Kind::While);
		const bool       parenthesized = Match(TokenKind::LeftParen);
		statement->condition           = ParseExpression();
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after while condition");
		if (Match(TokenKind::KwInvariant))
		{
			statement->invariant = ParseExpression();
		}
		statement->then_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->then_branch->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseForStatement()
	{
		const SourceSpan begin         = Previous().span;
		auto             statement     = std::make_unique<Stmt>(Stmt::Kind::For);
		const bool       parenthesized = Match(TokenKind::LeftParen);
		statement->type                = ParseType();
		const Token* name    = Expect(TokenKind::Identifier, "expected loop variable name");
		statement->name      = name == nullptr ? "<error>" : name->text;
		statement->name_span = name == nullptr ? Current().span : name->span;
		Expect(TokenKind::KwIn, "expected `in` in range-for statement");
		statement->expression = ParseExpression();
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after range-for clause");
		statement->then_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->then_branch->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseGuardStatement()
	{
		const SourceSpan begin         = Previous().span;
		auto             statement     = std::make_unique<Stmt>(Stmt::Kind::Guard);
		const bool       parenthesized = Match(TokenKind::LeftParen);
		statement->condition           = ParseExpression();
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after guard condition");
		Expect(TokenKind::KwElse, "expected `else` after guard condition");
		statement->else_branch = ParseBlock();
		statement->span        = SourceSpan::Join(begin, statement->else_branch->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseMatchStatement()
	{
		const SourceSpan begin         = Previous().span;
		auto             statement     = std::make_unique<Stmt>(Stmt::Kind::Match);
		const bool       parenthesized = Match(TokenKind::LeftParen);
		statement->expression          = ParseExpression();
		if (parenthesized)
			Expect(TokenKind::RightParen, "expected `)` after match value");
		Expect(TokenKind::LeftBrace, "expected `{` before match arms");
		bool saw_wildcard = false;
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			std::unique_ptr<Expr> pattern;
			if (Check(TokenKind::Identifier) && Current().text == "_")
			{
				saw_wildcard = true;
				Advance();
			}
			else
			{
				if (saw_wildcard)
					Error(Current(), "wildcard match arm must be last");
				pattern = ParsePatternExpression();
			}
			Expect(TokenKind::FatArrow, "expected `=>` after match pattern");
			statement->patterns.push_back(std::move(pattern));
			statement->arms.push_back(ParseBlock());
			Match(TokenKind::Comma);
			Match(TokenKind::Semicolon);
		}
		const Token* close = Expect(TokenKind::RightBrace, "expected `}` after match arms");
		statement->span = SourceSpan::Join(begin, close == nullptr ? Previous().span : close->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseReturnStatement()
	{
		const SourceSpan begin     = Previous().span;
		auto             statement = std::make_unique<Stmt>(Stmt::Kind::Return);
		if (!Check(TokenKind::Semicolon))
		{
			statement->expression = ParseExpression();
		}
		const Token* end = Expect(TokenKind::Semicolon, "expected `;` after return statement");
		statement->span  = SourceSpan::Join(begin, end == nullptr ? Previous().span : end->span);
		return statement;
	}

	std::unique_ptr<Stmt> Parser::ParseExpressionOrAssignmentStatement()
	{
		auto expression = ParseExpression();
		if (!expression)
		{
			return nullptr;
		}
		auto statement        = std::make_unique<Stmt>();
		statement->span.begin = expression->span.begin;
		if (IsAssignmentOperator(Current().kind))
		{
			statement->kind       = Stmt::Kind::Assignment;
			statement->operation  = Advance().text;
			statement->condition  = std::move(expression);
			statement->expression = ParseExpression();
		}
		else
		{
			statement->kind       = Stmt::Kind::Expression;
			statement->expression = std::move(expression);
		}
		const Token* end    = Expect(TokenKind::Semicolon, "expected `;` after expression");
		statement->span.end = end == nullptr ? Previous().span.end : end->span.end;
		return statement;
	}

	std::unique_ptr<Expr> Parser::ParseExpression() { return ParseConditional(); }

	std::unique_ptr<Expr> Parser::ParseConditional()
	{
		auto condition = ParseBinary(1);
		if (!condition || !Match(TokenKind::Question))
		{
			return condition;
		}
		auto expression        = std::make_unique<Expr>();
		expression->kind       = Expr::Kind::Conditional;
		expression->span.begin = condition->span.begin;
		expression->first      = std::move(condition);
		expression->second     = ParseExpression();
		Expect(TokenKind::Colon, "expected `:` in conditional expression");
		expression->third = ParseConditional();
		expression->span.end =
			expression->third ? expression->third->span.end : Previous().span.end;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParseBinary(int minimum_precedence)
	{
		auto left = ParseUnary();
		while (left)
		{
			const int precedence = BinaryPrecedence(Current().kind);
			if (precedence < minimum_precedence)
			{
				break;
			}
			const Token operation = Advance();
			auto        right     = ParseBinary(precedence + 1);
			if (!right)
			{
				Error(Current(), "expected expression after binary operator");
				return left;
			}
			auto expression = std::make_unique<Expr>(
				Expr::Kind::Binary,
				SourceSpan::Join(left->span, right->span)
			);
			expression->text   = operation.text;
			expression->first  = std::move(left);
			expression->second = std::move(right);
			left               = std::move(expression);
		}
		return left;
	}

	std::unique_ptr<Expr> Parser::ParseUnary()
	{
		if (Check(TokenKind::Plus) || Check(TokenKind::Minus) || Check(TokenKind::Bang)
		    || Check(TokenKind::Tilde) || Check(TokenKind::Ampersand) || Check(TokenKind::Star))
		{
			const Token operation  = Advance();
			auto        operand    = ParseUnary();
			auto        expression = std::make_unique<Expr>();
			expression->kind       = Expr::Kind::Unary;
			expression->text       = operation.text;
			expression->span =
				operand ? SourceSpan::Join(operation.span, operand->span) : operation.span;
			expression->first = std::move(operand);
			return expression;
		}
		return ParsePostfix();
	}

	std::unique_ptr<Expr> Parser::ParsePostfix()
	{
		auto expression = ParsePrimary();
		while (expression)
		{
			if (Match(TokenKind::LeftParen))
			{
				auto call        = std::make_unique<Expr>();
				call->kind       = Expr::Kind::Call;
				call->span.begin = expression->span.begin;
				call->first      = std::move(expression);
				if (!Check(TokenKind::RightParen))
				{
					do
					{
						call->arguments.push_back(ParseExpression());
					}
					while (Match(TokenKind::Comma) && !Check(TokenKind::RightParen));
				}
				const Token* close =
					Expect(TokenKind::RightParen, "expected `)` after call arguments");
				call->span.end = close == nullptr ? Previous().span.end : close->span.end;
				expression     = std::move(call);
				continue;
			}
			if (Match(TokenKind::LeftBracket))
			{
				auto                  first_index = ParseExpression();
				std::unique_ptr<Expr> index       = std::move(first_index);
				if (Match(TokenKind::DotDot) || Match(TokenKind::DotDotEqual))
				{
					const Token operation = Previous();
					auto        range     = std::make_unique<Expr>();
					range->kind           = Expr::Kind::Range;
					range->text           = operation.text;
					range->first          = std::move(index);
					range->second         = ParseExpression();
					range->span = SourceSpan::Join(range->first->span, range->second->span);
					index       = std::move(range);
				}
				const Token* close   = Expect(TokenKind::RightBracket, "expected `]` after index");
				auto         indexed = std::make_unique<Expr>();
				indexed->kind        = Expr::Kind::Index;
				indexed->span.begin  = expression->span.begin;
				indexed->span.end    = close == nullptr ? Previous().span.end : close->span.end;
				indexed->first       = std::move(expression);
				indexed->second      = std::move(index);
				expression           = std::move(indexed);
				continue;
			}
			if (Match(TokenKind::Dot))
			{
				const Token* member_name =
					Expect(TokenKind::Identifier, "expected member name after `.`");
				auto member  = std::make_unique<Expr>();
				member->kind = Expr::Kind::Member;
				member->span = SourceSpan::Join(
					expression->span,
					member_name == nullptr ? Previous().span : member_name->span
				);
				member->text  = member_name == nullptr ? "<error>" : member_name->text;
				member->first = std::move(expression);
				expression    = std::move(member);
				continue;
			}
			break;
		}
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParsePrimary()
	{
		if (Match(TokenKind::KwLut))
			return ParseLutExpression();
		const Token token = Current();
		Expr::Kind  kind;
		switch (token.kind)
		{
			case TokenKind::Integer: kind = Expr::Kind::Integer; break;
			case TokenKind::KwTrue:
			case TokenKind::KwFalse: kind = Expr::Kind::Bool; break;
			case TokenKind::String: kind = Expr::Kind::String; break;
			case TokenKind::ByteString: kind = Expr::Kind::ByteString; break;
			case TokenKind::ByteCharacter: kind = Expr::Kind::ByteCharacter; break;
			case TokenKind::Identifier: kind = Expr::Kind::Name; break;
			default:
				if (Match(TokenKind::Dot))
				{
					const SourceSpan begin = Previous().span;
					const Token*     name =
						Expect(TokenKind::Identifier, "expected enum case after `.`");
					auto shorthand  = std::make_unique<Expr>();
					shorthand->kind = Expr::Kind::EnumShorthand;
					shorthand->text = name == nullptr ? "<error>" : name->text;
					shorthand->span =
						SourceSpan::Join(begin, name == nullptr ? Previous().span : name->span);
					return shorthand;
				}
				if (Match(TokenKind::LeftParen))
				{
					auto         expression = ParseExpression();
					const Token* close =
						Expect(TokenKind::RightParen, "expected `)` after expression");
					if (expression && close)
						expression->span = SourceSpan::Join(token.span, close->span);
					return expression;
				}
				Error(Current(), "expected an expression");
				if (!AtEnd())
					Advance();
				return nullptr;
		}
		Advance();
		auto expression        = std::make_unique<Expr>(kind, token.span);
		expression->text       = token.text;
		expression->bool_value = token.kind == TokenKind::KwTrue;
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParsePatternExpression()
	{
		auto expression = ParseExpression();
		if (expression && (Match(TokenKind::DotDot) || Match(TokenKind::DotDotEqual)))
		{
			const Token operation = Previous();
			auto        range     = std::make_unique<Expr>(Expr::Kind::Range, expression->span);
			range->text           = operation.text;
			range->first          = std::move(expression);
			range->second         = ParseExpression();
			if (range->second)
				range->span = SourceSpan::Join(range->first->span, range->second->span);
			return range;
		}
		return expression;
	}

	std::unique_ptr<Expr> Parser::ParseLutExpression()
	{
		const SourceSpan begin = Previous().span;
		auto             table = std::make_unique<Expr>(Expr::Kind::Lut, begin);
		Expect(TokenKind::LeftParen, "expected `(` after `lut`");
		Expect(TokenKind::KwDefault, "expected `default` in lookup-table literal");
		Expect(TokenKind::Equal, "expected `=` after lookup-table default");
		table->first = ParseExpression();
		Expect(TokenKind::RightParen, "expected `)` after lookup-table default");
		Expect(TokenKind::LeftBrace, "expected `{` before lookup-table entries");
		while (!AtEnd() && !Check(TokenKind::RightBrace))
		{
			table->arguments.push_back(ParsePatternExpression());
			Expect(TokenKind::FatArrow, "expected `=>` in lookup-table entry");
			table->arguments.push_back(ParsePatternExpression());
			Expect(TokenKind::Semicolon, "expected `;` after lookup-table entry");
		}
		const Token* close = Expect(TokenKind::RightBrace, "expected `}` after lookup table");
		table->span = SourceSpan::Join(begin, close == nullptr ? Previous().span : close->span);
		return table;
	}

	int Parser::BinaryPrecedence(TokenKind kind) const
	{
		switch (kind)
		{
			case TokenKind::OrOr: return 1;
			case TokenKind::AndAnd: return 2;
			case TokenKind::Pipe: return 3;
			case TokenKind::Caret: return 4;
			case TokenKind::Ampersand: return 5;
			case TokenKind::EqualEqual:
			case TokenKind::BangEqual: return 6;
			case TokenKind::Less:
			case TokenKind::LessEqual:
			case TokenKind::Greater:
			case TokenKind::GreaterEqual: return 7;
			case TokenKind::ShiftLeft:
			case TokenKind::ShiftRight: return 8;
			case TokenKind::Plus:
			case TokenKind::Minus: return 9;
			case TokenKind::Star:
			case TokenKind::Slash:
			case TokenKind::Percent: return 10;
			default: return -1;
		}
	}

	bool Parser::IsAssignmentOperator(TokenKind kind) const
	{
		switch (kind)
		{
			case TokenKind::Equal:
			case TokenKind::PlusEqual:
			case TokenKind::MinusEqual:
			case TokenKind::StarEqual:
			case TokenKind::SlashEqual:
			case TokenKind::PercentEqual:
			case TokenKind::AmpersandEqual:
			case TokenKind::PipeEqual:
			case TokenKind::CaretEqual:
			case TokenKind::ShiftLeftEqual:
			case TokenKind::ShiftRightEqual: return true;
			default: return false;
		}
	}
}  // namespace Rhenium::Native
