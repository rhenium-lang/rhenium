#include "Formatter.h"

#include "Lexer.h"

#include <algorithm>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		bool IsWord(TokenKind kind)
		{
			switch (kind)
			{
				case TokenKind::Identifier:
				case TokenKind::Integer:
				case TokenKind::Float:
				case TokenKind::String:
				case TokenKind::ByteString:
				case TokenKind::ByteCharacter:
				case TokenKind::KwModule:
				case TokenKind::KwImport:
				case TokenKind::KwPub:
				case TokenKind::KwExport:
				case TokenKind::KwInline:
				case TokenKind::KwExtern:
				case TokenKind::KwTargetFeature:
				case TokenKind::KwSpec:
				case TokenKind::KwLemma:
				case TokenKind::KwForall:
				case TokenKind::KwEnum:
				case TokenKind::KwStruct:
				case TokenKind::KwUnion:
				case TokenKind::KwType:
				case TokenKind::KwWhere:
				case TokenKind::KwMustUse:
				case TokenKind::KwConst:
				case TokenKind::KwSecret:
				case TokenKind::KwNoAlias:
				case TokenKind::KwOut:
				case TokenKind::KwConsume:
				case TokenKind::KwDefer:
				case TokenKind::KwRequires:
				case TokenKind::KwEnsures:
				case TokenKind::KwModifies:
				case TokenKind::KwReads:
				case TokenKind::KwDecreases:
				case TokenKind::KwInvariant:
				case TokenKind::KwAssert:
				case TokenKind::KwOld:
				case TokenKind::KwIf:
				case TokenKind::KwElse:
				case TokenKind::KwWhile:
				case TokenKind::KwFor:
				case TokenKind::KwIn:
				case TokenKind::KwReturn:
				case TokenKind::KwBreak:
				case TokenKind::KwContinue:
				case TokenKind::KwGoto:
				case TokenKind::KwWrapping:
				case TokenKind::KwUnsafe:
				case TokenKind::KwMatch:
				case TokenKind::KwLut:
				case TokenKind::KwDefault:
				case TokenKind::KwSizeof:
				case TokenKind::KwAlignof:
				case TokenKind::KwTrue:
				case TokenKind::KwFalse:
				case TokenKind::KwNull: return true;
				default: return false;
			}
		}

		bool IsOperator(TokenKind kind)
		{
			switch (kind)
			{
				case TokenKind::Plus:
				case TokenKind::Minus:
				case TokenKind::Star:
				case TokenKind::Slash:
				case TokenKind::Percent:
				case TokenKind::Ampersand:
				case TokenKind::Pipe:
				case TokenKind::Caret:
				case TokenKind::Equal:
				case TokenKind::Less:
				case TokenKind::Greater:
				case TokenKind::PlusEqual:
				case TokenKind::MinusEqual:
				case TokenKind::StarEqual:
				case TokenKind::SlashEqual:
				case TokenKind::PercentEqual:
				case TokenKind::AmpersandEqual:
				case TokenKind::PipeEqual:
				case TokenKind::CaretEqual:
				case TokenKind::ShiftLeftEqual:
				case TokenKind::ShiftRightEqual:
				case TokenKind::EqualEqual:
				case TokenKind::BangEqual:
				case TokenKind::LessEqual:
				case TokenKind::GreaterEqual:
				case TokenKind::AndAnd:
				case TokenKind::OrOr:
				case TokenKind::ShiftLeft:
				case TokenKind::ShiftRight:
				case TokenKind::FatArrow:
				case TokenKind::Question:
				case TokenKind::DotDot:
				case TokenKind::DotDotEqual: return true;
				default: return false;
			}
		}

		bool IsUnaryContext(TokenKind previous)
		{
			return previous == TokenKind::LeftParen || previous == TokenKind::LeftBracket
			    || previous == TokenKind::LeftBrace || previous == TokenKind::RightBrace
			    || previous == TokenKind::Semicolon || previous == TokenKind::Comma
			    || previous == TokenKind::Equal || previous == TokenKind::Colon
			    || IsOperator(previous) || previous == TokenKind::KwReturn
			    || previous == TokenKind::KwAssert || previous == TokenKind::KwRequires
			    || previous == TokenKind::KwEnsures || previous == TokenKind::KwInvariant
			    || previous == TokenKind::KwDecreases || previous == TokenKind::KwWhere
			    || previous == TokenKind::KwDefer || previous == TokenKind::End;
		}

		class Writer
		{
		public:
			void Indent()
			{
				if (!m_line_start)
					return;
				const unsigned spaces = (m_indent + m_continuation_indent) * 4;
				m_output.append(spaces, ' ');
				m_column              += spaces;
				m_continuation_indent  = 0;
				m_line_start           = false;
			}

			void Space()
			{
				if (!m_line_start && !m_output.empty() && m_output.back() != ' '
				    && m_output.back() != '\n')
				{
					m_output.push_back(' ');
					++m_column;
				}
			}

			void Text(std::string_view text)
			{
				Indent();
				m_output.append(text.data(), text.size());
				m_column += static_cast<unsigned>(text.size());
			}

			void NewLine(bool blank = false, unsigned continuation_indent = 0)
			{
				while (!m_output.empty() && m_output.back() == ' ')
				{
					m_output.pop_back();
					if (m_column != 0)
						--m_column;
				}
				if (m_output.empty() || m_output.back() != '\n')
					m_output.push_back('\n');
				if (blank && (m_output.size() < 2 || m_output[m_output.size() - 2] != '\n'))
					m_output.push_back('\n');
				m_line_start          = true;
				m_column              = 0;
				m_continuation_indent = continuation_indent;
			}

			void Comment(std::string_view comment, bool inline_comment)
			{
				if (inline_comment)
					Space();
				else if (!m_line_start)
					NewLine();
				Text(comment);
				NewLine();
			}

			bool     LineStart() const { return m_line_start; }
			unsigned Column() const { return m_column; }
			void     SetContinuationIndent(unsigned indent) { m_continuation_indent = indent; }
			void     IncreaseIndent() { ++m_indent; }
			void     DecreaseIndent()
			{
				if (m_indent != 0)
					--m_indent;
			}
			std::string Finish()
			{
				NewLine();
				return std::move(m_output);
			}

		private:
			std::string m_output;
			unsigned    m_indent              = 0;
			unsigned    m_continuation_indent = 0;
			unsigned    m_column              = 0;
			bool        m_line_start          = true;
		};

		bool ShouldWrapParenthesizedGroup(
			Lexer    lexer,
			unsigned current_column,
			unsigned max_line_length
		)
		{
			unsigned depth       = 0;
			unsigned estimated   = current_column;
			bool     has_content = false;
			for (;;)
			{
				const Token token = lexer.Next();
				if (token.kind == TokenKind::End)
					return false;
				if (token.kind == TokenKind::LeftParen)
					++depth;
				else if (token.kind == TokenKind::RightParen)
				{
					if (depth == 0)
						return has_content && estimated > max_line_length;
					--depth;
				}
				if (depth == 0 && token.leading_trivia.find("//") != std::string_view::npos)
					return true;
				has_content  = true;
				estimated   += static_cast<unsigned>(token.text.size()) + 1;
			}
			return false;
		}

		bool EmitTriviaComments(
			Writer&          writer,
			std::string_view trivia,
			unsigned         brace_depth,
			bool             after_right_brace
		)
		{
			std::size_t index                      = 0;
			bool        saw_newline                = false;
			bool        emitted_standalone_comment = false;
			while (index < trivia.size())
			{
				if (trivia[index] == '\n')
				{
					saw_newline = true;
					++index;
					continue;
				}
				if (index + 1 < trivia.size() && trivia[index] == '/' && trivia[index + 1] == '/')
				{
					const std::size_t end            = trivia.find('\n', index);
					const bool        inline_comment = !saw_newline && !writer.LineStart();
					if (!inline_comment && !emitted_standalone_comment && after_right_brace
					    && brace_depth == 0)
						writer.NewLine(true);
					else if (!inline_comment && !writer.LineStart())
						writer.NewLine(false);
					writer.Comment(
						trivia.substr(
							index,
							end == std::string_view::npos ? trivia.size() - index : end - index
						),
						inline_comment
					);
					if (saw_newline)
						emitted_standalone_comment = true;
					saw_newline = true;
					index       = end == std::string_view::npos ? trivia.size() : end + 1;
					continue;
				}
				if (index + 1 < trivia.size() && trivia[index] == '/' && trivia[index + 1] == '*')
				{
					const std::size_t close = trivia.find("*/", index + 2);
					const std::size_t end =
						close == std::string_view::npos ? trivia.size() : close + 2;
					const bool inline_comment = !saw_newline && !writer.LineStart();
					if (!inline_comment && !emitted_standalone_comment && after_right_brace
					    && brace_depth == 0)
						writer.NewLine(true);
					else if (!inline_comment && !writer.LineStart())
						writer.NewLine(false);
					writer.Comment(trivia.substr(index, end - index), inline_comment);
					if (saw_newline)
						emitted_standalone_comment = true;
					saw_newline = true;
					index       = end;
					continue;
				}
				++index;
			}
			return emitted_standalone_comment;
		}

		void CollectExpressionTypeSpans(const Expr* expression, std::vector<SourceSpan>& spans)
		{
			if (!expression)
				return;
			if (expression->type_operand)
				spans.push_back(expression->type_operand->span);
			CollectExpressionTypeSpans(expression->first.get(), spans);
			CollectExpressionTypeSpans(expression->second.get(), spans);
			CollectExpressionTypeSpans(expression->third.get(), spans);
			for (const auto& argument: expression->arguments)
				CollectExpressionTypeSpans(argument.get(), spans);
			for (const auto& item: expression->initializers)
				CollectExpressionTypeSpans(item.value.get(), spans);
		}

		struct InlineBraces
		{
			std::vector<std::size_t> left;
			std::vector<std::size_t> right;
		};

		void CollectExpressionInlineBraces(
			std::string_view source,
			const Expr*      expression,
			InlineBraces&    braces
		)
		{
			if (!expression)
				return;
			if (expression->kind == Expr::Kind::CompoundLiteral)
			{
				std::size_t left_begin =
					expression->type_operand ? expression->type_operand->span.end.offset
					                         : expression->span.begin.offset;
				while (left_begin < source.size() && source[left_begin] != '{'
				       && left_begin < expression->span.end.offset)
					++left_begin;
				// Keep multi-line array/table initializers multi-line instead of
				// collapsing 256-entry lookup tables onto a single massive line.
				const std::size_t end_off =
					std::min<std::size_t>(expression->span.end.offset, source.size());
				const bool has_newline =
					left_begin < end_off
					&& source.substr(left_begin, end_off - left_begin).find('\n')
					       != std::string_view::npos;
				const bool keep_multiline = has_newline && expression->initializers.size() > 8;
				if (!keep_multiline)
				{
					if (left_begin < source.size() && source[left_begin] == '{')
						braces.left.push_back(left_begin);
					if (expression->span.end.offset > 0)
						braces.right.push_back(expression->span.end.offset - 1);
				}
			}
			CollectExpressionInlineBraces(source, expression->first.get(), braces);
			CollectExpressionInlineBraces(source, expression->second.get(), braces);
			CollectExpressionInlineBraces(source, expression->third.get(), braces);
			for (const auto& argument: expression->arguments)
				CollectExpressionInlineBraces(source, argument.get(), braces);
			for (const auto& item: expression->initializers)
				CollectExpressionInlineBraces(source, item.value.get(), braces);
		}

		void CollectStatementInlineBraces(
			std::string_view source,
			const Stmt*      statement,
			InlineBraces&    braces
		)
		{
			if (!statement)
				return;
			CollectExpressionInlineBraces(source, statement->array_extent.get(), braces);
			CollectExpressionInlineBraces(source, statement->expression.get(), braces);
			CollectExpressionInlineBraces(source, statement->condition.get(), braces);
			for (const auto& invariant: statement->invariants)
				CollectExpressionInlineBraces(source, invariant.get(), braces);
			CollectExpressionInlineBraces(source, statement->decreases.get(), braces);
			for (const auto& pattern: statement->patterns)
				CollectExpressionInlineBraces(source, pattern.get(), braces);
			for (const auto& child: statement->statements)
				CollectStatementInlineBraces(source, child.get(), braces);
			for (const auto& arm: statement->arms)
				CollectStatementInlineBraces(source, arm.get(), braces);
			CollectStatementInlineBraces(source, statement->initializer.get(), braces);
			CollectStatementInlineBraces(source, statement->iteration.get(), braces);
			CollectStatementInlineBraces(source, statement->then_branch.get(), braces);
			CollectStatementInlineBraces(source, statement->else_branch.get(), braces);
		}

		InlineBraces CollectInlineBraces(std::string_view source, const Module& module)
		{
			InlineBraces braces;
			for (const auto& declaration: module.declarations)
			{
				if (declaration->function)
				{
					for (const auto& contract: declaration->function->contracts)
						CollectExpressionInlineBraces(source, contract.get(), braces);
					for (const auto& ensure: declaration->function->ensures)
						CollectExpressionInlineBraces(source, ensure.get(), braces);
					CollectStatementInlineBraces(source, declaration->function->body.get(), braces);
				}
				if (declaration->global)
					CollectExpressionInlineBraces(source, declaration->global->value.get(), braces);
				if (declaration->structure)
					for (const auto& invariant: declaration->structure->invariants)
						CollectExpressionInlineBraces(source, invariant.get(), braces);
			}
			std::sort(braces.left.begin(), braces.left.end());
			std::sort(braces.right.begin(), braces.right.end());
			return braces;
		}

		void CollectStatementTypeSpans(const Stmt* statement, std::vector<SourceSpan>& spans)
		{
			if (!statement)
				return;
			if (statement->kind == Stmt::Kind::Variable || statement->kind == Stmt::Kind::RangeFor)
				spans.push_back(statement->type.span);
			CollectExpressionTypeSpans(statement->array_extent.get(), spans);
			CollectExpressionTypeSpans(statement->expression.get(), spans);
			CollectExpressionTypeSpans(statement->condition.get(), spans);
			for (const auto& invariant: statement->invariants)
				CollectExpressionTypeSpans(invariant.get(), spans);
			CollectExpressionTypeSpans(statement->decreases.get(), spans);
			for (const auto& pattern: statement->patterns)
				CollectExpressionTypeSpans(pattern.get(), spans);
			for (const auto& child: statement->statements)
				CollectStatementTypeSpans(child.get(), spans);
			for (const auto& arm: statement->arms)
				CollectStatementTypeSpans(arm.get(), spans);
			CollectStatementTypeSpans(statement->initializer.get(), spans);
			CollectStatementTypeSpans(statement->iteration.get(), spans);
			CollectStatementTypeSpans(statement->then_branch.get(), spans);
			CollectStatementTypeSpans(statement->else_branch.get(), spans);
		}

		void CollectLabelColons(const Stmt* statement, std::vector<std::size_t>& offsets)
		{
			if (statement == nullptr)
				return;
			if (statement->kind == Stmt::Kind::Label)
				offsets.push_back(statement->span.end.offset);
			for (const auto& child: statement->statements)
				CollectLabelColons(child.get(), offsets);
			for (const auto& arm: statement->arms)
				CollectLabelColons(arm.get(), offsets);
			CollectLabelColons(statement->initializer.get(), offsets);
			CollectLabelColons(statement->iteration.get(), offsets);
			CollectLabelColons(statement->then_branch.get(), offsets);
			CollectLabelColons(statement->else_branch.get(), offsets);
		}

		std::vector<SourceSpan> CollectTypeSpans(const Module& module)
		{
			std::vector<SourceSpan> spans;
			for (const auto& declaration: module.declarations)
			{
				if (declaration->function)
				{
					spans.push_back(declaration->function->return_type.span);
					for (const Parameter& parameter: declaration->function->parameters)
						spans.push_back(parameter.type.span);
					for (const auto& contract: declaration->function->contracts)
						CollectExpressionTypeSpans(contract.get(), spans);
					for (const auto& ensure: declaration->function->ensures)
						CollectExpressionTypeSpans(ensure.get(), spans);
					CollectExpressionTypeSpans(declaration->function->decreases.get(), spans);
					CollectStatementTypeSpans(declaration->function->body.get(), spans);
				}
				if (declaration->global)
				{
					spans.push_back(declaration->global->type.span);
					CollectExpressionTypeSpans(declaration->global->value.get(), spans);
				}
				if (declaration->enumeration)
					spans.push_back(declaration->enumeration->underlying_type.span);
				if (declaration->structure)
				{
					for (const StructField& field: declaration->structure->fields)
						spans.push_back(field.type.span);
					for (const auto& invariant: declaration->structure->invariants)
						CollectExpressionTypeSpans(invariant.get(), spans);
				}
				if (declaration->tagged_union)
				{
					for (const UnionVariant& variant: declaration->tagged_union->variants)
						spans.push_back(variant.type.span);
				}
				if (declaration->type_alias)
				{
					spans.push_back(declaration->type_alias->base_type.span);
					CollectExpressionTypeSpans(declaration->type_alias->predicate.get(), spans);
				}
			}
			return spans;
		}

		std::vector<std::size_t> CollectLabelColons(const Module& module)
		{
			std::vector<std::size_t> offsets;
			for (const auto& declaration: module.declarations)
				if (declaration->function)
					CollectLabelColons(declaration->function->body.get(), offsets);
			std::sort(offsets.begin(), offsets.end());
			return offsets;
		}

		const FunctionDecl* ConsumeFunctionBody(
			const Module& module,
			std::size_t&  declaration_index,
			std::size_t   brace_offset
		)
		{
			while (declaration_index < module.declarations.size())
			{
				const auto& declaration = module.declarations[declaration_index];
				if (!declaration->function || !declaration->function->body)
				{
					++declaration_index;
					continue;
				}
				const FunctionDecl& function   = *declaration->function;
				const std::size_t   body_brace = function.body->span.begin.offset;
				if (body_brace < brace_offset)
				{
					++declaration_index;
					continue;
				}
				if (body_brace != brace_offset)
					return nullptr;
				++declaration_index;
				return &function;
			}
			return nullptr;
		}

		std::vector<SourceSpan> MergeTypeSpans(std::vector<SourceSpan> spans)
		{
			std::sort(
				spans.begin(),
				spans.end(),
				[](const SourceSpan& left, const SourceSpan& right)
				{
					return left.begin.offset < right.begin.offset
					    || (left.begin.offset == right.begin.offset
					        && left.end.offset > right.end.offset);
				}
			);
			std::vector<SourceSpan> merged;
			merged.reserve(spans.size());
			for (const SourceSpan& span: spans)
			{
				if (merged.empty() || span.begin.offset > merged.back().end.offset)
					merged.push_back(span);
				else if (span.end.offset > merged.back().end.offset)
					merged.back().end = span.end;
			}
			return merged;
		}

		bool IsInType(
			const Token&                   token,
			const std::vector<SourceSpan>& spans,
			std::size_t&                   cursor
		)
		{
			while (cursor < spans.size() && spans[cursor].end.offset <= token.span.begin.offset)
				++cursor;
			return cursor < spans.size() && token.span.begin.offset >= spans[cursor].begin.offset
			    && token.span.end.offset <= spans[cursor].end.offset;
		}

		struct ParenthesisLayout
		{
			bool wrapped    = false;
			bool for_header = false;
		};
	}  // namespace

	std::string Formatter::Format(
		std::string_view source,
		const Module&    module,
		unsigned         max_line_length
	) const
	{
		Writer                         writer;
		Lexer                          lexer(source);
		const std::vector<SourceSpan>  type_spans           = MergeTypeSpans(CollectTypeSpans(module));
		const std::vector<std::size_t> label_colons         = CollectLabelColons(module);
		const InlineBraces             inline_braces        = CollectInlineBraces(source, module);
		std::vector<bool>              brace_is_inline;
		std::size_t                    type_span_cursor     = 0;
		TokenKind                      previous             = TokenKind::End;
		bool                           previous_in_type     = false;
		bool                           previous_inline_brace = false;
		bool                           previous_parenthesis_wrapped = false;
		unsigned                       brace_depth          = 0;
		unsigned                       bracket_depth        = 0;
		unsigned                       pending_conditionals = 0;
		bool                           cxx_export_plus_plus = false;
		std::vector<ParenthesisLayout> parentheses;
		unsigned                       wrapped_depth = 0;
		std::size_t                    function_body_declaration = 0;
		for (;;)
		{
			const Token token = lexer.Next();
			const bool  emitted_standalone_comment = EmitTriviaComments(
                writer,
                token.leading_trivia,
                brace_depth,
                previous == TokenKind::RightBrace
            );
			if (token.kind == TokenKind::End)
				break;
			const bool in_type = IsInType(token, type_spans, type_span_cursor);
			if (token.kind == TokenKind::Identifier && token.text == "c"
			    && previous == TokenKind::KwExport)
			{
				Lexer       lookahead = lexer;
				const Token next      = lookahead.Next();
				if (next.kind == TokenKind::PlusPlus)
					cxx_export_plus_plus = true;
			}
			if (token.kind == TokenKind::PlusPlus || token.kind == TokenKind::MinusMinus)
			{
				writer.Text(token.text);
				if (token.kind == TokenKind::PlusPlus && cxx_export_plus_plus)
				{
					cxx_export_plus_plus = false;
					writer.Space();
				}
				previous         = token.kind;
				previous_in_type = false;
				continue;
			}

			if (token.kind == TokenKind::RightBrace)
			{
				const bool is_inline = !brace_is_inline.empty() && brace_is_inline.back();
				if (!brace_is_inline.empty())
					brace_is_inline.pop_back();
				if (is_inline)
				{
					if (previous != TokenKind::LeftBrace)
						writer.Space();
					writer.Text("}");
					previous              = token.kind;
					previous_inline_brace = true;
					previous_in_type      = false;
					continue;
				}
				if (!writer.LineStart())
					writer.NewLine();
				writer.DecreaseIndent();
				if (brace_depth != 0)
					--brace_depth;
				writer.Text("}");
				previous              = token.kind;
				previous_inline_brace = false;
				previous_in_type      = false;
				continue;
			}
			if (token.kind == TokenKind::LeftBrace)
			{
				const bool is_inline = std::binary_search(
					inline_braces.left.begin(),
					inline_braces.left.end(),
					token.span.begin.offset
				);
				if (is_inline)
				{
					if (previous == TokenKind::KwReturn
					    || (previous == TokenKind::LeftBrace && previous_inline_brace))
						writer.Space();
					writer.Text("{");
					Lexer       lookahead = lexer;
					const Token next      = lookahead.Next();
					if (next.kind != TokenKind::RightBrace)
						writer.Space();
					brace_is_inline.push_back(true);
					previous              = token.kind;
					previous_inline_brace = true;
					previous_in_type      = false;
					continue;
				}
				const FunctionDecl* function_body =
					ConsumeFunctionBody(module, function_body_declaration, token.span.begin.offset);
				const bool separate_function_body =
					function_body
					&& (previous_parenthesis_wrapped || !function_body->contracts.empty()
					    || !function_body->ensures.empty() || function_body->has_modifies
					    || function_body->has_reads || function_body->decreases
					    || function_body->stack_limit.has_value());
				if (separate_function_body && !writer.LineStart())
					writer.NewLine();
				else
					writer.Space();
				writer.Text("{");
				writer.NewLine();
				writer.IncreaseIndent();
				++brace_depth;
				brace_is_inline.push_back(false);
				previous              = token.kind;
				previous_inline_brace = false;
				previous_in_type      = false;
				continue;
			}
			if (previous == TokenKind::RightBrace && !previous_inline_brace)
			{
				if (token.kind == TokenKind::KwElse)
					writer.Space();
				else if (token.kind == TokenKind::Semicolon)
				{
					writer.Text(";");
					writer.NewLine();
					previous = token.kind;
					continue;
				}
				else if (!emitted_standalone_comment)
					writer.NewLine(brace_depth == 0);
			}
			previous_inline_brace = false;
			if (token.kind == TokenKind::Semicolon)
			{
				writer.Text(";");
				if (!parentheses.empty() && parentheses.back().for_header)
				{
					Lexer       lookahead = lexer;
					const Token next      = lookahead.Next();
					if (next.kind == TokenKind::Semicolon || next.kind == TokenKind::RightParen)
					{
						// Keep empty C-style for clauses compact: `for (;;)`.
					}
					else if (parentheses.back().wrapped)
						writer.NewLine(false, wrapped_depth);
					else
						writer.Space();
				}
				else
					writer.NewLine();
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Comma)
			{
				writer.Text(",");
				if (!parentheses.empty() && parentheses.back().wrapped)
					writer.NewLine(false, wrapped_depth);
				else
					writer.Space();
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Dot)
			{
				if (previous == TokenKind::KwReturn)
					writer.Space();
				writer.Text(".");
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Colon)
			{
				if (std::binary_search(
						label_colons.begin(),
						label_colons.end(),
						token.span.end.offset
					))
				{
					writer.Text(":");
					writer.NewLine();
					previous = token.kind;
					continue;
				}
				if (pending_conditionals != 0)
				{
					writer.Space();
					--pending_conditionals;
				}
				writer.Text(":");
				writer.Space();
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::LeftParen)
			{
				const bool for_header = previous == TokenKind::KwFor;
				if (previous == TokenKind::KwIf || previous == TokenKind::KwWhile
				    || previous == TokenKind::KwFor || previous == TokenKind::KwMatch
				    || previous == TokenKind::KwReturn || previous == TokenKind::KwForall)
					writer.Space();
				writer.Text("(");
				const bool wrap =
					ShouldWrapParenthesizedGroup(lexer, writer.Column(), max_line_length);
				parentheses.push_back(ParenthesisLayout{wrap, for_header});
				if (wrap)
				{
					++wrapped_depth;
					writer.NewLine(false, wrapped_depth);
				}
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::RightParen)
			{
				if (!parentheses.empty())
				{
					const ParenthesisLayout layout = parentheses.back();
					parentheses.pop_back();
					previous_parenthesis_wrapped = layout.wrapped;
					if (layout.wrapped)
					{
						if (wrapped_depth != 0)
							--wrapped_depth;
						if (!writer.LineStart())
							writer.NewLine(false, wrapped_depth);
						else
							writer.SetContinuationIndent(wrapped_depth);
					}
				}
				writer.Text(token.text);
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::KwRequires || token.kind == TokenKind::KwEnsures
			    || token.kind == TokenKind::KwModifies || token.kind == TokenKind::KwReads
			    || token.kind == TokenKind::KwDecreases || token.kind == TokenKind::KwInvariant
			    || (brace_depth == 0 && token.kind == TokenKind::Identifier
			        && token.text == "stack_limit"))
			{
				if (!writer.LineStart())
					writer.NewLine();
				writer.Text(token.text);
				Lexer       lookahead = lexer;
				const Token next      = lookahead.Next();
				if (next.kind != TokenKind::Semicolon)
					writer.Space();
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::LeftBracket || token.kind == TokenKind::RightBracket)
			{
				if (token.kind == TokenKind::LeftBracket)
					++bracket_depth;
				else if (bracket_depth != 0)
					--bracket_depth;
				writer.Text(token.text);
				previous         = token.kind;
				previous_in_type = in_type;
				continue;
			}
			if (token.kind == TokenKind::Bang || token.kind == TokenKind::Tilde
			    || ((token.kind == TokenKind::Minus || token.kind == TokenKind::Plus
			         || token.kind == TokenKind::Star || token.kind == TokenKind::Ampersand)
			        && IsUnaryContext(previous)))
			{
				if (previous == TokenKind::KwReturn || previous == TokenKind::KwAssert
				    || previous == TokenKind::KwRequires || previous == TokenKind::KwEnsures
				    || previous == TokenKind::KwInvariant || previous == TokenKind::KwDecreases
				    || previous == TokenKind::KwWhere || previous == TokenKind::KwDefer)
					writer.Space();
				writer.Text(token.text);
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Star && in_type && bracket_depth == 0)
			{
				writer.Text(token.text);
				previous         = token.kind;
				previous_in_type = true;
				continue;
			}
			if ((token.kind == TokenKind::DotDot || token.kind == TokenKind::DotDotEqual)
			    && bracket_depth > 0)
			{
				writer.Text(token.text);
				previous = token.kind;
				continue;
			}
			if (IsOperator(token.kind))
			{
				writer.Space();
				writer.Text(token.text);
				writer.Space();
				if (token.kind == TokenKind::Question)
					++pending_conditionals;
				previous = token.kind;
				continue;
			}
			if ((IsWord(previous) || previous == TokenKind::RightParen) && IsWord(token.kind))
				writer.Space();
			if (previous_in_type && !in_type && IsWord(token.kind))
				writer.Space();
			writer.Text(token.text);
			previous         = token.kind;
			previous_in_type = in_type;
		}
		return writer.Finish();
	}
}  // namespace Rhenium
