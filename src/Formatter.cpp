#include "Formatter.h"

#include "Lexer.h"

#include <algorithm>
#include <optional>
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
			    || previous == TokenKind::KwDefer || previous == TokenKind::KwIf
			    || previous == TokenKind::KwWhile || previous == TokenKind::KwMatch
			    || previous == TokenKind::End;
		}

		bool TokensWouldFuse(TokenKind prev, TokenKind cur)
		{
			if (prev == TokenKind::Minus && (cur == TokenKind::Minus || cur == TokenKind::MinusMinus
			                                 || cur == TokenKind::Equal || cur == TokenKind::MinusEqual))
				return true;
			if (prev == TokenKind::Plus && (cur == TokenKind::Plus || cur == TokenKind::PlusPlus
			                                || cur == TokenKind::Equal || cur == TokenKind::PlusEqual))
				return true;
			if (prev == TokenKind::Bang && (cur == TokenKind::Equal || cur == TokenKind::EqualEqual))
				return true;
			if (prev == TokenKind::Ampersand
			    && (cur == TokenKind::Ampersand || cur == TokenKind::AndAnd || cur == TokenKind::Equal))
				return true;
			if (prev == TokenKind::Pipe
			    && (cur == TokenKind::Pipe || cur == TokenKind::OrOr || cur == TokenKind::Equal))
				return true;
			if (prev == TokenKind::Slash && (cur == TokenKind::Slash || cur == TokenKind::Star))
				return true;
			if (prev == TokenKind::Dot && (cur == TokenKind::Dot || cur == TokenKind::DotDot
			                               || cur == TokenKind::DotDotEqual))
				return true;
			if (prev == TokenKind::Integer && cur == TokenKind::Dot)
				return true;
			if (prev == TokenKind::Float
			    && (cur == TokenKind::Dot || cur == TokenKind::DotDot
			        || cur == TokenKind::DotDotEqual))
				return true;
			return false;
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

			bool IsDocCommentText(std::string_view comment) const
			{
				return comment.size() >= 3 && comment[0] == '/' && comment[1] == '/'
				    && (comment[2] == '!'
				        || (comment[2] == '/' && (comment.size() == 3 || comment[3] != '/')));
			}

			void Comment(std::string_view comment, bool inline_comment)
			{
				if (inline_comment)
					Space();
				else if (!m_line_start)
					NewLine();
				if (!inline_comment && IsDocCommentText(comment))
				{
					// Preserve trailing spaces inside standalone `///` / `//!` doc lines
					// (e.g. Markdown two-space hard line breaks).
					Text(comment);
					m_output.push_back('\n');
					m_line_start          = true;
					m_column              = 0;
					m_continuation_indent = 0;
					return;
				}
				if (comment.find('\r') != std::string_view::npos)
				{
					std::string normalized;
					normalized.reserve(comment.size());
					for (std::size_t ci = 0; ci < comment.size(); ++ci)
					{
						if (comment[ci] == '\r')
						{
							if (ci + 1 < comment.size() && comment[ci + 1] == '\n')
								++ci;
							normalized.push_back('\n');
						}
						else
							normalized.push_back(comment[ci]);
					}
					Text(normalized);
					NewLine();
					return;
				}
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

		struct ParenMetrics
		{
			unsigned estimated_width  = 0;
			bool     has_content      = false;
			bool     has_line_comment = false;
		};

		// Single O(N) pass over pre-lexed tokens computing matching paren widths and comment flags.
		std::vector<ParenMetrics> ComputeParenMetrics(const std::vector<Token>& tokens)
		{
			std::vector<ParenMetrics> metrics(tokens.size());
			std::vector<std::size_t>  stack;
			for (std::size_t i = 0; i < tokens.size(); ++i)
			{
				const Token& tok = tokens[i];
				if (tok.kind == TokenKind::End)
					break;
				if (!stack.empty())
				{
					ParenMetrics& top = metrics[stack.back()];
					if (tok.kind != TokenKind::RightParen)
					{
						top.has_content      = true;
						top.estimated_width += static_cast<unsigned>(tok.text.size()) + 1u;
						if (tok.leading_trivia.find("//") != std::string_view::npos)
							top.has_line_comment = true;
					}
				}
				if (tok.kind == TokenKind::LeftParen)
				{
					stack.push_back(i);
				}
				else if (tok.kind == TokenKind::RightParen && !stack.empty())
				{
					const std::size_t open_idx = stack.back();
					stack.pop_back();
					if (!stack.empty())
					{
						ParenMetrics& parent = metrics[stack.back()];
						parent.has_content   = true;
						parent.estimated_width +=
							metrics[open_idx].estimated_width + 1u;
					}
				}
			}
			return metrics;
		}

		constexpr bool IsHorizontalTriviaSpace(char c) noexcept
		{
			return c == ' ' || c == '\t' || c == '\f' || c == '\v';
		}

		bool IsDocCommentSlice(std::string_view comment)
		{
			return comment.size() >= 3 && comment[0] == '/' && comment[1] == '/'
			    && (comment[2] == '!'
			        || (comment[2] == '/' && (comment.size() == 3 || comment[3] != '/')));
		}

		std::size_t FindLineBreakPos(std::string_view text, std::size_t start)
		{
			for (std::size_t i = start; i < text.size(); ++i)
				if (text[i] == '\n' || text[i] == '\r')
					return i;
			return std::string_view::npos;
		}

		std::size_t SkipSingleLineBreak(std::string_view text, std::size_t pos)
		{
			if (pos >= text.size())
				return text.size();
			if (text[pos] == '\r')
			{
				++pos;
				if (pos < text.size() && text[pos] == '\n')
					++pos;
				return pos;
			}
			if (text[pos] == '\n')
				return pos + 1;
			return pos;
		}

		// Emit any same-line trailing comment(s) at the front of `trivia` (before the first
		// line break) and advance `trivia` past them. Keeps `/* note */ /// trailing` on the
		// same physical line so trailing `///` never turns into a standalone doc comment.
		bool EmitSameLineTrailingComment(
			Writer&           writer,
			std::string_view& trivia,
			bool              is_eof = false
		)
		{
			std::size_t i = 0;
			while (i < trivia.size() && IsHorizontalTriviaSpace(trivia[i]))
				++i;
			if (i + 1 < trivia.size() && trivia[i] == '/' && trivia[i + 1] == '/')
			{
				const std::size_t lb  = FindLineBreakPos(trivia, i);
				const std::size_t end = lb == std::string_view::npos ? trivia.size() : lb;
				writer.Comment(trivia.substr(i, end - i), true);
				trivia = lb == std::string_view::npos ? std::string_view{}
				                                      : trivia.substr(SkipSingleLineBreak(trivia, lb));
				return true;
			}
			if (i + 1 < trivia.size() && trivia[i] == '/' && trivia[i + 1] == '*')
			{
				// Scan all comments remaining on this physical line before the first line break.
				std::size_t scan = i;
				std::size_t last_end = i;
				bool        has_newline_inside = false;
				while (scan < trivia.size())
				{
					while (scan < trivia.size() && IsHorizontalTriviaSpace(trivia[scan]))
						++scan;
					if (scan >= trivia.size())
						break;
					if (trivia[scan] == '\n' || trivia[scan] == '\r')
						break;
					if (scan + 1 < trivia.size() && trivia[scan] == '/' && trivia[scan + 1] == '*')
					{
						const std::size_t close = trivia.find("*/", scan + 2);
						const std::size_t end =
							close == std::string_view::npos ? trivia.size() : close + 2;
						if (FindLineBreakPos(trivia.substr(scan, end - scan), 0)
						    != std::string_view::npos)
							has_newline_inside = true;
						last_end = end;
						scan     = end;
						continue;
					}
					if (scan + 1 < trivia.size() && trivia[scan] == '/' && trivia[scan + 1] == '/')
					{
						const std::size_t lb = FindLineBreakPos(trivia, scan);
						last_end             = lb == std::string_view::npos ? trivia.size() : lb;
						scan                 = last_end;
						break;
					}
					break;
				}
				const bool ends_line =
					(scan < trivia.size() && (trivia[scan] == '\n' || trivia[scan] == '\r'))
					|| (is_eof && scan == trivia.size());
				if (ends_line && !has_newline_inside && last_end > i)
				{
					writer.Comment(trivia.substr(i, last_end - i), true);
					trivia = scan < trivia.size()
					           ? trivia.substr(SkipSingleLineBreak(trivia, scan))
					           : std::string_view{};
					return true;
				}
			}
			return false;
		}

		bool EmitTriviaComments(
			Writer&                    writer,
			std::string_view           trivia,
			unsigned                   brace_depth,
			bool                       after_right_brace,
			std::optional<std::size_t> module_doc_offset = std::nullopt
		)
		{
			std::size_t index                      = 0;
			bool        saw_newline                = false;
			bool        emitted_standalone_comment = false;
			bool        emitted_leading_comment    = false;
			bool        emitted_doc_comment        = false;
			bool        pending_block_eol          = false;
			unsigned    blank_lines_after_comment  = 0;
			while (index < trivia.size())
			{
				if (trivia[index] == '\n' || trivia[index] == '\r')
				{
					index       = SkipSingleLineBreak(trivia, index);
					saw_newline = true;
					if (pending_block_eol)
						pending_block_eol = false;
					else if (emitted_doc_comment || emitted_leading_comment)
						++blank_lines_after_comment;
					continue;
				}
				if (index + 1 < trivia.size() && trivia[index] == '/' && trivia[index + 1] == '/')
				{
					std::size_t end = index + 2;
					while (end < trivia.size() && trivia[end] != '\n' && trivia[end] != '\r')
						++end;
					const std::string_view comment        = trivia.substr(index, end - index);
					const bool             inline_comment = !saw_newline && !writer.LineStart();
					const bool             preserve_blank =
						!inline_comment && blank_lines_after_comment > 0
						&& (emitted_doc_comment
						    || (emitted_leading_comment && module_doc_offset
						        && index <= *module_doc_offset));
					if (preserve_blank)
						writer.NewLine(true);
					else if (!inline_comment && !emitted_standalone_comment && after_right_brace
					         && brace_depth == 0)
						writer.NewLine(true);
					else if (!inline_comment && !writer.LineStart())
						writer.NewLine(false);
					writer.Comment(comment, inline_comment);
					if (saw_newline)
						emitted_standalone_comment = true;
					emitted_leading_comment   = !inline_comment;
					emitted_doc_comment       = !inline_comment && IsDocCommentSlice(comment);
					pending_block_eol         = false;
					blank_lines_after_comment = 0;
					saw_newline               = true;
					index                     = SkipSingleLineBreak(trivia, end);
					continue;
				}
				if (index + 1 < trivia.size() && trivia[index] == '/' && trivia[index + 1] == '*')
				{
					const std::size_t close = trivia.find("*/", index + 2);
					const std::size_t end =
						close == std::string_view::npos ? trivia.size() : close + 2;
					const bool inline_comment = !saw_newline && !writer.LineStart();
					const bool preserve_blank =
						!inline_comment && blank_lines_after_comment > 0
						&& (emitted_doc_comment
						    || (emitted_leading_comment && module_doc_offset
						        && index < *module_doc_offset));
					if (preserve_blank)
						writer.NewLine(true);
					else if (!inline_comment && !emitted_standalone_comment && after_right_brace
					         && brace_depth == 0)
						writer.NewLine(true);
					else if (!inline_comment && !writer.LineStart())
						writer.NewLine(false);
					// Keep consecutive same-line block comments and any trailing `//` comment on
					// the same physical line together (e.g. `/* A */ /* B */ /// trailing`) so a
					// trailing `///` or `//!` never turns into a standalone doc comment.
					std::size_t combined_end           = end;
					bool        ends_with_line_comment = false;
					for (;;)
					{
						std::size_t look = combined_end;
						while (look < trivia.size() && IsHorizontalTriviaSpace(trivia[look]))
							++look;
						if (look + 1 < trivia.size() && trivia[look] == '/'
						    && trivia[look + 1] == '*')
						{
							const std::size_t next_close = trivia.find("*/", look + 2);
							combined_end = next_close == std::string_view::npos ? trivia.size()
							                                                    : next_close + 2;
							if (next_close == std::string_view::npos)
								break;
							continue;
						}
						if (look + 1 < trivia.size() && trivia[look] == '/'
						    && trivia[look + 1] == '/')
						{
							const std::size_t lb   = FindLineBreakPos(trivia, look + 2);
							combined_end           = lb == std::string_view::npos ? trivia.size() : lb;
							ends_with_line_comment = true;
						}
						break;
					}
					writer.Comment(trivia.substr(index, combined_end - index), inline_comment);
					if (saw_newline)
						emitted_standalone_comment = true;
					emitted_leading_comment   = !inline_comment;
					emitted_doc_comment       = false;
					pending_block_eol         = !ends_with_line_comment;
					blank_lines_after_comment = 0;
					saw_newline               = true;
					index                     = ends_with_line_comment
					                              ? SkipSingleLineBreak(trivia, combined_end)
					                              : combined_end;
					continue;
				}
				++index;
			}
			if (emitted_doc_comment && blank_lines_after_comment > 0)
				writer.NewLine(true);
			return emitted_standalone_comment;
		}

		void CollectTypeSyntaxSpans(const TypeSyntax& type, std::vector<SourceSpan>& spans);

		void CollectExpressionTypeSpans(const Expr* expression, std::vector<SourceSpan>& spans)
		{
			if (!expression)
				return;
			if (expression->type_operand)
				CollectTypeSyntaxSpans(*expression->type_operand, spans);
			CollectExpressionTypeSpans(expression->first.get(), spans);
			CollectExpressionTypeSpans(expression->second.get(), spans);
			CollectExpressionTypeSpans(expression->third.get(), spans);
			for (const auto& argument: expression->arguments)
				CollectExpressionTypeSpans(argument.get(), spans);
			for (const auto& item: expression->initializers)
				CollectExpressionTypeSpans(item.value.get(), spans);
		}

		void CollectTypeSyntaxSpans(const TypeSyntax& type, std::vector<SourceSpan>& spans)
		{
			if (type.kind == TypeSyntax::Kind::Array)
			{
				if (type.element)
				{
					if (type.span.begin.offset < type.element->span.begin.offset)
						spans.push_back(SourceSpan{type.span.begin, type.element->span.begin});
					CollectTypeSyntaxSpans(*type.element, spans);
				}
				CollectExpressionTypeSpans(type.array_length_expr.get(), spans);
				if (type.span.end.offset > type.span.begin.offset)
				{
					SourceSpan rbracket = type.span;
					rbracket.begin.offset = type.span.end.offset - 1;
					spans.push_back(rbracket);
				}
				return;
			}
			if (type.kind == TypeSyntax::Kind::Pointer || type.kind == TypeSyntax::Kind::Slice)
			{
				if (type.element)
				{
					if (type.span.begin.offset < type.element->span.begin.offset)
						spans.push_back(SourceSpan{type.span.begin, type.element->span.begin});
					CollectTypeSyntaxSpans(*type.element, spans);
					if (type.element->span.end.offset < type.span.end.offset)
						spans.push_back(SourceSpan{type.element->span.end, type.span.end});
					return;
				}
			}
			spans.push_back(type.span);
		}

		struct InlineBraces
		{
			std::vector<std::size_t> left;
			std::vector<std::size_t> right;
		};

		void CollectExpressionInlineBraces(
			std::string_view          source,
			const std::vector<Token>& tokens,
			unsigned                  max_line_length,
			const Expr*               expression,
			InlineBraces&             braces
		)
		{
			if (!expression)
				return;
			if (expression->kind == Expr::Kind::CompoundLiteral)
			{
				const std::size_t search_start =
					expression->type_operand ? expression->type_operand->span.end.offset
					                         : expression->span.begin.offset;
				// Locate the real opening `{` token in the pre-lexed stream so braces
				// inside comments are never mistaken for the initializer delimiter.
				auto it = std::lower_bound(
					tokens.begin(),
					tokens.end(),
					search_start,
					[](const Token& tok, std::size_t off) { return tok.span.begin.offset < off; }
				);
				while (it != tokens.end() && it->kind != TokenKind::LeftBrace
				       && it->span.begin.offset < expression->span.end.offset)
					++it;
				const std::size_t left_begin =
					(it != tokens.end() && it->kind == TokenKind::LeftBrace
					 && it->span.begin.offset < expression->span.end.offset)
						? it->span.begin.offset
						: expression->span.end.offset;
				// Keep multi-line or wide (>8-element) array/table initializers multi-line
				// on the very first pass so formatting is 1-pass idempotent even when a
				// trailing parenthesized entry would wrap.
				const std::size_t end_off =
					std::min<std::size_t>(expression->span.end.offset, source.size());
				const std::string_view brace_slice =
					left_begin < end_off ? source.substr(left_begin, end_off - left_begin)
					                     : std::string_view{};
				const bool has_newline = brace_slice.find('\n') != std::string_view::npos
				                      || brace_slice.find('\r') != std::string_view::npos;
				const bool has_comment = brace_slice.find("//") != std::string_view::npos
				                      || brace_slice.find("/*") != std::string_view::npos;
				unsigned single_line_width = 0;
				if (it != tokens.end() && it->kind == TokenKind::LeftBrace)
				{
					for (auto ti = it;
					     ti != tokens.end() && ti->span.begin.offset < expression->span.end.offset;
					     ++ti)
						single_line_width += static_cast<unsigned>(ti->text.size()) + 1u;
				}
				const bool keep_multiline =
					expression->initializers.size() > 8
					&& (has_newline || has_comment || single_line_width + 4u > max_line_length);
				if (!keep_multiline)
				{
					if (left_begin < source.size() && source[left_begin] == '{')
						braces.left.push_back(left_begin);
					if (expression->span.end.offset > 0)
						braces.right.push_back(expression->span.end.offset - 1);
				}
			}
			CollectExpressionInlineBraces(source, tokens, max_line_length, expression->first.get(), braces);
			CollectExpressionInlineBraces(source, tokens, max_line_length, expression->second.get(), braces);
			CollectExpressionInlineBraces(source, tokens, max_line_length, expression->third.get(), braces);
			for (const auto& argument: expression->arguments)
				CollectExpressionInlineBraces(source, tokens, max_line_length, argument.get(), braces);
			for (const auto& item: expression->initializers)
				CollectExpressionInlineBraces(source, tokens, max_line_length, item.value.get(), braces);
		}

		void CollectStatementInlineBraces(
			std::string_view          source,
			const std::vector<Token>& tokens,
			unsigned                  max_line_length,
			const Stmt*               statement,
			InlineBraces&             braces
		)
		{
			if (!statement)
				return;
			CollectExpressionInlineBraces(source, tokens, max_line_length, statement->array_extent.get(), braces);
			CollectExpressionInlineBraces(source, tokens, max_line_length, statement->expression.get(), braces);
			CollectExpressionInlineBraces(source, tokens, max_line_length, statement->condition.get(), braces);
			for (const auto& invariant: statement->invariants)
				CollectExpressionInlineBraces(source, tokens, max_line_length, invariant.get(), braces);
			CollectExpressionInlineBraces(source, tokens, max_line_length, statement->decreases.get(), braces);
			for (const auto& pattern: statement->patterns)
				CollectExpressionInlineBraces(source, tokens, max_line_length, pattern.get(), braces);
			for (const auto& child: statement->statements)
				CollectStatementInlineBraces(source, tokens, max_line_length, child.get(), braces);
			for (const auto& arm: statement->arms)
				CollectStatementInlineBraces(source, tokens, max_line_length, arm.get(), braces);
			CollectStatementInlineBraces(source, tokens, max_line_length, statement->initializer.get(), braces);
			CollectStatementInlineBraces(source, tokens, max_line_length, statement->iteration.get(), braces);
			CollectStatementInlineBraces(source, tokens, max_line_length, statement->then_branch.get(), braces);
			CollectStatementInlineBraces(source, tokens, max_line_length, statement->else_branch.get(), braces);
		}

		InlineBraces CollectInlineBraces(
			std::string_view          source,
			const std::vector<Token>& tokens,
			unsigned                  max_line_length,
			const Module&             module
		)
		{
			InlineBraces braces;
			for (const auto& declaration: module.declarations)
			{
				if (declaration->function)
				{
					for (const auto& contract: declaration->function->contracts)
						CollectExpressionInlineBraces(source, tokens, max_line_length, contract.get(), braces);
					for (const auto& ensure: declaration->function->ensures)
						CollectExpressionInlineBraces(source, tokens, max_line_length, ensure.get(), braces);
					CollectStatementInlineBraces(source, tokens, max_line_length, declaration->function->body.get(), braces);
				}
				if (declaration->global)
					CollectExpressionInlineBraces(source, tokens, max_line_length, declaration->global->value.get(), braces);
				if (declaration->structure)
					for (const auto& invariant: declaration->structure->invariants)
						CollectExpressionInlineBraces(source, tokens, max_line_length, invariant.get(), braces);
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
				CollectTypeSyntaxSpans(statement->type, spans);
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
					CollectTypeSyntaxSpans(declaration->function->return_type, spans);
					for (const Parameter& parameter: declaration->function->parameters)
						CollectTypeSyntaxSpans(parameter.type, spans);
					for (const auto& contract: declaration->function->contracts)
						CollectExpressionTypeSpans(contract.get(), spans);
					for (const auto& ensure: declaration->function->ensures)
						CollectExpressionTypeSpans(ensure.get(), spans);
					CollectExpressionTypeSpans(declaration->function->decreases.get(), spans);
					CollectStatementTypeSpans(declaration->function->body.get(), spans);
				}
				if (declaration->global)
				{
					CollectTypeSyntaxSpans(declaration->global->type, spans);
					CollectExpressionTypeSpans(declaration->global->value.get(), spans);
				}
				if (declaration->enumeration)
					CollectTypeSyntaxSpans(declaration->enumeration->underlying_type, spans);
				if (declaration->structure)
				{
					for (const StructField& field: declaration->structure->fields)
						CollectTypeSyntaxSpans(field.type, spans);
					for (const auto& invariant: declaration->structure->invariants)
						CollectExpressionTypeSpans(invariant.get(), spans);
				}
				if (declaration->tagged_union)
				{
					for (const UnionVariant& variant: declaration->tagged_union->variants)
						CollectTypeSyntaxSpans(variant.type, spans);
				}
				if (declaration->type_alias)
				{
					CollectTypeSyntaxSpans(declaration->type_alias->base_type, spans);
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

		std::vector<std::size_t> CollectEnumBraces(
			const std::vector<Token>& tokens,
			const Module&             module
		)
		{
			std::vector<std::size_t> offsets;
			for (const auto& declaration: module.declarations)
			{
				if (!declaration->enumeration)
					continue;
				const SourceSpan& span = declaration->enumeration->span;
				auto it = std::lower_bound(
					tokens.begin(),
					tokens.end(),
					span.begin.offset,
					[](const Token& tok, std::size_t offset)
					{
						return tok.span.begin.offset < offset;
					}
				);
				for (; it != tokens.end() && it->span.begin.offset < span.end.offset; ++it)
				{
					if (it->kind == TokenKind::LeftBrace)
					{
						offsets.push_back(it->span.begin.offset);
						break;
					}
				}
			}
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
		Writer writer;
		std::vector<Token> tokens;
		{
			Lexer lexer(source);
			for (;;)
			{
				Token tok = lexer.Next();
				const bool end = tok.kind == TokenKind::End;
				tokens.push_back(tok);
				if (end)
					break;
			}
		}
		const std::vector<ParenMetrics> paren_metrics       = ComputeParenMetrics(tokens);
		const std::vector<SourceSpan>   type_spans          = MergeTypeSpans(CollectTypeSpans(module));
		const std::vector<std::size_t>  label_colons        = CollectLabelColons(module);
		const std::vector<std::size_t>  enum_braces         = CollectEnumBraces(tokens, module);
		const InlineBraces              inline_braces       = CollectInlineBraces(source, tokens, max_line_length, module);
		std::vector<bool>               brace_is_inline;
		std::vector<bool>               brace_is_multiline_init;
		std::vector<bool>               brace_is_enum;
		std::size_t                     type_span_cursor    = 0;
		TokenKind                       previous            = TokenKind::End;
		bool                            previous_in_type    = false;
		bool                            previous_inline_brace = false;
		bool                            previous_parenthesis_wrapped = false;
		unsigned                        brace_depth         = 0;
		unsigned                        bracket_depth       = 0;
		unsigned                        pending_conditionals = 0;
		bool                            cxx_export_plus_plus = false;
		std::vector<ParenthesisLayout>  parentheses;
		unsigned                        wrapped_depth = 0;
		std::size_t                     function_body_declaration = 0;
		auto capped_cont = [&](unsigned depth) -> unsigned { return std::min(depth, 4u); };
		auto peek_kind = [&](std::size_t idx) -> TokenKind
		{
			return idx + 1 < tokens.size() ? tokens[idx + 1].kind : TokenKind::End;
		};
		for (std::size_t tok_index = 0; tok_index < tokens.size(); ++tok_index)
		{
			const Token& token = tokens[tok_index];
			std::optional<std::size_t> module_doc_offset;
			if (tok_index == 0 && !module.doc.Empty()
			    && token.leading_trivia.data() == source.data()
			    && module.doc.begin < token.leading_trivia.size())
			{
				module_doc_offset = module.doc.begin;
			}
			const bool emitted_standalone_comment = EmitTriviaComments(
				writer,
				token.leading_trivia,
				brace_depth,
				previous == TokenKind::RightBrace,
				module_doc_offset
			);
			if (token.kind == TokenKind::End)
				break;
			const bool in_type = IsInType(token, type_spans, type_span_cursor);
			if (token.kind == TokenKind::Identifier && token.text == "c"
			    && previous == TokenKind::KwExport)
			{
				if (peek_kind(tok_index) == TokenKind::PlusPlus)
					cxx_export_plus_plus = true;
			}
			if (token.kind == TokenKind::PlusPlus || token.kind == TokenKind::MinusMinus)
			{
				if (TokensWouldFuse(previous, token.kind))
					writer.Space();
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
				if (!brace_is_multiline_init.empty())
					brace_is_multiline_init.pop_back();
				if (!brace_is_enum.empty())
					brace_is_enum.pop_back();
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
					if (peek_kind(tok_index) != TokenKind::RightBrace)
						writer.Space();
					brace_is_inline.push_back(true);
					brace_is_multiline_init.push_back(false);
					brace_is_enum.push_back(false);
					previous              = token.kind;
					previous_inline_brace = true;
					previous_in_type      = false;
					continue;
				}
				const FunctionDecl* function_body =
					ConsumeFunctionBody(module, function_body_declaration, token.span.begin.offset);
				const bool is_multiline_init =
					!function_body
					&& (previous == TokenKind::Equal || previous == TokenKind::KwReturn
					    || previous == TokenKind::Comma || previous == TokenKind::LeftParen
					    || previous == TokenKind::RightBracket);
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
				if (tok_index + 1 >= tokens.size()
				    || !EmitSameLineTrailingComment(
						writer,
						tokens[tok_index + 1].leading_trivia,
						tok_index + 1 < tokens.size() && tokens[tok_index + 1].kind == TokenKind::End
					))
					writer.NewLine();
				writer.IncreaseIndent();
				++brace_depth;
				const bool is_enum = std::binary_search(
					enum_braces.begin(),
					enum_braces.end(),
					token.span.begin.offset
				);
				brace_is_inline.push_back(false);
				brace_is_multiline_init.push_back(is_multiline_init);
				brace_is_enum.push_back(is_enum);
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
					if (tok_index + 1 >= tokens.size()
					    || !EmitSameLineTrailingComment(
							writer,
							tokens[tok_index + 1].leading_trivia,
							tok_index + 1 < tokens.size()
								&& tokens[tok_index + 1].kind == TokenKind::End
						))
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
					const TokenKind next_k = peek_kind(tok_index);
					if (next_k == TokenKind::Semicolon || next_k == TokenKind::RightParen)
					{
						// Keep empty C-style for clauses compact: `for (;;)`.
					}
					else if (parentheses.back().wrapped)
						writer.NewLine(false, capped_cont(wrapped_depth));
					else
						writer.Space();
				}
				else
				{
					if (tok_index + 1 >= tokens.size()
					    || !EmitSameLineTrailingComment(
							writer,
							tokens[tok_index + 1].leading_trivia,
							tok_index + 1 < tokens.size()
								&& tokens[tok_index + 1].kind == TokenKind::End
						))
						writer.NewLine();
				}
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Comma)
			{
				writer.Text(",");
				if (!parentheses.empty() && parentheses.back().wrapped)
				{
					if (tok_index + 1 < tokens.size()
					    && EmitSameLineTrailingComment(
							writer,
							tokens[tok_index + 1].leading_trivia,
							tokens[tok_index + 1].kind == TokenKind::End
						))
						writer.SetContinuationIndent(capped_cont(wrapped_depth));
					else
						writer.NewLine(false, capped_cont(wrapped_depth));
				}
				else if (!brace_is_enum.empty() && brace_is_enum.back() && parentheses.empty())
				{
					if (tok_index + 1 >= tokens.size()
					    || !EmitSameLineTrailingComment(
							writer,
							tokens[tok_index + 1].leading_trivia,
							tokens[tok_index + 1].kind == TokenKind::End
						))
					{
						if (tok_index + 1 < tokens.size()
						    && tokens[tok_index + 1].kind != TokenKind::RightBrace)
							writer.NewLine();
					}
				}
				else if (!brace_is_multiline_init.empty() && brace_is_multiline_init.back()
				         && tok_index + 1 < tokens.size()
				         && tokens[tok_index + 1].kind != TokenKind::RightBrace)
				{
					const unsigned next_len =
						static_cast<unsigned>(tokens[tok_index + 1].text.size()) + 2u;
					if (writer.Column() + next_len > max_line_length)
						writer.NewLine();
					else
						writer.Space();
				}
				else
					writer.Space();
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::Dot)
			{
				if (previous == TokenKind::KwReturn || TokensWouldFuse(previous, token.kind))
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
					if (tok_index + 1 >= tokens.size()
					    || !EmitSameLineTrailingComment(
							writer,
							tokens[tok_index + 1].leading_trivia
						))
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
				const ParenMetrics& pm = paren_metrics[tok_index];
				const bool          wrap =
					pm.has_content
					&& (pm.has_line_comment
					    || writer.Column() + pm.estimated_width > max_line_length);
				parentheses.push_back(ParenthesisLayout{wrap, for_header});
				if (wrap)
				{
					++wrapped_depth;
					writer.NewLine(false, capped_cont(wrapped_depth));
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
							writer.NewLine(false, capped_cont(wrapped_depth));
						else
							writer.SetContinuationIndent(capped_cont(wrapped_depth));
					}
				}
				writer.Text(token.text);
				previous = token.kind;
				continue;
			}
			if (token.kind == TokenKind::KwRequires || token.kind == TokenKind::KwEnsures
			    || token.kind == TokenKind::KwModifies || token.kind == TokenKind::KwReads
			    || token.kind == TokenKind::KwDecreases || token.kind == TokenKind::KwInvariant
			    || (brace_depth == 0 && parentheses.empty()
			        && token.kind == TokenKind::Identifier && token.text == "stack_limit"
			        && peek_kind(tok_index) == TokenKind::Integer))
			{
				if (!writer.LineStart())
					writer.NewLine();
				writer.Text(token.text);
				if (peek_kind(tok_index) != TokenKind::Semicolon)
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
			if (token.kind == TokenKind::Star && in_type)
			{
				writer.Text(token.text);
				previous         = token.kind;
				previous_in_type = true;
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
				    || previous == TokenKind::KwWhere || previous == TokenKind::KwDefer
				    || previous == TokenKind::KwIf || previous == TokenKind::KwWhile
				    || previous == TokenKind::KwMatch || TokensWouldFuse(previous, token.kind))
					writer.Space();
				writer.Text(token.text);
				previous = token.kind;
				continue;
			}
			if ((token.kind == TokenKind::DotDot || token.kind == TokenKind::DotDotEqual)
			    && bracket_depth > 0)
			{
				if (TokensWouldFuse(previous, token.kind))
					writer.Space();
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
			if (TokensWouldFuse(previous, token.kind))
				writer.Space();
			writer.Text(token.text);
			previous         = token.kind;
			previous_in_type = in_type;
		}
		return writer.Finish();
	}
}  // namespace Rhenium
