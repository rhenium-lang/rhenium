#include "DocComments.h"

#include <algorithm>
#include <cstddef>
#include <string>
#include <string_view>

namespace Rhenium
{
	namespace
	{
		constexpr bool IsLineSpace(char c) noexcept
		{
			return c == ' ' || c == '\t' || c == '\f' || c == '\v';
		}

		constexpr bool IsLineBreak(char c) noexcept { return c == '\n' || c == '\r'; }

		std::size_t SkipLineBreak(std::string_view text, std::size_t pos) noexcept
		{
			if (pos >= text.size())
				return pos;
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

		// Returns the index of the first '\n' or '\r' at or after `pos`, or `text.size()`.
		std::size_t FindLineEnd(std::string_view text, std::size_t pos) noexcept
		{
			while (pos < text.size() && !IsLineBreak(text[pos]))
				++pos;
			return pos;
		}

		bool IsDocItemPrefix(std::string_view trivia, std::size_t pos) noexcept
		{
			return pos + 2 < trivia.size() && trivia[pos] == '/' && trivia[pos + 1] == '/'
			    && trivia[pos + 2] == '/'
			    && !(pos + 3 < trivia.size() && trivia[pos + 3] == '/');
		}

		bool IsDocModulePrefix(std::string_view trivia, std::size_t pos) noexcept
		{
			return pos + 2 < trivia.size() && trivia[pos] == '/' && trivia[pos + 1] == '/'
			    && trivia[pos + 2] == '!';
		}

		void AppendEscapedSingleLine(std::string& out, std::string_view text)
		{
			for (char c: text)
			{
				if (c == '\r')
					continue;
				if (c == '\n')
					out.push_back(' ');
				else
					out.push_back(c);
			}
		}

		void AppendDocBlock(std::string& out, std::string_view doc)
		{
			if (doc.empty())
				return;
			out += "DOC_BEGIN\n";
			std::size_t pos = 0;
			while (pos <= doc.size())
			{
				const std::size_t nl  = doc.find('\n', pos);
				const std::size_t end = nl == std::string_view::npos ? doc.size() : nl;
				out += "D|";
				out.append(doc.data() + pos, end - pos);
				out.push_back('\n');
				if (nl == std::string_view::npos)
					break;
				pos = nl + 1;
			}
			out += "DOC_END\n";
		}
		void AppendMemberDoc(std::string& out, std::string_view doc)
		{
			if (doc.empty())
				return;
			std::size_t pos = 0;
			while (pos <= doc.size())
			{
				const std::size_t nl  = doc.find('\n', pos);
				const std::size_t end = nl == std::string_view::npos ? doc.size() : nl;
				out += "MEMBER_DOC ";
				out.append(doc.data() + pos, end - pos);
				out.push_back('\n');
				if (nl == std::string_view::npos)
					break;
				pos = nl + 1;
			}
		}

		int DocBinaryOpPrecedence(std::string_view op) noexcept
		{
			if (op == "||")
				return 2;
			if (op == "&&")
				return 3;
			if (op == "==" || op == "!=")
				return 4;
			if (op == "<" || op == "<=" || op == ">" || op == ">=")
				return 5;
			if (op == "|")
				return 6;
			if (op == "^")
				return 7;
			if (op == "&")
				return 8;
			if (op == "<<" || op == ">>")
				return 9;
			if (op == "+" || op == "-")
				return 10;
			if (op == "*" || op == "/" || op == "%")
				return 11;
			return 1;
		}

		std::string RenderDocExprPrec(const Expr& expr, int parent_prec)
		{
			switch (expr.kind)
			{
				case Expr::Kind::Integer:
				case Expr::Kind::Float:
				case Expr::Kind::String:
				case Expr::Kind::ByteString:
				case Expr::Kind::ByteCharacter:
				case Expr::Kind::Name: return expr.text;
				case Expr::Kind::Bool: return expr.bool_value ? "true" : "false";
				case Expr::Kind::Null: return "null";
				case Expr::Kind::EnumShorthand: return "." + expr.text;
				case Expr::Kind::Unary:
					{
						const std::string inner =
							expr.first ? RenderDocExprPrec(*expr.first, 12) : "<error>";
						const bool needs_space =
							!inner.empty() && !expr.text.empty()
							&& ((expr.text == "+" && inner.front() == '+')
							    || (expr.text == "-" && inner.front() == '-'));
						return expr.text + (needs_space ? " " : "") + inner;
					}
				case Expr::Kind::Binary:
					{
						const int prec = DocBinaryOpPrecedence(expr.text);
						std::string rendered =
							(expr.first ? RenderDocExprPrec(*expr.first, prec) : "<error>") + " "
							+ expr.text + " "
							+ (expr.second ? RenderDocExprPrec(*expr.second, prec + 1)
							               : "<error>");
						if (prec < parent_prec)
							return "(" + rendered + ")";
						return rendered;
					}
				case Expr::Kind::Conditional:
					{
						std::string rendered =
							(expr.first ? RenderDocExprPrec(*expr.first, 2) : "<error>") + " ? "
							+ (expr.second ? RenderDocExprPrec(*expr.second, 1) : "<error>") + " : "
							+ (expr.third ? RenderDocExprPrec(*expr.third, 1) : "<error>");
						return parent_prec > 1 ? "(" + rendered + ")" : rendered;
					}
				case Expr::Kind::Member:
					return (expr.first ? RenderDocExprPrec(*expr.first, 13) : "<error>") + "."
					     + expr.text;
				case Expr::Kind::Index:
					return (expr.first ? RenderDocExprPrec(*expr.first, 13) : "<error>") + "["
					     + (expr.second ? RenderDocExprPrec(*expr.second, 0) : "<error>") + "]";
				case Expr::Kind::Range:
					return (expr.first ? RenderDocExprPrec(*expr.first, 0) : "") + " " + expr.text
					     + " " + (expr.second ? RenderDocExprPrec(*expr.second, 0) : "");
				case Expr::Kind::Call:
					{
						std::string out =
							expr.first ? RenderDocExprPrec(*expr.first, 13) : expr.text;
						out += '(';
						for (std::size_t i = 0; i < expr.arguments.size(); ++i)
						{
							if (i > 0)
								out += ", ";
							if (expr.arguments[i])
								out += RenderDocExprPrec(*expr.arguments[i], 0);
						}
						out += ')';
						return out;
					}
				case Expr::Kind::Sizeof:
					return "sizeof("
					     + (expr.type_operand ? RenderDocType(*expr.type_operand) : "...") + ")";
				case Expr::Kind::Alignof:
					return "alignof("
					     + (expr.type_operand ? RenderDocType(*expr.type_operand) : "...") + ")";
				case Expr::Kind::Old:
					return "old(" + (expr.first ? RenderDocExprPrec(*expr.first, 0) : "...") + ")";
				case Expr::Kind::Forall:
					{
						std::string rendered = "forall (";
						if (expr.type_operand)
							rendered += RenderDocType(*expr.type_operand) + " ";
						rendered += expr.text + " in "
						          + (expr.first ? RenderDocExprPrec(*expr.first, 0) : "<error>")
						          + (expr.bool_value ? " ..= " : " .. ")
						          + (expr.second ? RenderDocExprPrec(*expr.second, 0) : "<error>")
						          + ") "
						          + (expr.third ? RenderDocExprPrec(*expr.third, 0) : "<error>");
						return parent_prec > 0 ? "(" + rendered + ")" : rendered;
					}
				case Expr::Kind::CompoundLiteral:
					{
						std::string out =
							expr.type_operand ? RenderDocType(*expr.type_operand) + " { " : "{ ";
						for (std::size_t i = 0; i < expr.initializers.size(); ++i)
						{
							if (i > 0)
								out += ", ";
							if (!expr.initializers[i].field_name.empty())
								out += "." + expr.initializers[i].field_name + " = ";
							if (expr.initializers[i].value)
								out += RenderDocExprPrec(*expr.initializers[i].value, 0);
						}
						out += " }";
						return out;
					}
				case Expr::Kind::Lut: return "lut(...)";
			}
			return "...";
		}
	}  // namespace

	DocRange FindLeadingDocumentation(
		const Token&     token,
		DocKind          kind,
		std::string_view source
	) noexcept
	{
		const std::string_view trivia = token.leading_trivia;
		if (trivia.empty() || source.empty())
			return DocRange{};
		const char* const src_begin = source.data();
		const char* const src_end   = src_begin + source.size();
		const char* const tr_begin  = trivia.data();
		const char* const tr_end    = tr_begin + trivia.size();
		if (tr_begin < src_begin || tr_end > src_end)
			return DocRange{};

		if (kind == DocKind::Module && tr_begin != src_begin)
			return DocRange{};
		const std::uint32_t base_offset = static_cast<std::uint32_t>(tr_begin - src_begin);
		const bool          at_line_start =
			(base_offset == 0) || IsLineBreak(source[base_offset - 1]);

		// Forward scan matching Lexer::ConsumeTrivia() comment rules with zero heap allocations.
		bool          line_has_prior = !at_line_start;
		bool          in_block       = false;
		std::uint32_t block_begin    = 0;
		std::uint32_t block_end      = 0;

		std::size_t i = 0;
		const std::size_t n = trivia.size();
		while (i < n)
		{
			while (i < n && IsLineSpace(trivia[i]))
				++i;
			if (i >= n)
				break;

			if (IsLineBreak(trivia[i]))
			{
				const bool was_empty_line = !line_has_prior;
				i                         = SkipLineBreak(trivia, i);
				line_has_prior            = false;
				if (was_empty_line && in_block)
				{
					if (kind == DocKind::Module)
						return DocRange{block_begin, block_end};
					in_block    = false;
					block_begin = 0;
					block_end   = 0;
				}
				continue;
			}

			if (i + 1 < n && trivia[i] == '/' && trivia[i + 1] == '/')
			{
				const std::size_t line_end = FindLineEnd(trivia, i + 2);
				const bool        matches  = !line_has_prior
				                          && (kind == DocKind::Module
				                                  ? IsDocModulePrefix(trivia, i)
				                                  : IsDocItemPrefix(trivia, i));
				if (matches)
				{
					if (!in_block)
					{
						in_block    = true;
						block_begin = base_offset + static_cast<std::uint32_t>(i);
					}
					block_end      = base_offset + static_cast<std::uint32_t>(line_end);
					i              = SkipLineBreak(trivia, line_end);
					line_has_prior = false;
				}
				else
				{
					if (in_block)
					{
						if (kind == DocKind::Module)
							return DocRange{block_begin, block_end};
						in_block    = false;
						block_begin = 0;
						block_end   = 0;
					}
					else if (kind == DocKind::Module && IsDocItemPrefix(trivia, i))
					{
						// Any `///` item doc comment (standalone or inline after a block
						// comment) before `//!` prevents a later `//!` from claiming module
						// doc status, whereas leading non-doc header comments (e.g. SPDX /
						// license headers) are skipped.
						return DocRange{};
					}
					i              = SkipLineBreak(trivia, line_end);
					line_has_prior = false;
				}
				continue;
			}

			if (i + 1 < n && trivia[i] == '/' && trivia[i + 1] == '*')
			{
				if (in_block)
				{
					if (kind == DocKind::Module)
						return DocRange{block_begin, block_end};
					in_block    = false;
					block_begin = 0;
					block_end   = 0;
				}
				const std::size_t close = trivia.find("*/", i + 2);
				if (close == std::string_view::npos)
					break;
				i              = close + 2;
				line_has_prior = true;
				continue;
			}

			// Any other character in trivia (should not occur for valid lexer trivia).
			line_has_prior = true;
			++i;
		}

		return in_block ? DocRange{block_begin, block_end} : DocRange{};
	}

	std::string NormalizeDocumentation(std::string_view source, DocRange range)
	{
		if (range.Empty() || range.begin >= source.size() || range.end > source.size()
		    || range.begin >= range.end)
			return {};

		const std::string_view slice = source.substr(range.begin, range.end - range.begin);
		std::string            out;
		out.reserve(slice.size());
		std::size_t pos   = 0;
		bool        first = true;
		while (pos < slice.size())
		{
			const std::size_t line_end = FindLineEnd(slice, pos);
			std::size_t       cur      = pos;
			while (cur < line_end && IsLineSpace(slice[cur]))
				++cur;
			if (cur + 2 < line_end && slice[cur] == '/' && slice[cur + 1] == '/'
			    && (slice[cur + 2] == '/' || slice[cur + 2] == '!'))
			{
				cur += 3;
				if (cur < line_end && slice[cur] == ' ')
					++cur;
			}
			if (!first)
				out.push_back('\n');
			first = false;
			if (cur < line_end)
				out.append(slice.data() + cur, line_end - cur);
			const std::size_t next = SkipLineBreak(slice, line_end);
			if (next == pos)
				break;
			pos = next;
		}
		return out;
	}

	std::string RenderDocType(const TypeSyntax& type)
	{
		std::string result;
		switch (type.kind)
		{
			case TypeSyntax::Kind::Named: result = type.name; break;
			case TypeSyntax::Kind::Array:
				result = (type.element ? RenderDocType(*type.element) : "<error>") + "["
				       + (type.array_length_expr ? RenderDocExpr(*type.array_length_expr)
				                                 : std::to_string(type.array_length))
				       + "]";
				break;
			case TypeSyntax::Kind::Slice:
				result = (type.element ? RenderDocType(*type.element) : "<error>") + "[]";
				break;
			case TypeSyntax::Kind::Pointer:
				result = (type.element ? RenderDocType(*type.element) : "<error>") + "*";
				break;
		}
		if (type.is_secret)
			result = "secret " + result;
		if (type.is_const)
			result = "const " + result;
		return result;
	}

	std::string RenderDocExpr(const Expr& expr) { return RenderDocExprPrec(expr, 0); }

	std::string RenderDocFunction(const FunctionDecl& function, bool include_contracts)
	{
		std::string result;
		if (function.is_pub)
			result += "pub ";
		if (function.export_linkage == ExportLinkage::C)
			result += "export c ";
		else if (function.export_linkage == ExportLinkage::Cxx)
			result += "export c++ ";
		if (function.is_must_use)
			result += "must_use ";
		if (function.is_inline)
			result += "inline ";
		if (function.is_noinline)
			result += "noinline ";
		if (function.is_cold)
			result += "cold ";
		if (function.is_extern)
			result += "extern ";
		if (function.is_unsafe)
			result += "unsafe ";
		if (!function.target_features.empty())
		{
			result += "target_feature(\"";
			for (std::size_t i = 0; i < function.target_features.size(); ++i)
			{
				if (i > 0)
					result += ",";
				result += function.target_features[i];
			}
			result += "\") ";
		}
		if (function.is_spec)
			result += "spec " + RenderDocType(function.return_type) + " " + function.name + "(";
		else if (function.is_lemma)
			result += "lemma " + function.name + "(";
		else
			result += RenderDocType(function.return_type) + " " + function.name + "(";
		for (std::size_t index = 0; index < function.parameters.size(); ++index)
		{
			if (index != 0)
				result += ", ";
			const Parameter& parameter = function.parameters[index];
			if (parameter.noalias)
				result += "noalias ";
			if (parameter.out)
				result += "out ";
			if (parameter.is_consume)
				result += "consume ";
			result += RenderDocType(parameter.type) + " " + parameter.name;
		}
		result += ")";
		if (!include_contracts)
			return result;
		for (const auto& c: function.contracts)
			if (c)
				result += "\nrequires " + RenderDocExpr(*c);
		for (const auto& e: function.ensures)
			if (e)
				result += "\nensures " + RenderDocExpr(*e);
		if (function.has_modifies)
		{
			result += "\nmodifies";
			for (std::size_t i = 0; i < function.modifies.size(); ++i)
			{
				result += (i == 0 ? " " : ", ");
				if (function.modifies[i])
					result += RenderDocExpr(*function.modifies[i]);
			}
		}
		if (function.has_reads)
		{
			result += "\nreads";
			for (std::size_t i = 0; i < function.reads.size(); ++i)
			{
				result += (i == 0 ? " " : ", ");
				if (function.reads[i])
					result += RenderDocExpr(*function.reads[i]);
			}
		}
		if (function.decreases)
			result += "\ndecreases " + RenderDocExpr(*function.decreases);
		if (function.stack_limit)
			result += "\nstack_limit " + std::to_string(*function.stack_limit);
		return result;
	}

	std::string EmitModuleDocIR(const Module& module, std::string_view source)
	{
		std::string out;
		out += "RHNDOC1\n";
		out += "MODULE ";
		out += module.name.empty() ? "anonymous" : module.name;
		out += "\n";
		const std::string mod_doc = NormalizeDocumentation(source, module.doc);
		AppendDocBlock(out, mod_doc);

		auto expr_text = [&](const Expr& e) -> std::string { return RenderDocExpr(e); };

		for (const auto& decl: module.declarations)
		{
			if (!decl)
				continue;
			const std::string doc = NormalizeDocumentation(source, decl->doc);

			if (decl->function)
			{
				const FunctionDecl& fn = *decl->function;
				if (!fn.is_pub && fn.export_linkage == ExportLinkage::None)
					continue;
				const char* kind = fn.is_spec    ? "spec"
				                 : fn.is_lemma   ? "lemma"
				                 : fn.export_linkage == ExportLinkage::C   ? "export_c"
				                 : fn.export_linkage == ExportLinkage::Cxx ? "export_cxx"
				                                                           : "function";
				out += "ITEM_BEGIN\n";
				out += "KIND ";
				out += kind;
				out += "\nNAME ";
				out += fn.name;
				out += "\nVIS ";
				out += fn.export_linkage == ExportLinkage::C   ? "export c"
				     : fn.export_linkage == ExportLinkage::Cxx ? "export c++"
				                                               : "pub";
				out += "\nSIG ";
				AppendEscapedSingleLine(out, RenderDocFunction(fn, false));
				out += "\n";
				if (!fn.target_features.empty())
				{
					out += "TARGET_FEATURE ";
					for (std::size_t i = 0; i < fn.target_features.size(); ++i)
					{
						if (i > 0)
							out += ",";
						out += fn.target_features[i];
					}
					out += "\n";
				}
				if (fn.is_unsafe)
					out += "UNSAFE true\n";
				for (const auto& c: fn.contracts)
				{
					if (!c)
						continue;
					out += "REQUIRES ";
					AppendEscapedSingleLine(out, expr_text(*c));
					out += "\n";
				}
				for (const auto& e: fn.ensures)
				{
					if (!e)
						continue;
					out += "ENSURES ";
					AppendEscapedSingleLine(out, expr_text(*e));
					out += "\n";
				}
				if (fn.has_reads)
				{
					out += "READS ";
					if (fn.reads.empty())
						out += "(none)";
					for (std::size_t i = 0; i < fn.reads.size(); ++i)
					{
						if (i > 0)
							out += ", ";
						if (fn.reads[i])
							AppendEscapedSingleLine(out, expr_text(*fn.reads[i]));
					}
					out += "\n";
				}
				if (fn.has_modifies)
				{
					out += "MODIFIES ";
					if (fn.modifies.empty())
						out += "(none)";
					for (std::size_t i = 0; i < fn.modifies.size(); ++i)
					{
						if (i > 0)
							out += ", ";
						if (fn.modifies[i])
							AppendEscapedSingleLine(out, expr_text(*fn.modifies[i]));
					}
					out += "\n";
				}
				if (fn.decreases)
				{
					out += "DECREASES ";
					AppendEscapedSingleLine(out, expr_text(*fn.decreases));
					out += "\n";
				}
				if (fn.stack_limit)
				{
					out += "STACK_LIMIT ";
					out += std::to_string(*fn.stack_limit);
					out += "\n";
				}
				AppendDocBlock(out, doc);
				out += "ITEM_END\n";
			}
			else if (decl->structure && decl->structure->is_pub)
			{
				const StructDecl& st = *decl->structure;
				out += "ITEM_BEGIN\nKIND struct\nNAME ";
				out += st.name;
				out += "\nVIS pub\nSIG pub ";
				if (st.is_must_use)
					out += "must_use ";
				if (st.is_consume)
					out += "consume ";
				if (st.is_opaque)
					out += "extern ";
				out += "struct ";
				out += st.name;
				out += "\n";
				for (const auto& inv: st.invariants)
				{
					if (!inv)
						continue;
					out += "INVARIANT ";
					AppendEscapedSingleLine(out, expr_text(*inv));
					out += "\n";
				}
				AppendDocBlock(out, doc);
				for (const StructField& f: st.fields)
				{
					out += "MEMBER ";
					if (f.is_const && !f.type.is_const)
						out += "const ";
					out += RenderDocType(f.type);
					out += " ";
					out += f.name;
					out += "\n";
					AppendMemberDoc(out, NormalizeDocumentation(source, f.doc));
				}
				out += "ITEM_END\n";
			}
			else if (decl->tagged_union && decl->tagged_union->is_pub)
			{
				const UnionDecl& un = *decl->tagged_union;
				out += "ITEM_BEGIN\nKIND union\nNAME ";
				out += un.name;
				out += "\nVIS pub\nSIG pub ";
				if (un.is_must_use)
					out += "must_use ";
				out += "union ";
				out += un.name;
				out += "\n";
				AppendDocBlock(out, doc);
				for (const UnionVariant& v: un.variants)
				{
					out += "MEMBER ";
					out += RenderDocType(v.type);
					out += " ";
					out += v.name;
					out += "\n";
					AppendMemberDoc(out, NormalizeDocumentation(source, v.doc));
				}
				out += "ITEM_END\n";
			}
			else if (decl->enumeration && decl->enumeration->is_pub)
			{
				const EnumDecl& en = *decl->enumeration;
				out += "ITEM_BEGIN\nKIND enum\nNAME ";
				out += en.name;
				out += "\nVIS pub\nSIG pub ";
				if (en.is_must_use)
					out += "must_use ";
				out += "enum ";
				out += en.name;
				out += " : ";
				out += RenderDocType(en.underlying_type);
				out += "\n";
				AppendDocBlock(out, doc);
				for (const EnumCase& c: en.cases)
				{
					out += "MEMBER ";
					out += c.name;
					if (c.value)
					{
						out += " = ";
						AppendEscapedSingleLine(out, expr_text(*c.value));
					}
					out += "\n";
					AppendMemberDoc(out, NormalizeDocumentation(source, c.doc));
				}
				out += "ITEM_END\n";
			}
			else if (decl->type_alias && decl->type_alias->is_pub)
			{
				const TypeAliasDecl& al = *decl->type_alias;
				out += "ITEM_BEGIN\nKIND type\nNAME ";
				out += al.name;
				out += "\nVIS pub\nSIG pub ";
				if (al.is_must_use)
					out += "must_use ";
				out += "type ";
				out += al.name;
				out += " = ";
				out += RenderDocType(al.base_type);
				if (al.predicate)
				{
					out += " where ";
					AppendEscapedSingleLine(out, expr_text(*al.predicate));
				}
				out += "\n";
				AppendDocBlock(out, doc);
				out += "ITEM_END\n";
			}
			else if (decl->global && decl->global->is_pub)
			{
				const GlobalDecl& g = *decl->global;
				out += "ITEM_BEGIN\nKIND const\nNAME ";
				out += g.name;
				out += "\nVIS pub\nSIG pub const ";
				out += RenderDocType(g.type);
				out += " ";
				out += g.name;
				if (g.value)
				{
					const std::string val = expr_text(*g.value);
					if (val.size() <= 96 && val.find('\n') == std::string::npos)
					{
						out += " = ";
						out += val;
					}
				}
				out += "\n";
				AppendDocBlock(out, doc);
				out += "ITEM_END\n";
			}
		}
		out += "RHNDOC_END\n";
		return out;
	}
}  // namespace Rhenium
