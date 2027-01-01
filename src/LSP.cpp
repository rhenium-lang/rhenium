#include "LSP.h"

#include "DocComments.h"
#include "ForeignABI.h"
#include "Formatter.h"
#include "Json.h"
#include "Lexer.h"
#include "LspSourceText.h"
#include "ModuleInterface.h"
#include "Parser.h"
#include "PlatformThread.h"
#include "ProofCache.h"
#include "Semantics.h"
#include "Source.h"
#include "StandardLibrary.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <algorithm>
#include <array>
#include <atomic>
#include <cctype>
#include <condition_variable>
#include <cstdint>
#include <deque>
#include <filesystem>
#include <functional>
#include <iostream>
#include <limits>
#include <memory>
#include <mutex>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace fs = std::filesystem;
using json   = Rhenium::JsonValue;

namespace
{
	using namespace Rhenium;
	using LspSource::ComputeLineStarts;
	using LspSource::OffsetFromPosition;
	using LspSource::PositionFromOffset;

	constexpr std::size_t    kMaxMessageBytes            = 16u * 1024u * 1024u;
	constexpr std::size_t    kMaxLspTokens               = 262144u;
	constexpr std::size_t    kMaxLspDomBytes             = 64u * 1024u * 1024u;
	constexpr std::size_t    kMaxDiagnosticsPerDocument  = 256;
	constexpr std::size_t    kMaxDiagnosticMessageBytes  = 2048;
	constexpr int            kDefaultFormatterLineLength = 120;
	constexpr std::string_view kFallbackInternalErrorJson =
		R"({"error":{"code":-32603,"message":"Internal serialization error"},"id":null,"jsonrpc":"2.0"})";

	struct Document;

	std::string Trim(std::string_view value)
	{
		std::size_t begin = 0;
		while (begin < value.size() && std::isspace(static_cast<unsigned char>(value[begin])) != 0)
			++begin;
		std::size_t end = value.size();
		while (end > begin && std::isspace(static_cast<unsigned char>(value[end - 1])) != 0)
			--end;
		return std::string(value.substr(begin, end - begin));
	}

	std::string LowerAscii(std::string value)
	{
		for (char& character: value)
			character = static_cast<char>(std::tolower(static_cast<unsigned char>(character)));
		return value;
	}

	int HexValue(char value)
	{
		if (value >= '0' && value <= '9')
			return value - '0';
		if (value >= 'a' && value <= 'f')
			return value - 'a' + 10;
		if (value >= 'A' && value <= 'F')
			return value - 'A' + 10;
		return -1;
	}

	std::string PercentDecode(std::string_view value)
	{
		std::string result;
		result.reserve(value.size());
		for (std::size_t index = 0; index < value.size(); ++index)
		{
			if (value[index] == '%' && index + 2 < value.size())
			{
				const int high = HexValue(value[index + 1]);
				const int low  = HexValue(value[index + 2]);
				if (high >= 0 && low >= 0)
				{
					result.push_back(static_cast<char>((high << 4) | low));
					index += 2;
					continue;
				}
			}
			result.push_back(value[index]);
		}
		return result;
	}

	std::string PercentEncodePath(std::string_view value)
	{
		static constexpr char digits[] = "0123456789ABCDEF";
		std::string           result;
		for (const unsigned char character: value)
		{
			if (std::isalnum(character) != 0 || character == '/' || character == '-'
			    || character == '_' || character == '.' || character == '~' || character == ':')
			{
				result.push_back(static_cast<char>(character));
			}
			else
			{
				result.push_back('%');
				result.push_back(digits[character >> 4]);
				result.push_back(digits[character & 0x0f]);
			}
		}
		return result;
	}

	std::string NormalizePath(const fs::path& path)
	{
		std::error_code error;
		fs::path        absolute = fs::absolute(path, error);
		if (error)
			absolute = path;
		return absolute.lexically_normal().string();
	}

	std::string UriToPath(std::string_view uri)
	{
		auto starts_with_ci = [](std::string_view s, std::string_view prefix) -> bool
		{
			if (s.size() < prefix.size())
				return false;
			for (std::size_t i = 0; i < prefix.size(); ++i)
				if (std::tolower(static_cast<unsigned char>(s[i]))
				    != std::tolower(static_cast<unsigned char>(prefix[i])))
					return false;
			return true;
		};
		std::string_view encoded;
		bool             has_authority = false;
		if (starts_with_ci(uri, "file://localhost/"))
			encoded = uri.substr(16);
		else if (starts_with_ci(uri, "file://"))
		{
			encoded       = uri.substr(7);
			has_authority = !encoded.empty() && encoded.front() != '/';
		}
		else if (starts_with_ci(uri, "file:/"))
			encoded = uri.substr(5);
		else
			return std::string(uri);
#ifdef _WIN32
		std::string decoded = PercentDecode(encoded);
		if (has_authority)
			decoded.insert(0, "//");
		else if (decoded.size() >= 3 && decoded[0] == '/'
		         && std::isalpha(static_cast<unsigned char>(decoded[1])) && decoded[2] == ':')
			decoded.erase(0, 1);
		std::string norm = NormalizePath(decoded);
		if (norm.size() >= 2 && std::isalpha(static_cast<unsigned char>(norm[0])) && norm[1] == ':')
			norm[0] = static_cast<char>(std::toupper(static_cast<unsigned char>(norm[0])));
		return norm;
#else
		(void)has_authority;
		return NormalizePath(PercentDecode(encoded));
#endif
	}

	std::string PathToUri(const std::string& path)
	{
#ifdef _WIN32
		std::string normalized = NormalizePath(path);
		if (normalized.size() >= 2 && std::isalpha(static_cast<unsigned char>(normalized[0]))
		    && normalized[1] == ':')
			normalized[0] =
				static_cast<char>(std::toupper(static_cast<unsigned char>(normalized[0])));
		std::replace(normalized.begin(), normalized.end(), '\\', '/');
		if (normalized.size() >= 2 && normalized[0] == '/' && normalized[1] == '/')
			return "file:" + PercentEncodePath(normalized);
		if (!normalized.empty() && normalized[0] != '/')
			return "file:///" + PercentEncodePath(normalized);
		return "file://" + PercentEncodePath(normalized);
#else
		return "file://" + PercentEncodePath(NormalizePath(path));
#endif
	}

	std::string SanitizeUtf8(std::string_view text)
	{
		std::string out;
		out.reserve(text.size());
		const char* hex = "0123456789ABCDEF";
		auto append_escaped = [&](unsigned char b)
		{
			out += "\\x";
			out.push_back(hex[(b >> 4) & 0xf]);
			out.push_back(hex[b & 0xf]);
		};
		for (std::size_t i = 0; i < text.size();)
		{
			const unsigned char c = static_cast<unsigned char>(text[i]);
			if (c < 0x80)
			{
				out.push_back(static_cast<char>(c));
				++i;
				continue;
			}
			std::size_t seq_len = 0;
			if ((c & 0xe0) == 0xc0 && c >= 0xc2)
				seq_len = 2;
			else if ((c & 0xf0) == 0xe0)
				seq_len = 3;
			else if ((c & 0xf8) == 0xf0 && c <= 0xf4)
				seq_len = 4;
			bool valid = seq_len > 0 && i + seq_len <= text.size();
			if (valid)
			{
				for (std::size_t k = 1; k < seq_len; ++k)
					if ((static_cast<unsigned char>(text[i + k]) & 0xc0) != 0x80)
						valid = false;
				if (valid && seq_len == 3)
				{
					const unsigned char b1 = static_cast<unsigned char>(text[i + 1]);
					if ((c == 0xe0 && b1 < 0xa0) || (c == 0xed && b1 >= 0xa0))
						valid = false;
				}
				else if (valid && seq_len == 4)
				{
					const unsigned char b1 = static_cast<unsigned char>(text[i + 1]);
					if ((c == 0xf0 && b1 < 0x90) || (c == 0xf4 && b1 >= 0x90))
						valid = false;
				}
			}
			if (valid)
			{
				out.append(text.data() + i, seq_len);
				i += seq_len;
			}
			else
			{
				append_escaped(c);
				++i;
			}
		}
		return out;
	}

	SourceSpan EffectiveNameSpan(const Expr& expr)
	{
		if (expr.name_span.end.offset > expr.name_span.begin.offset)
			return expr.name_span;
		if (expr.kind == Expr::Kind::Member || expr.kind == Expr::Kind::EnumShorthand)
		{
			SourceSpan result = expr.span;
			const auto length = static_cast<std::uint32_t>(expr.text.size());
			result.begin.offset =
				result.end.offset >= length ? result.end.offset - length : result.begin.offset;
			return result;
		}
		return expr.span;
	}


	bool ContainsOffset(const SourceSpan& span, std::size_t offset)
	{
		return span.begin.offset <= offset && offset < span.end.offset;
	}

	SourceSpan TailSpan(const SourceSpan& span, std::string_view text)
	{
		SourceSpan result = span;
		const auto length = static_cast<std::uint32_t>(text.size());
		result.begin.offset =
			result.end.offset >= length ? result.end.offset - length : result.begin.offset;
		return result;
	}

	std::string RenderExtentExpression(const Expr& expression, int parent_prec = 0);

	std::string RenderType(const TypeSyntax& type)
	{
		std::string result;
		switch (type.kind)
		{
			case TypeSyntax::Kind::Named: result = type.name; break;
			case TypeSyntax::Kind::Array:
				result = type.element ? RenderType(*type.element) : "<error>";
				if (type.array_length_expr)
					result += "[" + RenderExtentExpression(*type.array_length_expr) + "]";
				else
					result += "[" + std::to_string(type.array_length) + "]";
				break;
			case TypeSyntax::Kind::Slice:
				result  = type.element ? RenderType(*type.element) : "<error>";
				result += "[]";
				break;
			case TypeSyntax::Kind::Pointer:
				result  = type.element ? RenderType(*type.element) : "<error>";
				result += "*";
				break;
		}
		if (type.is_secret)
			result = "secret " + result;
		if (type.is_const)
			result = "const " + result;
		return result;
	}

	std::string RenderExtentExpression(const Expr& expression, int) { return RenderDocExpr(expression); }

	std::string RenderLocalType(const Stmt& statement)
	{
		if (!statement.array_extent || statement.type.kind != TypeSyntax::Kind::Array)
			return RenderType(statement.type);
		std::string result =
			statement.type.element ? RenderType(*statement.type.element) : "<error>";
		result += '[' + RenderExtentExpression(*statement.array_extent) + ']';
		if (statement.type.is_secret)
			result = "secret " + result;
		if (statement.type.is_const)
			result = "const " + result;
		return result;
	}

	std::string RenderFunction(const FunctionDecl& function)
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
			result += "spec " + RenderType(function.return_type) + " " + function.name + "(";
		else if (function.is_lemma)
			result += "lemma " + function.name + "(";
		else
			result += RenderType(function.return_type) + " " + function.name + "(";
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
			result += RenderType(parameter.type) + " " + parameter.name;
		}
		result += ")";
		for (const auto& c: function.contracts)
			if (c)
				result += "\nrequires " + RenderExtentExpression(*c);
		for (const auto& e: function.ensures)
			if (e)
				result += "\nensures " + RenderExtentExpression(*e);
		if (function.has_modifies)
		{
			result += "\nmodifies ";
			for (std::size_t i = 0; i < function.modifies.size(); ++i)
			{
				if (i > 0)
					result += ", ";
				if (function.modifies[i])
					result += RenderExtentExpression(*function.modifies[i]);
			}
		}
		if (function.has_reads)
		{
			result += "\nreads ";
			for (std::size_t i = 0; i < function.reads.size(); ++i)
			{
				if (i > 0)
					result += ", ";
				if (function.reads[i])
					result += RenderExtentExpression(*function.reads[i]);
			}
		}
		if (function.decreases)
			result += "\ndecreases " + RenderExtentExpression(*function.decreases);
		if (function.stack_limit)
			result += "\nstack_limit " + std::to_string(*function.stack_limit);
		return result;
	}

	constexpr std::size_t kHoverMaxCols = 56u;

	bool IsHoverIdentChar(char c)
	{
		const unsigned char uc = static_cast<unsigned char>(c);
		return std::isalnum(uc) != 0 || c == '_';
	}

	std::string TrimHoverView(std::string_view sv)
	{
		std::size_t start = 0;
		while (start < sv.size()
		       && (sv[start] == ' ' || sv[start] == '\t' || sv[start] == '\r' || sv[start] == '\n'))
			++start;
		std::size_t end = sv.size();
		while (end > start
		       && (sv[end - 1] == ' ' || sv[end - 1] == '\t' || sv[end - 1] == '\r'
		           || sv[end - 1] == '\n'))
			--end;
		return std::string(sv.substr(start, end - start));
	}

	std::vector<std::string> SplitHoverTopLevel(std::string_view text, char sep)
	{
		std::vector<std::string> parts;
		int                      paren_depth   = 0;
		int                      bracket_depth = 0;
		int                      brace_depth   = 0;
		bool                     in_str        = false;
		bool                     in_char       = false;
		std::size_t              start         = 0;
		for (std::size_t i = 0; i < text.size(); ++i)
		{
			const char c = text[i];
			if (in_str)
			{
				if (c == '\\' && i + 1 < text.size())
					++i;
				else if (c == '"')
					in_str = false;
				continue;
			}
			if (in_char)
			{
				if (c == '\\' && i + 1 < text.size())
					++i;
				else if (c == '\'')
					in_char = false;
				continue;
			}
			if (c == '"')
				in_str = true;
			else if (c == '\'')
				in_char = true;
			else if (c == '(')
				++paren_depth;
			else if (c == ')' && paren_depth > 0)
				--paren_depth;
			else if (c == '[')
				++bracket_depth;
			else if (c == ']' && bracket_depth > 0)
				--bracket_depth;
			else if (c == '{')
				++brace_depth;
			else if (c == '}' && brace_depth > 0)
				--brace_depth;
			else if (c == sep && paren_depth == 0 && bracket_depth == 0 && brace_depth == 0)
			{
				std::string part = TrimHoverView(text.substr(start, i - start));
				if (!part.empty())
					parts.push_back(std::move(part));
				start = i + 1;
			}
		}
		std::string tail = TrimHoverView(text.substr(start));
		if (!tail.empty())
			parts.push_back(std::move(tail));
		return parts;
	}

	// Find a top-level break point in `line` (after `min_pos`) matching one of `ops`
	// (e.g. " && ", " || "). Prefers the rightmost candidate with `pos <= limit`; falls back
	// to the earliest candidate if none fits before `limit`.
	std::optional<std::pair<std::size_t, std::size_t>> FindHoverClauseBreak(
		std::string_view                           line,
		std::size_t                                min_pos,
		std::size_t                                limit,
		const std::initializer_list<std::string_view>& ops
	)
	{
		int                                         paren_depth   = 0;
		int                                         bracket_depth = 0;
		int                                         brace_depth   = 0;
		bool                                        in_str        = false;
		bool                                        in_char       = false;
		std::optional<std::pair<std::size_t, std::size_t>> best_fit;
		std::optional<std::pair<std::size_t, std::size_t>> first_any;

		for (std::size_t i = 0; i < line.size(); ++i)
		{
			const char c = line[i];
			if (in_str)
			{
				if (c == '\\' && i + 1 < line.size())
					++i;
				else if (c == '"')
					in_str = false;
				continue;
			}
			if (in_char)
			{
				if (c == '\\' && i + 1 < line.size())
					++i;
				else if (c == '\'')
					in_char = false;
				continue;
			}
			if (c == '"')
			{
				in_str = true;
				continue;
			}
			if (c == '\'')
			{
				in_char = true;
				continue;
			}
			if (c == '(')
			{
				++paren_depth;
				continue;
			}
			if (c == ')' && paren_depth > 0)
			{
				--paren_depth;
				continue;
			}
			if (c == '[')
			{
				++bracket_depth;
				continue;
			}
			if (c == ']' && bracket_depth > 0)
			{
				--bracket_depth;
				continue;
			}
			if (c == '{')
			{
				++brace_depth;
				continue;
			}
			if (c == '}' && brace_depth > 0)
			{
				--brace_depth;
				continue;
			}
			if (paren_depth != 0 || bracket_depth != 0 || brace_depth != 0 || i < min_pos)
				continue;
			for (const std::string_view op: ops)
			{
				if (i + op.size() <= line.size() && line.substr(i, op.size()) == op)
				{
					if (!first_any)
						first_any = {i, op.size()};
					if (i <= limit)
						best_fit = {i, op.size()};
					break;
				}
			}
		}
		return best_fit ? best_fit : first_any;
	}

	std::string WrapHoverClauseLine(
		std::string_view indent,
		std::string_view clause,
		std::size_t      max_cols
	)
	{
		const std::string cont_indent(indent.size() + 4u, ' ');
		std::string       current = std::string(indent) + std::string(clause);
		if (current.size() <= max_cols)
			return current;

		std::string out;
		std::size_t guard = 0;
		while (current.size() > max_cols && guard < 32u)
		{
			++guard;
			const std::size_t min_pos =
				(out.empty() ? indent.size() : cont_indent.size()) + 4u;
			auto brk = FindHoverClauseBreak(current, min_pos, max_cols, {" && ", " || "});
			if (!brk)
				brk = FindHoverClauseBreak(
					current, min_pos, max_cols, {" <= ", " >= ", " == ", " != ", " < ", " > "}
				);
			if (brk)
			{
				const std::size_t split_at = brk->first;
				const std::string head     = TrimHoverView(
                    std::string_view(current).substr(0, split_at)
                );
				const std::string rest = TrimHoverView(
					std::string_view(current).substr(split_at + 1u)
				);
				if (head.empty() || rest.empty())
					break;
				const std::string line_prefix =
					out.empty() ? std::string(indent) : cont_indent;
				if (!out.empty())
					out += '\n';
				out += line_prefix + head;
				current = cont_indent + rest;
				continue;
			}
			// Fallback for long comma-separated frame lists (`reads a, b, c`).
			auto comma = FindHoverClauseBreak(current, min_pos, max_cols, {", "});
			if (comma)
			{
				const std::size_t split_at = comma->first + 1u;
				const std::string head     = TrimHoverView(
                    std::string_view(current).substr(0, split_at)
                );
				const std::string rest = TrimHoverView(
					std::string_view(current).substr(split_at)
				);
				if (head.empty() || rest.empty())
					break;
				const std::string line_prefix =
					out.empty() ? std::string(indent) : cont_indent;
				if (!out.empty())
					out += '\n';
				out += line_prefix + head;
				current = cont_indent + rest;
				continue;
			}
			break;
		}
		if (!out.empty())
			out += '\n';
		out += current;
		return out;
	}

	std::optional<std::pair<std::size_t, std::size_t>> FindFunctionSignatureParens(
		std::string_view line0
	)
	{
		if (line0.empty())
			return std::nullopt;
		static constexpr std::string_view kNonFnPrefixes[] = {
			"struct ", "union ", "enum ", "module ", "(", "const ", "type ", "label ",
		};
		for (const std::string_view prefix: kNonFnPrefixes)
			if (line0.size() >= prefix.size() && line0.substr(0, prefix.size()) == prefix)
				return std::nullopt;

		std::size_t scan = 0;
		// Skip optional `target_feature("...")` attribute parentheses before the function name.
		if (const std::size_t tf = line0.find("target_feature(\""); tf != std::string_view::npos)
		{
			const std::size_t close_tf = line0.find("\")", tf + 16u);
			if (close_tf != std::string_view::npos)
				scan = close_tf + 2u;
		}
		std::size_t lparen = std::string_view::npos;
		for (std::size_t i = scan; i < line0.size(); ++i)
		{
			if (line0[i] == '(' && i > 0 && IsHoverIdentChar(line0[i - 1]))
			{
				lparen = i;
				break;
			}
		}
		if (lparen == std::string_view::npos)
			return std::nullopt;
		int  depth   = 0;
		bool in_str  = false;
		bool in_char = false;
		for (std::size_t i = lparen; i < line0.size(); ++i)
		{
			const char c = line0[i];
			if (in_str)
			{
				if (c == '\\' && i + 1 < line0.size())
					++i;
				else if (c == '"')
					in_str = false;
				continue;
			}
			if (in_char)
			{
				if (c == '\\' && i + 1 < line0.size())
					++i;
				else if (c == '\'')
					in_char = false;
				continue;
			}
			if (c == '"')
				in_str = true;
			else if (c == '\'')
				in_char = true;
			else if (c == '(')
				++depth;
			else if (c == ')')
			{
				--depth;
				if (depth == 0)
					return std::make_pair(lparen, i);
			}
		}
		return std::nullopt;
	}

	std::string FormatSignatureTextForHover(
		std::string_view raw,
		std::size_t      max_cols = kHoverMaxCols
	)
	{
		if (raw.empty())
			return {};
		std::vector<std::string_view> lines;
		std::size_t                   pos = 0;
		while (pos <= raw.size())
		{
			const std::size_t nl = raw.find('\n', pos);
			if (nl == std::string_view::npos)
			{
				lines.push_back(raw.substr(pos));
				break;
			}
			lines.push_back(raw.substr(pos, nl - pos));
			pos = nl + 1u;
		}
		if (lines.empty())
			return {};
		const std::string_view line0  = lines[0];
		const auto             parens = FindFunctionSignatureParens(line0);
		if (!parens)
			return std::string(raw);

		std::string out;
		if (line0.size() <= max_cols)
		{
			out.assign(line0.data(), line0.size());
		}
		else
		{
			std::string            head  = TrimHoverView(line0.substr(0, parens->first));
			const std::string_view inner =
				line0.substr(parens->first + 1u, parens->second - parens->first - 1u);
			const std::string_view tail = line0.substr(parens->second + 1u);

			if (head.size() + 1u > max_cols)
			{
				const std::size_t tf = head.find("target_feature(\"");
				if (tf != std::string::npos)
				{
					const std::size_t close_tf = head.find("\")", tf + 16u);
					if (close_tf != std::string::npos && close_tf + 2u < head.size())
					{
						const std::string attr_line =
							TrimHoverView(std::string_view(head).substr(0, close_tf + 2u));
						const std::string rest_head =
							TrimHoverView(std::string_view(head).substr(close_tf + 2u));
						if (!attr_line.empty() && !rest_head.empty())
							head = attr_line + "\n" + rest_head;
					}
				}
			}

			const std::vector<std::string> params = SplitHoverTopLevel(inner, ',');
			if (params.empty())
			{
				out = head + "()" + std::string(tail);
			}
			else
			{
				out = head + "(\n";
				for (std::size_t i = 0; i < params.size(); ++i)
				{
					out += "    " + params[i];
					if (i + 1u < params.size())
						out += ',';
					out += '\n';
				}
				out += ")" + std::string(tail);
			}
		}

		for (std::size_t i = 1; i < lines.size(); ++i)
		{
			const std::string clause = TrimHoverView(lines[i]);
			if (clause.empty())
				continue;
			out += '\n';
			out += WrapHoverClauseLine("    ", clause, max_cols);
		}
		return out;
	}

	bool ExprMentionsIdentifier(const Expr* expr, std::string_view name)
	{
		if (expr == nullptr || name.empty())
			return false;
		if (expr->kind == Expr::Kind::Name && expr->text == name)
			return true;
		if (ExprMentionsIdentifier(expr->first.get(), name))
			return true;
		if (ExprMentionsIdentifier(expr->second.get(), name))
			return true;
		if (!(expr->kind == Expr::Kind::Forall && expr->text == name))
			if (ExprMentionsIdentifier(expr->third.get(), name))
				return true;
		for (const auto& arg: expr->arguments)
			if (ExprMentionsIdentifier(arg.get(), name))
				return true;
		for (const auto& item: expr->initializers)
			if (ExprMentionsIdentifier(item.value.get(), name))
				return true;
		return false;
	}

	bool TypeContainsSecret(const Type& type)
	{
		if (type.is_secret)
			return true;
		if (type.element)
			return TypeContainsSecret(*type.element);
		return false;
	}

	std::string FormatUnsignedRange(std::uint32_t bits)
	{
		switch (bits)
		{
			case 8: return "0 .. 255";
			case 16: return "0 .. 65,535";
			case 32: return "0 .. 4,294,967,295";
			case 64: return "0 .. 2^64-1";
			case 128: return "0 .. 2^128-1";
			default: return "0 .. 2^" + std::to_string(bits) + "-1";
		}
	}

	std::string FormatSignedRange(std::uint32_t bits)
	{
		switch (bits)
		{
			case 8: return "-128 .. 127";
			case 16: return "-32,768 .. 32,767";
			case 32: return "-2,147,483,648 .. 2,147,483,647";
			case 64: return "-2^63 .. 2^63-1";
			case 128: return "-2^127 .. 2^127-1";
			default:
				return bits > 1u
				         ? "-2^" + std::to_string(bits - 1u) + " .. 2^" + std::to_string(bits - 1u)
				               + "-1"
				         : "-1 .. 0";
		}
	}

	std::string DescribeIntegerSemantics(std::string_view name, std::uint32_t bits, bool is_signed)
	{
		if (name == "usize")
			return "Unsigned 64-bit pointer-width integer (`0 .. 2^64-1`); overflow is statically "
			       "checked unless inside `wrapping`.";
		if (name == "isize")
			return "Signed 64-bit pointer-width integer (`-2^63 .. 2^63-1`); overflow is statically "
			       "checked unless inside `wrapping`.";
		if (is_signed)
			return "Signed " + std::to_string(bits) + "-bit integer (`" + FormatSignedRange(bits)
			     + "`); overflow is statically checked unless inside `wrapping`.";
		return "Unsigned " + std::to_string(bits) + "-bit integer (`" + FormatUnsignedRange(bits)
		     + "`); overflow is statically checked unless inside `wrapping`.";
	}

	std::string DescribeTypeSemantics(const Type& type, bool is_noalias = false)
	{
		std::string desc;
		switch (type.kind)
		{
			case Type::Kind::Integer:
				desc = DescribeIntegerSemantics(type.name, type.bit_width, type.is_signed);
				break;
			case Type::Kind::Bool:
				desc = "Boolean value (`true` or `false`, 1 byte).";
				break;
			case Type::Kind::Float:
				desc = "IEEE 754 binary" + std::to_string(type.bit_width)
				     + " floating-point value.";
				break;
			case Type::Kind::Slice:
				{
					const std::string elem =
						type.element ? type.element->ToString() : std::string("<unknown>");
					if (type.is_const)
						desc = "Immutable slice view of `" + elem
						     + "` (pointer + `usize` length); every index is statically proved in "
						       "bounds.";
					else
						desc = std::string("Mutable")
						     + (is_noalias ? " non-aliasing (`noalias`)" : "") + " slice view of `"
						     + elem
						     + "` (pointer + `usize` length); every index is statically proved in "
						       "bounds.";
					break;
				}
			case Type::Kind::Array:
				{
					const std::string elem =
						type.element ? type.element->ToString() : std::string("<unknown>");
					desc = "Fixed-size array of " + std::to_string(type.array_length) + " `" + elem
					     + "` elements; every index is statically proved `< "
					     + std::to_string(type.array_length) + "`.";
					break;
				}
			case Type::Kind::DynamicArray:
				{
					const std::string elem =
						type.element ? type.element->ToString() : std::string("<unknown>");
					desc = "Runtime-extent array of `" + elem
					     + "` elements; every index is statically proved in bounds.";
					break;
				}
			case Type::Kind::Vector:
				{
					const std::string elem =
						type.element ? type.element->ToString() : std::string("<unknown>");
					const std::uint64_t total_bits =
						type.element ? type.array_length * type.element->bit_width : 0u;
					desc = "Portable "
					     + (total_bits > 0u ? std::to_string(total_bits) + "-bit " : std::string{})
					     + "SIMD vector of " + std::to_string(type.array_length) + " `" + elem
					     + "` lanes.";
					break;
				}
			case Type::Kind::VectorMask:
				desc = "Portable " + std::to_string(type.array_length)
				     + "-lane SIMD boolean predicate mask.";
				break;
			case Type::Kind::Pointer:
				{
					const std::string elem =
						type.element ? type.element->ToString() : std::string("<unknown>");
					desc = std::string(type.is_const ? "Read-only" : "Mutable")
					     + " raw pointer to `" + elem + "` (dereference requires `unsafe`).";
					break;
				}
			case Type::Kind::Struct:
				desc = "Value of `struct " + type.name + "`.";
				break;
			case Type::Kind::Union:
				desc = "Value of tagged `union " + type.name + "`.";
				break;
			case Type::Kind::Enum:
				desc = "Value of `enum " + type.name + "`.";
				break;
			default: break;
		}
		if (TypeContainsSecret(type))
		{
			if (!desc.empty())
				desc += ' ';
			desc += "Constant-time tainted (`secret`): branching, indexing, division, and "
			        "variable-time operations on this value are rejected at compile time.";
		}
		if (!type.refinement.empty())
		{
			if (!desc.empty())
				desc += ' ';
			desc += "Refinement type `" + type.refinement + "`.";
		}
		return desc;
	}

	std::optional<Type> TypeFromSyntaxFallback(const TypeSyntax& syn)
	{
		Type out;
		switch (syn.kind)
		{
			case TypeSyntax::Kind::Named:
				if (syn.name == "bool")
					out = Type::Bool();
				else if (syn.name == "void")
					out = Type::Void();
				else if (syn.name == "usize")
					out = Type::Integer(64, false, "usize");
				else if (syn.name == "isize")
					out = Type::Integer(64, true, "isize");
				else if (syn.name == "float16")
					out = Type::Float(16);
				else if (syn.name == "float32")
					out = Type::Float(32);
				else if (syn.name == "float64")
					out = Type::Float(64);
				else if (syn.name == "float128")
					out = Type::Float(128);
				else if (const auto vec = Type::ParseBuiltinVectorTypeName(syn.name))
					out = *vec;
				else if (syn.name.size() >= 2u && (syn.name[0] == 'u' || syn.name[0] == 'i'))
				{
					const bool digits = std::all_of(
						syn.name.begin() + 1,
						syn.name.end(),
						[](char c) { return std::isdigit(static_cast<unsigned char>(c)) != 0; }
					);
					if (!digits)
						return std::nullopt;
					std::uint32_t w = 0;
					for (std::size_t i = 1; i < syn.name.size(); ++i)
					{
						w = w * 10u + static_cast<std::uint32_t>(syn.name[i] - '0');
						if (w > 128u)
							return std::nullopt;
					}
					if (w == 0u)
						return std::nullopt;
					out = Type::Integer(w, syn.name[0] == 'i', syn.name);
				}
				else
					return std::nullopt;
				break;
			case TypeSyntax::Kind::Slice:
				{
					if (!syn.element)
						return std::nullopt;
					auto elem = TypeFromSyntaxFallback(*syn.element);
					if (!elem)
						return std::nullopt;
					if (syn.is_secret)
						elem->is_secret = true;
					out = Type::Slice(*elem, syn.is_const);
					break;
				}
			case TypeSyntax::Kind::Array:
				{
					if (!syn.element)
						return std::nullopt;
					auto elem = TypeFromSyntaxFallback(*syn.element);
					if (!elem)
						return std::nullopt;
					if (syn.is_secret)
						elem->is_secret = true;
					out = syn.array_length_expr ? Type::DynamicArray(*elem)
					                            : Type::Array(*elem, syn.array_length);
					break;
				}
			case TypeSyntax::Kind::Pointer:
				{
					if (!syn.element)
						return std::nullopt;
					auto elem = TypeFromSyntaxFallback(*syn.element);
					if (!elem)
						return std::nullopt;
					if (syn.is_secret)
						elem->is_secret = true;
					out = Type::Pointer(*elem, syn.is_const);
					break;
				}
		}
		if (syn.is_secret && out.kind != Type::Kind::Slice && out.kind != Type::Kind::Array
		    && out.kind != Type::Kind::Pointer)
			out.is_secret = true;
		if (syn.is_const && out.kind != Type::Kind::Slice && out.kind != Type::Kind::Pointer)
			out.is_const = true;
		return out;
	}

	std::string RenderMemberReceiverName(const Expr& expr, std::string_view fallback)
	{
		if (expr.kind == Expr::Kind::Name && !expr.text.empty())
			return expr.text;
		if (expr.kind == Expr::Kind::Member && expr.first && expr.first->kind == Expr::Kind::Name
		    && !expr.first->text.empty() && !expr.text.empty())
			return expr.first->text + "." + expr.text;
		return std::string(fallback);
	}

	std::string CombineHoverDocs(std::string_view user_doc, std::string_view semantic_doc)
	{
		if (user_doc.empty())
			return std::string(semantic_doc);
		if (semantic_doc.empty())
			return std::string(user_doc);
		return std::string(user_doc) + "\n\n" + std::string(semantic_doc);
	}

	struct KeywordHoverDoc
	{
		std::string_view signature;
		std::string_view documentation;
	};

	std::optional<KeywordHoverDoc> KeywordHoverNamed(std::string_view name)
	{
		static constexpr std::pair<std::string_view, KeywordHoverDoc> kKeywords[] = {
			{"secret",
			 {"(qualifier) secret",
			  "Constant-time taint qualifier. Branches, memory indices, division, and variable-time "
			  "shift counts depending on `secret` values are rejected at compile time; release "
			  "explicitly with `declassify(...)`."}},
			{"requires",
			 {"(contract) requires <expr>",
			  "Function precondition statically checked at every call site and assumed while "
			  "proving the function body."}},
			{"ensures",
			 {"(contract) ensures <expr>",
			  "Function postcondition proved on every return path (with the return value bound as "
			  "`result`) and assumed by callers."}},
			{"invariant",
			 {"(contract) invariant <expr>",
			  "Loop or struct invariant proved on entry and preserved across every iteration or "
			  "mutation."}},
			{"decreases",
			 {"(contract) decreases <expr>",
			  "Termination measure proved non-negative and strictly decreasing on every loop "
			  "iteration or recursive call."}},
			{"wrapping",
			 {"(block) wrapping { ... }",
			  "Opts into intentional two's-complement modular wraparound for integer arithmetic "
			  "inside the block."}},
			{"pure",
			 {"(qualifier) pure",
			  "Marks a function free of observable side effects so it may participate in "
			  "specifications and proofs."}},
			{"spec",
			 {"(declaration) spec",
			  "Compile-time specification function used in contracts and proofs; erased before "
			  "codegen with zero runtime cost."}},
			{"lemma",
			 {"(declaration) lemma",
			  "Verified proof lemma used to supply reusable mathematical facts to the prover; "
			  "erased before codegen."}},
			{"noalias",
			 {"(qualifier) noalias",
			  "Guarantees a slice or pointer parameter does not overlap any other mutable slice or "
			  "pointer parameter."}},
			{"out",
			 {"(qualifier) out",
			  "Pass-by-mutable-reference parameter; assignments to it are visible to the caller."}},
			{"reads",
			 {"(contract) reads <expr>",
			  "Frame clause declaring which memory locations a function may read."}},
			{"modifies",
			 {"(contract) modifies <expr>",
			  "Frame clause declaring which memory locations a function may mutate."}},
			{"assert",
			 {"(statement) assert <expr>",
			  "Static proof assertion discharged by the compiler at compile time with zero runtime "
			  "check."}},
			{"unsafe",
			 {"(qualifier) unsafe",
			  "Marks raw-pointer operations or FFI calls whose memory safety lies outside static "
			  "proof discharge."}},
		};
		for (const auto& [kw, doc]: kKeywords)
			if (kw == name)
				return doc;
		return std::nullopt;
	}

	// These limits bound only the extra completion work. Normal document parsing
	// remains authoritative and has no new acceptance or size restriction.
	constexpr std::size_t kRecoverySourceBytes = 1024u * 1024u;
	constexpr std::size_t kRecoveryWork = 16384;
	constexpr std::size_t kRecoveryDepth = 64;

	class RecoveryAstBounds
	{
	public:
		bool Check(const Module& module)
		{
			for (const auto& declaration : module.declarations)
			{
				if (!declaration || !Charge(1)) return false;
				if (const auto* f = declaration->function.get())
				{
					if (!Type(f->return_type, 2)) return false;
					for (const auto& p : f->parameters)
						if (!Charge(2) || !Type(p.type, 3)) return false;
					for (const auto& c : f->contracts)
						if (!Expression(c.get(), 2)) return false;
					for (const auto& e : f->ensures)
						if (!Expression(e.get(), 2)) return false;
					if (!Statement(f->body.get(), 2)) return false;
				}
				if (const auto* e = declaration->enumeration.get())
				{
					if (!Type(e->underlying_type, 2)) return false;
					for (const auto& c : e->cases)
						if (!Charge(2) || !Expression(c.value.get(), 3)) return false;
				}
				if (const auto* g = declaration->global.get())
					if (!Type(g->type, 2) || !Expression(g->value.get(), 2)) return false;
				if (const auto* s = declaration->structure.get())
				{
					for (const auto& f: s->fields)
						if (!Charge(2) || !Type(f.type, 3)) return false;
					for (const auto& inv: s->invariants)
						if (!Expression(inv.get(), 2)) return false;
				}
				if (const auto* u = declaration->tagged_union.get())
				{
					for (const auto& v: u->variants)
						if (!Charge(2) || !Type(v.type, 3)) return false;
				}
				if (const auto* a = declaration->type_alias.get())
					if (!Type(a->base_type, 2) || !Expression(a->predicate.get(), 2)) return false;
			}
			return true;
		}

	private:
		bool Charge(std::size_t depth)
		{
			if (depth > kRecoveryDepth || m_remaining == 0) return false;
			--m_remaining;
			return true;
		}
		bool Type(const TypeSyntax& type, std::size_t depth)
		{
			return Charge(depth) && (!type.element || Type(*type.element, depth + 1));
		}
		bool Expression(const Expr* expression, std::size_t depth)
		{
			if (!Charge(depth)) return false;
			if (!expression) return true;
			if (!Expression(expression->first.get(), depth + 1)
				|| !Expression(expression->second.get(), depth + 1)
				|| !Expression(expression->third.get(), depth + 1)) return false;
			for (const auto& argument : expression->arguments)
				if (!Expression(argument.get(), depth + 1)) return false;
			return true;
		}
		bool Statement(const Stmt* statement, std::size_t depth)
		{
			if (!Charge(depth)) return false;
			if (!statement) return true;
			if (!Type(statement->type, depth + 1)
				|| !Expression(statement->array_extent.get(), depth + 1)
				|| !Expression(statement->expression.get(), depth + 1)
				|| !Expression(statement->condition.get(), depth + 1)
				|| !Statement(statement->initializer.get(), depth + 1)
				|| !Statement(statement->iteration.get(), depth + 1)
				|| !Statement(statement->then_branch.get(), depth + 1)
				|| !Statement(statement->else_branch.get(), depth + 1)) return false;
			for (const auto& invariant : statement->invariants)
				if (!Expression(invariant.get(), depth + 1)) return false;
			for (const auto& child : statement->statements)
				if (!Statement(child.get(), depth + 1)) return false;
			for (const auto& pattern : statement->patterns)
				if (!Expression(pattern.get(), depth + 1)) return false;
			for (const auto& arm : statement->arms)
				if (!Statement(arm.get(), depth + 1)) return false;
			return true;
		}
		std::size_t m_remaining = kRecoveryWork;
	};

	struct CompletionRecovery
	{
		struct Delimiter { TokenKind kind; std::uint32_t offset; };
		std::array<Delimiter, kRecoveryDepth> open{};
		std::size_t size = 0;
		std::uint32_t cursor = 0;

		SourceSpan Scope(SourceSpan span, const Stmt* body = nullptr) const
		{
			const auto begin = body ? body->span.begin.offset : span.begin.offset;
			for (std::size_t i = 0; i < size; ++i)
				if (open[i].kind == TokenKind::LeftBrace && open[i].offset == begin)
				{
					// Only this ephemeral index uses the extended scope. Source/AST
					// spans and protocol diagnostics are never modified.
					span.end.offset = std::max(span.end.offset, cursor + 1);
					break;
				}
			return span;
		}
	};

	bool EndsInLineComment(std::string_view trivia)
	{
		std::size_t offset = 0;
		while ((offset = trivia.find('/', offset)) != std::string_view::npos)
		{
			if (trivia.substr(offset, 2) == "//")
			{
				offset = trivia.find('\n', offset + 2);
				if (offset == std::string_view::npos) return true;
			}
			else if (trivia.substr(offset, 2) == "/*")
			{
				offset = trivia.find("*/", offset + 2);
				if (offset == std::string_view::npos) return true;
				offset += 2;
			}
			else ++offset;
		}
		return false;
	}

	std::optional<CompletionRecovery> PrepareCompletionRecovery(
		std::string_view source, const Module& module, std::size_t cursor)
	{
		if (source.size() > kRecoverySourceBytes || cursor > source.size()) return std::nullopt;
		CompletionRecovery result;
		result.cursor = static_cast<std::uint32_t>(cursor);
		// Prefix lexing rejects a cursor inside a quoted literal/block comment.
		// Only delimiter positions are retained; neither source nor tokens are copied.
		Lexer lexer(source.substr(0, cursor));
		for (std::size_t work = 0; work < kRecoveryWork; ++work)
		{
			const Token token = lexer.Next();
			if (token.kind == TokenKind::End)
			{
				if (EndsInLineComment(token.leading_trivia) || HasErrors(lexer.TakeDiagnostics())
					|| !RecoveryAstBounds().Check(module)) return std::nullopt;
				return result;
			}
			switch (token.kind)
			{
				case TokenKind::LeftBrace:
				case TokenKind::LeftParen:
				case TokenKind::LeftBracket:
					if (result.size == result.open.size()) return std::nullopt;
					result.open[result.size++] = {token.kind, token.span.begin.offset};
					break;
				case TokenKind::RightBrace:
				case TokenKind::RightParen:
				case TokenKind::RightBracket:
				{
					const auto expected = token.kind == TokenKind::RightBrace ? TokenKind::LeftBrace
						: token.kind == TokenKind::RightParen ? TokenKind::LeftParen : TokenKind::LeftBracket;
					if (result.size == 0 || result.open[result.size - 1].kind != expected) return std::nullopt;
					--result.size;
					break;
				}
				default: break;
			}
		}
		return std::nullopt;
	}

	struct IndexedSymbol
	{
		std::string             name;
		std::string             detail;
		std::string             hover_signature;
		std::string             hover_semantic_doc;
		std::string             type_name;
		std::optional<Type>     semantic_type;
		std::string             canonical_decl;  // e.g. `get`, `S.field`, `E.Case` when `pub`
		SourceSpan              name_span;
		SourceSpan              full_span;
		SourceSpan              scope_span;
		DocRange                doc;
		std::vector<SourceSpan> invariant_spans;  // struct invariant spans where field is lexical
		int                     kind              = 13;
		bool                    top_level         = false;
		bool                    is_pub            = false;
		bool                    is_foreign_export = false;
		bool                    declaration_first = false;
		bool                    renameable        = true;
	};

	struct BuiltinMemberOccurrence
	{
		SourceSpan  span;
		std::string signature;
		std::string documentation;
	};

	struct ExternalOccurrence
	{
		SourceSpan  span;
		std::string key;       // e.g. `alias.sym` or `alias.Struct.field` or `<mod_name>`
		std::string alias;     // lexical alias spelling at this site (for capture checks)
		bool        is_module = false;
	};

	struct Occurrence
	{
		SourceSpan  span;
		std::size_t symbol_id                = 0;
		bool        declaration              = false;
		bool        unqualified_in_invariant = false;
	};

	struct ResolvedSymbol
	{
		const IndexedSymbol* symbol = nullptr;
		SourceSpan           occurrence_span;
	};

	class SymbolIndex
	{
	public:
		SymbolIndex(const Module& module, const SemanticModel& semantics,
			const CompletionRecovery* recovery = nullptr)
			: m_module(module)
			, m_semantics(semantics)
		{
			Build(recovery);
		}

		std::optional<ResolvedSymbol> ResolveAt(std::size_t offset) const
		{
			const Occurrence* best = nullptr;
			for (const Occurrence& occurrence: m_occurrences)
			{
				if (!ContainsOffset(occurrence.span, offset))
					continue;
				if (best == nullptr
				    || occurrence.span.end.offset - occurrence.span.begin.offset
				           < best->span.end.offset - best->span.begin.offset)
					best = &occurrence;
			}
			if (best == nullptr && offset > 0)
			{
				for (const Occurrence& occurrence: m_occurrences)
					if (ContainsOffset(occurrence.span, offset - 1))
					{
						if (best == nullptr
						    || occurrence.span.end.offset - occurrence.span.begin.offset
						           < best->span.end.offset - best->span.begin.offset)
							best = &occurrence;
					}
			}
			if (best == nullptr)
				return std::nullopt;
			return ResolvedSymbol{&m_symbols[best->symbol_id], best->span};
		}

		const IndexedSymbol* SymbolByNameSpan(const SourceSpan& span) const
		{
			for (const Occurrence& occurrence: m_occurrences)
				if (occurrence.declaration && occurrence.span.begin.offset == span.begin.offset)
					return &m_symbols[occurrence.symbol_id];
			return nullptr;
		}

		std::vector<SourceSpan> References(
			const IndexedSymbol& symbol,
			bool                 include_declaration
		) const
		{
			const std::size_t       id = static_cast<std::size_t>(&symbol - m_symbols.data());
			std::vector<SourceSpan> result;
			for (const Occurrence& occurrence: m_occurrences)
				if (occurrence.symbol_id == id && (include_declaration || !occurrence.declaration))
					result.push_back(occurrence.span);
			return result;
		}

		std::vector<const IndexedSymbol*> VisibleSymbols(std::size_t offset) const
		{
			std::vector<const IndexedSymbol*> result;
			// Inner declarations are indexed after their enclosing declarations.
			// Emit them first so completion deduplication retains the nearest type.
			for (auto it = m_symbols.rbegin(); it != m_symbols.rend(); ++it)
			{
				const IndexedSymbol& symbol = *it;
				if (symbol.kind == 22)
					continue;
				if (!symbol.top_level && !ContainsOffset(symbol.scope_span, offset))
					continue;
				if (symbol.declaration_first && symbol.name_span.begin.offset > offset)
					continue;
				result.push_back(&symbol);
			}
			return result;
		}

		const std::vector<IndexedSymbol>& Symbols() const { return m_symbols; }

		std::optional<ExternalOccurrence> ResolveExternalAt(std::size_t offset) const
		{
			const ExternalOccurrence* best = nullptr;
			for (const ExternalOccurrence& occ: m_external_occurrences)
			{
				if (!ContainsOffset(occ.span, offset))
					continue;
				if (best == nullptr
				    || occ.span.end.offset - occ.span.begin.offset
				           < best->span.end.offset - best->span.begin.offset)
					best = &occ;
			}
			if (best == nullptr && offset > 0)
			{
				for (const ExternalOccurrence& occ: m_external_occurrences)
					if (ContainsOffset(occ.span, offset - 1))
					{
						if (best == nullptr
						    || occ.span.end.offset - occ.span.begin.offset
						           < best->span.end.offset - best->span.begin.offset)
							best = &occ;
					}
			}
			if (!best)
				return std::nullopt;
			return *best;
		}

		std::vector<SourceSpan> ExternalReferences(const std::string& key, bool is_module) const
		{
			std::vector<SourceSpan> out;
			for (const ExternalOccurrence& occ: m_external_occurrences)
				if (occ.key == key && occ.is_module == is_module)
					out.push_back(occ.span);
			return out;
		}

		const std::vector<ExternalOccurrence>& ExternalOccurrences() const
		{
			return m_external_occurrences;
		}

		std::optional<BuiltinMemberOccurrence> ResolveBuiltinMemberAt(std::size_t offset) const
		{
			const BuiltinMemberOccurrence* best = nullptr;
			for (const BuiltinMemberOccurrence& occ: m_builtin_member_occurrences)
			{
				if (!ContainsOffset(occ.span, offset))
					continue;
				if (best == nullptr
				    || occ.span.end.offset - occ.span.begin.offset
				           < best->span.end.offset - best->span.begin.offset)
					best = &occ;
			}
			if (best == nullptr && offset > 0)
			{
				for (const BuiltinMemberOccurrence& occ: m_builtin_member_occurrences)
					if (ContainsOffset(occ.span, offset - 1))
					{
						if (best == nullptr
						    || occ.span.end.offset - occ.span.begin.offset
						           < best->span.end.offset - best->span.begin.offset)
							best = &occ;
					}
			}
			if (!best)
				return std::nullopt;
			return *best;
		}

		bool RenameWouldCapture(const IndexedSymbol& symbol, std::string_view new_name) const
		{
			if (symbol.name == new_name)
				return false;
			const std::size_t id = static_cast<std::size_t>(&symbol - m_symbols.data());
			// 1. Check sibling collision in the same scope (or top-level / import alias).
			if (symbol.top_level)
			{
				if (m_semantics.import_aliases.count(std::string(new_name)) != 0)
					return true;
				for (std::size_t i = 0; i < m_symbols.size(); ++i)
					if (i != id && m_symbols[i].top_level && m_symbols[i].name == new_name)
						return true;
			}
			else
			{
				for (std::size_t i = 0; i < m_symbols.size(); ++i)
				{
					if (i == id || m_symbols[i].name != new_name)
						continue;
					const IndexedSymbol& other = m_symbols[i];
					if (other.scope_span.begin.offset == symbol.scope_span.begin.offset
					    && other.scope_span.end.offset == symbol.scope_span.end.offset
					    && other.kind == symbol.kind)
						return true;
				}
			}
			// 2. Check if any reference to `symbol` falls inside a narrower/equal scope that
			//    already declares `new_name` (which would capture that reference).
			const bool is_member_kind = (symbol.kind == 8 || symbol.kind == 22);
			if (!is_member_kind)
			{
				for (const Occurrence& occ: m_occurrences)
				{
					if (occ.symbol_id != id)
						continue;
					const std::size_t off = occ.span.begin.offset;
					for (std::size_t i = 0; i < m_symbols.size(); ++i)
					{
						if (i == id || m_symbols[i].name != new_name)
							continue;
						const IndexedSymbol& other = m_symbols[i];
						if (other.kind == 22)
							continue;
						if (other.kind == 8)
						{
							// L31: A struct field with name `new_name` shadows a top-level
							// global inside that struct's invariant clauses.
							if (symbol.top_level)
							{
								for (const SourceSpan& ispan: other.invariant_spans)
									if (ContainsOffset(ispan, off))
										return true;
							}
							continue;
						}
						const bool other_visible =
							other.top_level
							|| (ContainsOffset(other.scope_span, off)
							    && (!other.declaration_first
							        || other.name_span.begin.offset <= off));
						if (!other_visible)
							continue;
						const bool other_narrower_or_equal =
							symbol.top_level
							|| (!other.top_level
							    && other.scope_span.begin.offset >= symbol.scope_span.begin.offset
							    && other.scope_span.end.offset <= symbol.scope_span.end.offset);
						if (other_narrower_or_equal)
							return true;
					}
				}
				// 3. Check if any reference to an existing symbol named `new_name` lies inside
				//    `symbol`'s visibility range (so `symbol` renamed to `new_name` would capture it).
				for (const Occurrence& occ: m_occurrences)
				{
					if (occ.symbol_id == id)
						continue;
					const IndexedSymbol& other = m_symbols[occ.symbol_id];
					if (other.name != new_name || other.kind == 8 || other.kind == 22)
						continue;
					const std::size_t off = occ.span.begin.offset;
					const bool sym_visible_at_other =
						symbol.top_level
						|| (ContainsOffset(symbol.scope_span, off)
						    && (!symbol.declaration_first
						        || symbol.name_span.begin.offset <= off));
					if (!sym_visible_at_other)
						continue;
					const bool sym_narrower_or_equal =
						other.top_level
						|| (!symbol.top_level
						    && symbol.scope_span.begin.offset >= other.scope_span.begin.offset
						    && symbol.scope_span.end.offset <= other.scope_span.end.offset);
					if (sym_narrower_or_equal)
						return true;
				}
				// 4. L18: Check if renaming a local/param to `new_name` would capture a live
				//    import alias reference inside `symbol`'s scope.
				if (!symbol.top_level)
				{
					for (const ExternalOccurrence& ext: m_external_occurrences)
					{
						if (!ext.is_module || ext.alias != new_name)
							continue;
						const std::size_t off = ext.span.begin.offset;
						if (ContainsOffset(symbol.scope_span, off)
						    && (!symbol.declaration_first
						        || symbol.name_span.begin.offset <= off))
							return true;
					}
				}
			}
			else if (symbol.kind == 8 && !symbol.invariant_spans.empty())
			{
				// L31: Renaming a struct field to `new_name` captures any unqualified reference
				// to an outer/top-level symbol named `new_name` inside the struct's invariants,
				// or a field reference inside the invariant if `new_name` is already in scope.
				for (const Occurrence& occ: m_occurrences)
				{
					if (occ.symbol_id == id)
						continue;
					const IndexedSymbol& other = m_symbols[occ.symbol_id];
					if (other.name != new_name)
						continue;
					const std::size_t off = occ.span.begin.offset;
					for (const SourceSpan& ispan: symbol.invariant_spans)
						if (ContainsOffset(ispan, off))
							return true;
				}
			}
			return false;
		}

	private:
		std::size_t AddSymbol(IndexedSymbol symbol, bool declaration = true)
		{
			const std::size_t id = m_symbols.size();
			m_symbols.push_back(std::move(symbol));
			if (declaration)
				m_occurrences.push_back({m_symbols.back().name_span, id, true});
			return id;
		}

		void AddReference(std::size_t symbol, const SourceSpan& span)
		{
			m_occurrences.push_back({span, symbol, false});
		}

		std::optional<std::size_t> Lookup(std::string_view name) const
		{
			for (auto scope = m_scopes.rbegin(); scope != m_scopes.rend(); ++scope)
			{
				auto found = scope->find(std::string(name));
				if (found != scope->end())
					return found->second;
			}
			auto found = m_top_level.find(std::string(name));
			return found == m_top_level.end() ? std::nullopt
			                                  : std::optional<std::size_t>(found->second);
		}

		void PushScope(const SourceSpan& span, const CompletionRecovery* recovery,
			const Stmt* body = nullptr)
		{
			m_scopes.emplace_back();
			m_scope_spans.push_back(recovery ? recovery->Scope(span, body) : span);
		}

		void PopScope()
		{
			m_scopes.pop_back();
			m_scope_spans.pop_back();
		}

		void AddExternalRef(
			std::string       key,
			const SourceSpan& span,
			bool              is_module = false,
			std::string       alias     = {}
		)
		{
			if (span.end.offset > span.begin.offset && !key.empty())
				m_external_occurrences.push_back(
					ExternalOccurrence{span, std::move(key), std::move(alias), is_module}
				);
		}

		void AddBuiltinMemberRef(
			const SourceSpan& span,
			std::string       signature,
			std::string       documentation
		)
		{
			if (span.end.offset > span.begin.offset && !signature.empty())
				m_builtin_member_occurrences.push_back(
					BuiltinMemberOccurrence{span, std::move(signature), std::move(documentation)}
				);
		}

		std::size_t AddLocal(
			std::string         name,
			std::string         detail,
			const SourceSpan&   name_span,
			const SourceSpan&   full_span,
			int                 kind,
			bool                declaration_first,
			bool                renameable         = true,
			bool                add_decl_occ       = true,
			std::string         type_name          = {},
			std::string         hover_signature    = {},
			std::string         hover_semantic_doc = {},
			std::optional<Type> semantic_type      = std::nullopt
		)
		{
			IndexedSymbol symbol;
			symbol.name               = std::move(name);
			symbol.detail             = std::move(detail);
			symbol.hover_signature    = std::move(hover_signature);
			symbol.hover_semantic_doc = std::move(hover_semantic_doc);
			symbol.type_name          = std::move(type_name);
			symbol.semantic_type      = std::move(semantic_type);
			symbol.name_span          = name_span;
			symbol.full_span          = full_span;
			symbol.scope_span         = m_scope_spans.empty() ? m_module.span : m_scope_spans.back();
			symbol.kind               = kind;
			symbol.declaration_first  = declaration_first;
			symbol.renameable         = renameable;
			const std::size_t id      = AddSymbol(std::move(symbol), add_decl_occ);
			if (!m_scopes.empty())
				m_scopes.back().try_emplace(m_symbols[id].name, id);
			return id;
		}

		void Build(const CompletionRecovery* recovery)
		{
			for (const auto& declaration: m_module.declarations)
			{
				IndexedSymbol symbol;
				symbol.top_level  = true;
				symbol.scope_span = m_module.span;
				symbol.doc        = declaration->doc;
				if (declaration->function)
				{
					const FunctionDecl& function = *declaration->function;
					symbol.name                  = function.name;
					symbol.detail                = RenderFunction(function);
					symbol.hover_signature =
						FormatSignatureTextForHover(symbol.detail, kHoverMaxCols);
					if (function.is_spec)
						symbol.hover_semantic_doc =
							"Compile-time specification function (erased before codegen).";
					else if (function.is_lemma)
						symbol.hover_semantic_doc =
							"Verified proof lemma (erased before codegen).";
					symbol.name_span             = function.name_span;
					symbol.full_span             = function.span;
					symbol.kind                  = 12;
					symbol.is_pub                = function.is_pub;
					symbol.is_foreign_export =
						function.export_linkage != ExportLinkage::None;
					if (function.is_pub)
						symbol.canonical_decl = function.name;
				}
				else if (declaration->enumeration)
				{
					const EnumDecl& enumeration = *declaration->enumeration;
					symbol.name                 = enumeration.name;
					symbol.detail =
						"enum " + enumeration.name + ": " + RenderType(enumeration.underlying_type);
					symbol.hover_signature = symbol.detail;
					symbol.hover_semantic_doc =
						"Enumeration with " + std::to_string(enumeration.cases.size())
						+ (enumeration.cases.size() == 1u ? " case." : " cases.");
					symbol.name_span = enumeration.name_span;
					symbol.full_span = enumeration.span;
					symbol.kind      = 10;
					symbol.is_pub    = enumeration.is_pub;
					if (enumeration.is_pub)
						symbol.canonical_decl = enumeration.name;
				}
				else if (declaration->structure)
				{
					const StructDecl& structure = *declaration->structure;
					symbol.name                 = structure.name;
					symbol.detail               = "struct " + structure.name;
					if (const auto found = m_semantics.structs.find(structure.name);
					    found != m_semantics.structs.end() && found->second.layout_valid)
						symbol.detail += " (size " + std::to_string(found->second.size)
						               + ", align " + std::to_string(found->second.align) + ")";
					symbol.hover_signature = symbol.detail;
					symbol.hover_semantic_doc =
						"Struct type with " + std::to_string(structure.fields.size())
						+ (structure.fields.size() == 1u ? " field." : " fields.");
					if (const auto found = m_semantics.structs.find(structure.name);
					    found != m_semantics.structs.end() && found->second.contains_secret)
						symbol.hover_semantic_doc +=
							" Contains `secret` fields (constant-time enforced).";
					symbol.name_span = structure.name_span;
					symbol.full_span = structure.span;
					symbol.kind      = 23;
					symbol.is_pub    = structure.is_pub;
					if (structure.is_pub)
						symbol.canonical_decl = structure.name;
				}
				else if (declaration->tagged_union)
				{
					const UnionDecl& tagged = *declaration->tagged_union;
					symbol.name             = tagged.name;
					symbol.detail           = "union " + tagged.name;
					if (const auto found = m_semantics.unions.find(tagged.name);
					    found != m_semantics.unions.end() && found->second.layout_valid)
						symbol.detail += " (size " + std::to_string(found->second.size)
						               + ", align " + std::to_string(found->second.align) + ")";
					symbol.hover_signature = symbol.detail;
					symbol.hover_semantic_doc =
						"Tagged union with " + std::to_string(tagged.variants.size())
						+ (tagged.variants.size() == 1u ? " variant." : " variants.");
					symbol.name_span = tagged.name_span;
					symbol.full_span = tagged.span;
					symbol.kind      = 10;
					symbol.is_pub    = tagged.is_pub;
					if (tagged.is_pub)
						symbol.canonical_decl = tagged.name;
				}
				else if (declaration->type_alias)
				{
					const TypeAliasDecl& alias = *declaration->type_alias;
					symbol.name                = alias.name;
					symbol.detail              = std::string(alias.is_pub ? "pub " : "")
					                + (alias.is_must_use ? "must_use " : "") + "type " + alias.name
					                + " = " + RenderType(alias.base_type)
					                + (alias.predicate ? " where ..." : "");
					symbol.hover_signature = symbol.detail;
					if (const auto ait = m_semantics.type_aliases.find(alias.name);
					    ait != m_semantics.type_aliases.end() && !ait->second.base_type.IsError())
						symbol.hover_semantic_doc =
							(alias.predicate ? "Refinement type alias. " : "Type alias. ")
							+ DescribeTypeSemantics(ait->second.base_type);
					symbol.name_span = alias.name_span;
					symbol.full_span = alias.span;
					symbol.kind      = 23;
					symbol.is_pub    = alias.is_pub;
					if (alias.is_pub)
						symbol.canonical_decl = alias.name;
				}
				else if (declaration->global)
				{
					const GlobalDecl& global = *declaration->global;
					symbol.name              = global.name;
					symbol.detail    = "const " + RenderType(global.type) + " " + global.name;
					symbol.hover_signature = "(constant) " + symbol.detail;
					std::optional<Type> gtype;
					if (const auto git = m_semantics.globals.find(global.name);
					    git != m_semantics.globals.end() && !git->second.type.IsError())
						gtype = git->second.type;
					else
						gtype = TypeFromSyntaxFallback(global.type);
					symbol.semantic_type = gtype;
					symbol.hover_semantic_doc = "Module constant.";
					if (gtype)
					{
						const std::string tdesc = DescribeTypeSemantics(*gtype);
						if (!tdesc.empty())
							symbol.hover_semantic_doc += " " + tdesc;
					}
					symbol.name_span = global.name_span;
					symbol.full_span = global.span;
					symbol.kind      = 14;
					symbol.is_pub    = global.is_pub;
					if (global.is_pub)
						symbol.canonical_decl = global.name;
				}
				else
					continue;
				const std::size_t id = AddSymbol(std::move(symbol));
				m_top_level.try_emplace(m_symbols[id].name, id);
			}

			for (const auto& declaration: m_module.declarations)
			{
				if (declaration->enumeration)
				{
					const EnumDecl& enumeration = *declaration->enumeration;
					for (const EnumCase& item: enumeration.cases)
					{
						IndexedSymbol symbol;
						symbol.name               = item.name;
						symbol.detail             = enumeration.name + "." + item.name;
						symbol.hover_signature    = "(variant) " + symbol.detail;
						symbol.hover_semantic_doc = "Case of `enum " + enumeration.name + "`.";
						symbol.name_span          = item.name_span;
						symbol.full_span     = item.span;
						symbol.scope_span    = enumeration.span;
						symbol.doc           = item.doc;
						symbol.kind          = 22;
						symbol.is_pub        = enumeration.is_pub;
						if (enumeration.is_pub)
							symbol.canonical_decl = enumeration.name + "." + item.name;
						const std::size_t id = AddSymbol(std::move(symbol));
						m_enum_cases.emplace(enumeration.name + "." + item.name, id);
						auto [unique, inserted] = m_unique_cases.emplace(item.name, id);
						if (!inserted)
							unique->second = std::numeric_limits<std::size_t>::max();
					}
				}
				else if (declaration->structure)
				{
					const StructDecl& structure = *declaration->structure;
					std::vector<SourceSpan> inv_spans;
					for (const auto& inv: structure.invariants)
						if (inv)
							inv_spans.push_back(inv->span);
					const auto struct_sym_it = m_semantics.structs.find(structure.name);
					for (const StructField& field: structure.fields)
					{
						IndexedSymbol field_symbol;
						field_symbol.name       = field.name;
						field_symbol.detail =
							std::string(field.is_const && !field.type.is_const ? "const " : "")
							+ RenderType(field.type) + " " + structure.name + "." + field.name;
						field_symbol.hover_signature = "(field) " + field_symbol.detail;
						std::optional<Type> ftype;
						if (struct_sym_it != m_semantics.structs.end())
						{
							if (const auto fi = struct_sym_it->second.field_indices.find(field.name);
							    fi != struct_sym_it->second.field_indices.end()
							    && fi->second < struct_sym_it->second.fields.size())
								ftype = struct_sym_it->second.fields[fi->second].type;
						}
						if (!ftype)
							ftype = TypeFromSyntaxFallback(field.type);
						field_symbol.semantic_type = ftype;
						field_symbol.hover_semantic_doc =
							"Field of `struct " + structure.name + "`.";
						if (ftype)
						{
							const std::string tdesc = DescribeTypeSemantics(*ftype);
							if (!tdesc.empty())
								field_symbol.hover_semantic_doc += " " + tdesc;
						}
						field_symbol.name_span       = field.name_span;
						field_symbol.full_span       = field.span;
						field_symbol.scope_span      = structure.span;
						field_symbol.doc             = field.doc;
						field_symbol.invariant_spans = inv_spans;
						field_symbol.kind            = 8;
						field_symbol.is_pub          = structure.is_pub;
						if (structure.is_pub)
							field_symbol.canonical_decl = structure.name + "." + field.name;
						const std::size_t fid = AddSymbol(std::move(field_symbol));
						m_struct_fields.emplace(structure.name + "." + field.name, fid);
					}
				}
				else if (declaration->tagged_union)
				{
					const UnionDecl& tagged = *declaration->tagged_union;
					for (const UnionVariant& variant: tagged.variants)
					{
						IndexedSymbol var_symbol;
						var_symbol.name       = variant.name;
						var_symbol.detail     = RenderType(variant.type) + " " + tagged.name + "."
						                      + variant.name;
						var_symbol.hover_signature    = "(variant) " + var_symbol.detail;
						var_symbol.hover_semantic_doc = "Variant of `union " + tagged.name + "`.";
						var_symbol.name_span          = variant.name_span;
						var_symbol.full_span  = variant.span;
						var_symbol.scope_span = tagged.span;
						var_symbol.doc        = variant.doc;
						var_symbol.kind       = 22;
						var_symbol.is_pub     = tagged.is_pub;
						if (tagged.is_pub)
							var_symbol.canonical_decl = tagged.name + "." + variant.name;
						const std::size_t vid = AddSymbol(std::move(var_symbol));
						m_enum_cases.emplace(tagged.name + "." + variant.name, vid);
					}
				}
			}

			for (const auto& declaration: m_module.declarations)
			{
				if (declaration->function)
					WalkFunction(*declaration->function, recovery);
				else if (declaration->enumeration)
				{
					WalkType(declaration->enumeration->underlying_type);
					for (const EnumCase& item: declaration->enumeration->cases)
						WalkExpression(item.value.get());
				}
				else if (declaration->structure)
				{
					const StructDecl& structure = *declaration->structure;
					for (const StructField& field: structure.fields)
						WalkType(field.type);
					if (!structure.invariants.empty())
					{
						PushScope(structure.span, nullptr);
						for (const StructField& field: structure.fields)
						{
							if (const auto fit =
							        m_struct_fields.find(structure.name + "." + field.name);
							    fit != m_struct_fields.end())
								m_scopes.back().try_emplace(field.name, fit->second);
						}
						for (const auto& invariant: structure.invariants)
							WalkExpression(invariant.get());
						PopScope();
					}
				}
				else if (declaration->tagged_union)
				{
					for (const UnionVariant& variant: declaration->tagged_union->variants)
						WalkType(variant.type);
				}
				else if (declaration->type_alias)
				{
					const TypeAliasDecl& alias = *declaration->type_alias;
					WalkType(alias.base_type);
					if (alias.predicate)
					{
						// L13: Bind refinement `self` in a dedicated non-renamable scope so
						// globals named `self` never capture or rewrite refinement predicates.
						PushScope(alias.predicate->span, nullptr);
						AddLocal(
							"self",
							RenderType(alias.base_type) + " self",
							alias.name_span,
							alias.predicate->span,
							13,
							false,
							false,
							false
						);
						WalkExpression(alias.predicate.get());
						PopScope();
					}
				}
				else if (declaration->global)
				{
					WalkType(declaration->global->type);
					WalkExpression(declaration->global->value.get());
				}
			}
		}

		void WalkFunction(const FunctionDecl& function, const CompletionRecovery* recovery)
		{
			WalkType(function.return_type);
			const SourceSpan scope = recovery ? recovery->Scope(function.span, function.body.get())
				: function.span;
			PushScope(scope, nullptr);
			m_current_function = function.name;
			m_function_labels.clear();
			const auto fn_sym_it = m_semantics.functions.find(function.name);
			for (std::size_t p_idx = 0; p_idx < function.parameters.size(); ++p_idx)
			{
				const Parameter& parameter = function.parameters[p_idx];
				WalkType(parameter.type);
				std::string detail;
				if (parameter.noalias)
					detail += "noalias ";
				if (parameter.out)
					detail += "out ";
				if (parameter.is_consume)
					detail += "consume ";
				detail += RenderType(parameter.type) + " " + parameter.name;
				std::string         p_type_name;
				std::optional<Type> p_sem_type;
				if (fn_sym_it != m_semantics.functions.end()
				    && p_idx < fn_sym_it->second.parameters.size())
				{
					const Type& pt = fn_sym_it->second.parameters[p_idx].type;
					if (!pt.IsError())
						p_sem_type = pt;
					if (pt.kind == Type::Kind::Struct)
						p_type_name = pt.name;
					else if (pt.kind == Type::Kind::Pointer && pt.element
					         && pt.element->kind == Type::Kind::Struct)
						p_type_name = pt.element->name;
				}
				if (!p_sem_type)
					p_sem_type = TypeFromSyntaxFallback(parameter.type);

				std::string p_doc;
				if (parameter.out)
					p_doc = "Mutable out-parameter of `" + function.name + "`.";
				else if (parameter.is_consume)
					p_doc = "Consumed parameter of `" + function.name + "`.";
				else
					p_doc = "Parameter of `" + function.name + "`.";
				if (p_sem_type)
				{
					const std::string tdesc = DescribeTypeSemantics(*p_sem_type, parameter.noalias);
					if (!tdesc.empty())
						p_doc += " " + tdesc;
				}
				std::vector<std::string> req_clauses;
				for (const auto& c: function.contracts)
					if (c && ExprMentionsIdentifier(c.get(), parameter.name))
						req_clauses.push_back("`" + RenderExtentExpression(*c) + "`");
				std::vector<std::string> ens_clauses;
				for (const auto& e: function.ensures)
					if (e && ExprMentionsIdentifier(e.get(), parameter.name))
						ens_clauses.push_back("`" + RenderExtentExpression(*e) + "`");
				if (!req_clauses.empty())
				{
					p_doc += "\n\n";
					p_doc += req_clauses.size() == 1u ? "Precondition: " : "Preconditions: ";
					for (std::size_t ci = 0; ci < req_clauses.size(); ++ci)
					{
						if (ci > 0u)
							p_doc += ", ";
						p_doc += req_clauses[ci];
					}
					p_doc += '.';
				}
				if (!ens_clauses.empty())
				{
					p_doc += "\n\n";
					p_doc += ens_clauses.size() == 1u ? "Postcondition: " : "Postconditions: ";
					for (std::size_t ci = 0; ci < ens_clauses.size(); ++ci)
					{
						if (ci > 0u)
							p_doc += ", ";
						p_doc += ens_clauses[ci];
					}
					p_doc += '.';
				}
				const std::string p_hover_sig = "(parameter) " + detail;
				AddLocal(
					parameter.name,
					std::move(detail),
					parameter.name_span,
					parameter.span,
					13,
					false,
					true,
					true,
					std::move(p_type_name),
					p_hover_sig,
					std::move(p_doc),
					std::move(p_sem_type)
				);
			}
			for (const auto& contract: function.contracts)
				WalkExpression(contract.get());
			for (const auto& target: function.modifies)
				WalkExpression(target.get());
			for (const auto& target: function.reads)
				WalkExpression(target.get());
			WalkExpression(function.decreases.get());
			if (!function.ensures.empty())
			{
				PushScope(scope, nullptr);
				if (function.return_type.name != "void")
				{
					std::optional<Type> rtype;
					if (fn_sym_it != m_semantics.functions.end()
					    && !fn_sym_it->second.return_type.IsError())
						rtype = fn_sym_it->second.return_type;
					else
						rtype = TypeFromSyntaxFallback(function.return_type);
					const std::string rdetail = RenderType(function.return_type) + " result";
					std::string       rdoc    = "Return value of `" + function.name + "` in postcondition.";
					if (rtype)
					{
						const std::string tdesc = DescribeTypeSemantics(*rtype);
						if (!tdesc.empty())
							rdoc += " " + tdesc;
					}
					AddLocal(
						"result",
						rdetail,
						function.return_type.span,
						function.span,
						13,
						false,
						false,
						false,
						{},
						"(postcondition) " + rdetail,
						std::move(rdoc),
						std::move(rtype)
					);
				}
				for (const auto& ensure: function.ensures)
					WalkExpression(ensure.get());
				PopScope();
			}
			CollectLabels(function.body.get(), scope);
			WalkStatement(function.body.get(), recovery);
			m_function_labels.clear();
			m_current_function.clear();
			PopScope();
		}

		void CollectLabels(const Stmt* statement, const SourceSpan& function_span)
		{
			if (statement == nullptr)
				return;
			if (statement->kind == Stmt::Kind::Label)
			{
				IndexedSymbol symbol;
				symbol.name              = statement->name;
				symbol.detail            = "label " + statement->name;
				symbol.name_span         = statement->name_span;
				symbol.full_span         = statement->span;
				symbol.scope_span        = function_span;
				symbol.kind              = 13;
				symbol.declaration_first = false;
				const std::size_t id     = AddSymbol(std::move(symbol));
				m_function_labels.try_emplace(statement->name, id);
			}
			for (const auto& child: statement->statements)
				CollectLabels(child.get(), function_span);
			for (const auto& arm: statement->arms)
				CollectLabels(arm.get(), function_span);
			CollectLabels(statement->initializer.get(), function_span);
			CollectLabels(statement->iteration.get(), function_span);
			CollectLabels(statement->then_branch.get(), function_span);
			CollectLabels(statement->else_branch.get(), function_span);
		}

		void WalkType(const TypeSyntax& type)
		{
			if (type.element)
				WalkType(*type.element);
			if (type.array_length_expr)
				WalkExpression(type.array_length_expr.get());
			if (type.kind != TypeSyntax::Kind::Named)
				return;
			auto symbol = m_top_level.find(type.name);
			if (symbol != m_top_level.end()
			    && (m_symbols[symbol->second].kind == 10 || m_symbols[symbol->second].kind == 23))
			{
				AddReference(symbol->second, type.span);
				return;
			}
			const std::size_t dot = type.name.rfind('.');
			if (dot != std::string::npos)
			{
				const std::string alias = type.name.substr(0, dot);
				const std::string tail  = type.name.substr(dot + 1);
				if (const auto ait = m_semantics.import_aliases.find(alias);
				    ait != m_semantics.import_aliases.end())
				{
					// L20: Index the module alias token separately from the tail type name.
					SourceSpan alias_span = type.span;
					alias_span.end.offset =
						std::min<std::uint32_t>(
							type.span.end.offset,
							type.span.begin.offset + static_cast<std::uint32_t>(alias.size())
						);
					AddExternalRef(ait->second, alias_span, true, alias);
					AddExternalRef(type.name, TailSpan(type.span, tail), false);
				}
			}
		}

		void WalkStatement(const Stmt* statement, const CompletionRecovery* recovery)
		{
			if (statement == nullptr)
				return;
			switch (statement->kind)
			{
				case Stmt::Kind::Block:
					PushScope(statement->span, recovery, statement->then_branch.get());
					for (const auto& child: statement->statements)
						WalkStatement(child.get(), recovery);
					PopScope();
					break;
				case Stmt::Kind::Variable:
					{
						WalkType(statement->type);
						WalkExpression(statement->array_extent.get());
						WalkExpression(statement->expression.get());
						std::string         type = RenderLocalType(*statement);
						std::string         v_type_name;
						std::optional<Type> v_sem_type;
						auto                known = m_semantics.statement_types.find(statement);
						if (!statement->array_extent && known != m_semantics.statement_types.end()
						    && !known->second.IsError())
						{
							type       = known->second.ToString();
							v_sem_type = known->second;
							if (known->second.kind == Type::Kind::Struct)
								v_type_name = known->second.name;
							else if (known->second.kind == Type::Kind::Pointer
							         && known->second.element
							         && known->second.element->kind == Type::Kind::Struct)
								v_type_name = known->second.element->name;
						}
						if (!v_sem_type)
						{
							if (known != m_semantics.statement_types.end()
							    && !known->second.IsError())
								v_sem_type = known->second;
							else
								v_sem_type = TypeFromSyntaxFallback(statement->type);
						}
						const bool type_already_const = type.rfind("const ", 0) == 0;
						const std::string detail =
							std::string(statement->is_const && !type_already_const ? "const " : "")
							+ type + " " + statement->name;
						const std::string hover_sig =
							std::string(statement->is_const ? "(const local) " : "(local) ")
							+ detail;
						std::string v_doc = statement->is_const ? "Immutable local variable"
						                                        : "Local variable";
						if (!m_current_function.empty())
							v_doc += " in `" + m_current_function + "`";
						v_doc += '.';
						if (v_sem_type)
						{
							const std::string tdesc = DescribeTypeSemantics(*v_sem_type);
							if (!tdesc.empty())
								v_doc += " " + tdesc;
						}
						AddLocal(
							statement->name,
							detail,
							statement->name_span,
							statement->span,
							statement->is_const ? 14 : 13,
							true,
							true,
							true,
							std::move(v_type_name),
							hover_sig,
							std::move(v_doc),
							std::move(v_sem_type)
						);
						if (statement->else_branch)
							WalkStatement(statement->else_branch.get(), recovery);
						break;
					}
				case Stmt::Kind::Expression: WalkExpression(statement->expression.get()); break;
				case Stmt::Kind::Assignment:
					WalkExpression(statement->condition.get());
					WalkExpression(statement->expression.get());
					break;
				case Stmt::Kind::Return: WalkExpression(statement->expression.get()); break;
				case Stmt::Kind::If:
					WalkExpression(statement->condition.get());
					WalkStatement(statement->then_branch.get(), recovery);
					WalkStatement(statement->else_branch.get(), recovery);
					break;
				case Stmt::Kind::While:
					WalkExpression(statement->condition.get());
					for (const auto& invariant: statement->invariants)
						WalkExpression(invariant.get());
					WalkExpression(statement->decreases.get());
					WalkStatement(statement->then_branch.get(), recovery);
					break;
				case Stmt::Kind::RangeFor:
					WalkType(statement->type);
					WalkExpression(statement->expression.get());
					PushScope(
						statement->then_branch ? statement->then_branch->span : statement->span, recovery
					);
					{
						const std::string rdetail = RenderType(statement->type) + " " + statement->name;
						std::optional<Type> rtype = TypeFromSyntaxFallback(statement->type);
						std::string rdoc = "Loop variable";
						if (!m_current_function.empty())
							rdoc += " in `" + m_current_function + "`";
						rdoc += '.';
						if (rtype)
						{
							const std::string tdesc = DescribeTypeSemantics(*rtype);
							if (!tdesc.empty())
								rdoc += " " + tdesc;
						}
						AddLocal(
							statement->name,
							rdetail,
							statement->name_span,
							statement->span,
							13,
							false,
							true,
							true,
							{},
							"(local) " + rdetail,
							std::move(rdoc),
							std::move(rtype)
						);
					}
					WalkStatement(statement->then_branch.get(), recovery);
					PopScope();
					break;
				case Stmt::Kind::CFor:
					PushScope(statement->span, recovery, statement->then_branch.get());
					WalkStatement(statement->initializer.get(), recovery);
					WalkExpression(statement->condition.get());
					for (const auto& invariant: statement->invariants)
						WalkExpression(invariant.get());
					WalkExpression(statement->decreases.get());
					WalkStatement(statement->iteration.get(), recovery);
					WalkStatement(statement->then_branch.get(), recovery);
					PopScope();
					break;
				case Stmt::Kind::Match:
					{
						WalkExpression(statement->expression.get());
						const auto            union_arms = m_semantics.union_match_arms.find(statement);
						const ExpressionInfo* match_info = m_semantics.Get(statement->expression.get());
						const std::string     match_union_name =
							(match_info && match_info->type.kind == Type::Kind::Union)
								? match_info->type.name
								: std::string{};
						for (std::size_t index = 0; index < statement->arms.size(); ++index)
						{
							const UnionMatchArmInfo* arm_info =
								(union_arms != m_semantics.union_match_arms.end()
								 && index < union_arms->second.size()
								 && union_arms->second[index].has_value())
									? &*union_arms->second[index]
									: nullptr;
							if (index < statement->patterns.size() && statement->patterns[index])
							{
								const Expr* pat = statement->patterns[index].get();
								if (arm_info && !match_union_name.empty())
								{
									// L14 & L15: Index the union variant selector directly from
									// semantic match-arm metadata and skip walking the payload
									// binder argument as a value use of an outer variable.
									const Expr* selector =
										(pat->kind == Expr::Kind::Call && pat->first)
											? pat->first.get()
											: pat;
									if (selector)
									{
										if (selector->kind == Expr::Kind::Member && selector->first
										    && selector->first->kind == Expr::Kind::Name)
										{
											if (const auto tit =
											        m_top_level.find(selector->first->text);
											    tit != m_top_level.end())
												AddReference(
													tit->second,
													EffectiveNameSpan(*selector->first)
												);
											else if (const auto ait =
											             m_semantics.import_aliases.find(
															 selector->first->text
														 );
											         ait != m_semantics.import_aliases.end())
												AddExternalRef(
													ait->second,
													EffectiveNameSpan(*selector->first),
													true,
													selector->first->text
												);
										}
										else if (selector->kind == Expr::Kind::Member
										         && selector->first
										         && selector->first->kind == Expr::Kind::Member
										         && selector->first->first
										         && selector->first->first->kind == Expr::Kind::Name)
										{
											if (const auto ait =
											        m_semantics.import_aliases.find(
														selector->first->first->text
													);
											    ait != m_semantics.import_aliases.end())
											{
												AddExternalRef(
													ait->second,
													EffectiveNameSpan(*selector->first->first),
													true,
													selector->first->first->text
												);
												AddExternalRef(
													selector->first->first->text + "."
														+ selector->first->text,
													EffectiveNameSpan(*selector->first),
													false
												);
											}
										}
										const std::string full =
											match_union_name + "." + selector->text;
										const SourceSpan vspan = EffectiveNameSpan(*selector);
										if (const auto vit = m_enum_cases.find(full);
										    vit != m_enum_cases.end())
											AddReference(vit->second, vspan);
										else if (match_union_name.find('.') != std::string::npos)
											AddExternalRef(full, vspan, false);
									}
								}
								else
									WalkExpression(pat);
							}
							if (arm_info && arm_info->has_payload && !arm_info->binding_name.empty())
							{
								const Expr* bind_expr =
									static_cast<const Expr*>(arm_info->binding_symbol);
								const SourceSpan bind_span =
									bind_expr ? EffectiveNameSpan(*bind_expr)
									          : statement->arms[index]->span;
								PushScope(statement->arms[index]->span, recovery);
								AddLocal(
									arm_info->binding_name,
									arm_info->payload_type.ToString() + " "
										+ arm_info->binding_name,
									bind_span,
									bind_expr ? bind_expr->span : statement->arms[index]->span,
									13,
									false
								);
								WalkStatement(statement->arms[index].get(), recovery);
								PopScope();
							}
							else
								WalkStatement(statement->arms[index].get(), recovery);
						}
						break;
					}
				case Stmt::Kind::Break:
				case Stmt::Kind::Continue: break;
				case Stmt::Kind::Goto:
					if (const auto target = m_function_labels.find(statement->name);
					    target != m_function_labels.end())
						AddReference(target->second, statement->name_span);
					break;
				case Stmt::Kind::Label: break;
				case Stmt::Kind::Wrapping:
				case Stmt::Kind::Unsafe:
				case Stmt::Kind::Defer: WalkStatement(statement->then_branch.get(), recovery); break;
				case Stmt::Kind::Assert: WalkExpression(statement->condition.get()); break;
			}
		}

		void WalkExpression(const Expr* expression)
		{
			if (expression == nullptr)
				return;
			if (expression->kind == Expr::Kind::Name)
			{
				const SourceSpan nspan = EffectiveNameSpan(*expression);
				if (const auto symbol = Lookup(expression->text))
				{
					// L13: Skip desugared refinement `self` nodes whose span covers a range
					// literal (e.g. `0..=10`) rather than an actual `self` identifier token.
					const IndexedSymbol& sym = m_symbols[*symbol];
					if (sym.name == "self" && !sym.renameable
					    && nspan.end.offset - nspan.begin.offset != 4u)
						return;
					AddReference(*symbol, nspan);
				}
				else if (const auto ait = m_semantics.import_aliases.find(expression->text);
				         ait != m_semantics.import_aliases.end())
					AddExternalRef(ait->second, nspan, true, expression->text);
			}
			else if (expression->kind == Expr::Kind::EnumShorthand)
			{
				const SourceSpan           nspan = EffectiveNameSpan(*expression);
				std::optional<std::size_t> symbol;
				const ExpressionInfo*      info = m_semantics.Get(expression);
				if (info != nullptr && info->type.kind == Type::Kind::Enum)
				{
					const std::string full  = info->type.name + "." + expression->text;
					auto              found = m_enum_cases.find(full);
					if (found != m_enum_cases.end())
						symbol = found->second;
					else if (info->type.name.find('.') != std::string::npos)
						AddExternalRef(full, nspan, false);
				}
				else if (info != nullptr && info->type.kind == Type::Kind::Union)
				{
					const std::string full  = info->type.name + "." + expression->text;
					auto              found = m_enum_cases.find(full);
					if (found != m_enum_cases.end())
						symbol = found->second;
					else if (info->type.name.find('.') != std::string::npos)
						AddExternalRef(full, nspan, false);
				}
				else
				{
					// Use the unique-name fallback only when the enum type is unknown.
					auto found = m_unique_cases.find(expression->text);
					if (found != m_unique_cases.end()
					    && found->second != std::numeric_limits<std::size_t>::max())
						symbol = found->second;
				}
				if (symbol)
					AddReference(*symbol, nspan);
			}

			if (expression->kind == Expr::Kind::Call && expression->first)
			{
				// L15: Union constructor shorthand `.Variant(payload)` carries the union type on
				// the enclosing Call expression rather than on the EnumShorthand child.
				if (expression->first->kind == Expr::Kind::EnumShorthand)
				{
					const ExpressionInfo* call_info = m_semantics.Get(expression);
					if (call_info && call_info->type.kind == Type::Kind::Union)
					{
						const std::string full =
							call_info->type.name + "." + expression->first->text;
						const SourceSpan vspan = EffectiveNameSpan(*expression->first);
						if (const auto vit = m_enum_cases.find(full); vit != m_enum_cases.end())
							AddReference(vit->second, vspan);
						else if (call_info->type.name.find('.') != std::string::npos)
							AddExternalRef(full, vspan, false);
					}
					for (const auto& argument: expression->arguments)
						WalkExpression(argument.get());
					return;
				}
				// L33: Direct callee `f(args...)` resolves to a top-level function, builtin,
				// or type conversion — never to a same-named local variable or parameter.
				if (expression->first->kind == Expr::Kind::Name)
				{
					if (const auto rit = m_semantics.resolved_calls.find(expression);
					    rit != m_semantics.resolved_calls.end())
					{
						if (const auto tit = m_top_level.find(rit->second);
						    tit != m_top_level.end())
							AddReference(tit->second, EffectiveNameSpan(*expression->first));
					}
					for (const auto& argument: expression->arguments)
						WalkExpression(argument.get());
					return;
				}
			}

			if (expression->kind == Expr::Kind::Member && expression->first
			    && expression->first->kind == Expr::Kind::Name)
			{
				// L30: Resolve `E.Case` / `U.Variant` BEFORE walking `expression->first` so a
				// same-named local variable never captures the enum/union type qualifier.
				const std::string qual_key = expression->first->text + "." + expression->text;
				const auto        ec_it    = m_enum_cases.find(qual_key);
				if (ec_it != m_enum_cases.end())
				{
					if (const auto tit = m_top_level.find(expression->first->text);
					    tit != m_top_level.end())
						AddReference(tit->second, EffectiveNameSpan(*expression->first));
					AddReference(ec_it->second, EffectiveNameSpan(*expression));
					return;
				}
			}

			if (expression->kind == Expr::Kind::Forall)
			{
				if (expression->type_operand)
					WalkType(*expression->type_operand);
				WalkExpression(expression->first.get());
				WalkExpression(expression->second.get());
				PushScope(expression->span, nullptr);
				AddLocal(
					expression->text,
					(expression->type_operand ? RenderType(*expression->type_operand) : "usize")
						+ " " + expression->text,
					EffectiveNameSpan(*expression),
					expression->span,
					13,
					false
				);
				WalkExpression(expression->third.get());
				PopScope();
				return;
			}
			if (expression->type_operand)
				WalkType(*expression->type_operand);
			WalkExpression(expression->first.get());
			WalkExpression(expression->second.get());
			WalkExpression(expression->third.get());
			for (const auto& argument: expression->arguments)
				WalkExpression(argument.get());
			if (expression->kind == Expr::Kind::CompoundLiteral)
			{
				const ExpressionInfo* info = m_semantics.Get(expression);
				for (const Expr::InitializerItem& item: expression->initializers)
				{
					if (!item.field_name.empty() && info && info->type.kind == Type::Kind::Struct)
					{
						const std::string fkey = info->type.name + "." + item.field_name;
						auto              found = m_struct_fields.find(fkey);
						if (found != m_struct_fields.end())
							AddReference(found->second, item.name_span);
						else if (info->type.name.find('.') != std::string::npos)
							AddExternalRef(fkey, item.name_span, false);
					}
					WalkExpression(item.value.get());
				}
			}

			if (expression->kind == Expr::Kind::Member && expression->first)
			{
				const SourceSpan member_span = EffectiveNameSpan(*expression);
				bool             matched_local = false;
				if (expression->first->kind == Expr::Kind::Name)
				{
					auto found = m_enum_cases.find(expression->first->text + "." + expression->text);
					if (found != m_enum_cases.end())
					{
						AddReference(found->second, member_span);
						matched_local = true;
					}
				}
				const ExpressionInfo* base = m_semantics.Get(expression->first.get());
				if (!matched_local && base != nullptr)
				{
					const Type* struct_ty = nullptr;
					if (base->type.kind == Type::Kind::Struct)
						struct_ty = &base->type;
					else if (base->type.kind == Type::Kind::Pointer && base->type.element
					         && base->type.element->kind == Type::Kind::Struct)
						struct_ty = base->type.element.get();
					if (struct_ty)
					{
						const std::string fkey = struct_ty->name + "." + expression->text;
						auto              found = m_struct_fields.find(fkey);
						if (found != m_struct_fields.end())
						{
							AddReference(found->second, member_span);
							matched_local = true;
						}
						else if (struct_ty->name.find('.') != std::string::npos)
						{
							AddExternalRef(fkey, member_span, false);
							matched_local = true;
						}
					}
				}
				if (!matched_local)
				{
					std::optional<Type> recv_type;
					if (base != nullptr && !base->type.IsError())
						recv_type = base->type;
					else if (expression->first->kind == Expr::Kind::Name)
					{
						if (const auto sym_id = Lookup(expression->first->text))
							recv_type = m_symbols[*sym_id].semantic_type;
					}
					if (recv_type)
					{
						const Type& rt = *recv_type;
						if (rt.kind == Type::Kind::Slice
						    && (expression->text == "len" || expression->text == "ptr"))
						{
							const std::string recv =
								RenderMemberReceiverName(*expression->first, "slice");
							const std::string slice_str = rt.ToString();
							if (expression->text == "len")
							{
								const std::string kind_desc =
									rt.is_const ? "read-only slice" : "mutable non-aliasing slice";
								AddBuiltinMemberRef(
									member_span,
									"(slice property) " + recv + ".len: usize",
									"Element count of " + kind_desc + " `" + slice_str
										+ "` (non-negative `usize`, `0 .. 2^64-1`; every index "
										  "access is statically proved `< len`)."
								);
								matched_local = true;
							}
							else if (rt.element)
							{
								const std::string ptr_ty =
									Type::Pointer(*rt.element, rt.is_const).ToString();
								AddBuiltinMemberRef(
									member_span,
									"(slice property) " + recv + ".ptr: " + ptr_ty,
									"Raw base pointer of slice `" + slice_str
										+ "` (unsafe escape hatch for C/FFI interop)."
								);
								matched_local = true;
							}
						}
						else if (rt.kind == Type::Kind::Array
						         && (expression->text == "len" || expression->text == "ptr"))
						{
							const std::string recv =
								RenderMemberReceiverName(*expression->first, "array");
							const std::string arr_str = rt.ToString();
							if (expression->text == "len")
							{
								AddBuiltinMemberRef(
									member_span,
									"(array property) " + recv + ".len: usize",
									"Compile-time constant element count (`"
										+ std::to_string(rt.array_length) + "`) of fixed array `"
										+ arr_str + "`."
								);
								matched_local = true;
							}
							else if (rt.element)
							{
								const std::string ptr_ty =
									Type::Pointer(*rt.element, rt.is_const).ToString();
								AddBuiltinMemberRef(
									member_span,
									"(array property) " + recv + ".ptr: " + ptr_ty,
									"Raw base pointer to element 0 of fixed array `" + arr_str
										+ "` (unsafe escape hatch for C/FFI interop)."
								);
								matched_local = true;
							}
						}
						else if (rt.kind == Type::Kind::DynamicArray
						         && (expression->text == "len" || expression->text == "ptr"))
						{
							const std::string recv =
								RenderMemberReceiverName(*expression->first, "array");
							const std::string arr_str = rt.ToString();
							if (expression->text == "len")
							{
								AddBuiltinMemberRef(
									member_span,
									"(array property) " + recv + ".len: usize",
									"Runtime element count of dynamically sized array `" + arr_str
										+ "` (every index access is statically proved `< len`)."
								);
								matched_local = true;
							}
							else if (rt.element)
							{
								const std::string ptr_ty =
									Type::Pointer(*rt.element, rt.is_const).ToString();
								AddBuiltinMemberRef(
									member_span,
									"(array property) " + recv + ".ptr: " + ptr_ty,
									"Raw base pointer to element 0 of dynamically sized array `"
										+ arr_str + "`."
								);
								matched_local = true;
							}
						}
					}
					else if (expression->first->kind == Expr::Kind::Name
					         && (expression->text == "min" || expression->text == "max"))
					{
						if (const auto int_ty = TypeFromSyntaxFallback(
								TypeSyntax::Named(expression->first->text, expression->first->span)
							);
						    int_ty && int_ty->kind == Type::Kind::Integer)
						{
							const bool is_max = expression->text == "max";
							AddBuiltinMemberRef(
								member_span,
								"(type constant) " + expression->first->text + "."
									+ expression->text + ": " + expression->first->text,
								std::string(is_max ? "Maximum" : "Minimum")
									+ " representable value of `" + expression->first->text
									+ "` (range `"
									+ (int_ty->is_signed ? FormatSignedRange(int_ty->bit_width)
							                             : FormatUnsignedRange(int_ty->bit_width))
									+ "`)."
							);
							matched_local = true;
						}
					}
				}
				if (!matched_local)
				{
					// Qualified external module symbol: `<alias>.<sym>` or `<alias>.<Type>.<case>`.
					if (expression->first->kind == Expr::Kind::Name
					    && !Lookup(expression->first->text)
					    && m_semantics.import_aliases.count(expression->first->text) != 0)
					{
						AddExternalRef(
							expression->first->text + "." + expression->text,
							member_span,
							false
						);
					}
					else if (expression->first->kind == Expr::Kind::Member
					         && expression->first->first
					         && expression->first->first->kind == Expr::Kind::Name
					         && !Lookup(expression->first->first->text)
					         && m_semantics.import_aliases.count(expression->first->first->text)
					                != 0)
					{
						AddExternalRef(
							expression->first->first->text + "." + expression->first->text + "."
								+ expression->text,
							member_span,
							false
						);
					}
				}
			}
		}

		const Module&                                             m_module;
		const SemanticModel&                                      m_semantics;
		std::vector<IndexedSymbol>                                m_symbols;
		std::vector<Occurrence>                                   m_occurrences;
		std::vector<ExternalOccurrence>                           m_external_occurrences;
		std::vector<BuiltinMemberOccurrence>                      m_builtin_member_occurrences;
		std::string                                               m_current_function;
		std::unordered_map<std::string, std::size_t>              m_top_level;
		std::unordered_map<std::string, std::size_t>              m_enum_cases;
		std::unordered_map<std::string, std::size_t>              m_struct_fields;
		std::unordered_map<std::string, std::size_t>              m_unique_cases;
		std::unordered_map<std::string, std::size_t>              m_function_labels;
		std::vector<std::unordered_map<std::string, std::size_t>> m_scopes;
		std::vector<SourceSpan>                                   m_scope_spans;
	};

	struct ExternalTarget
	{
		std::string uri;
		json        range;
		std::string detail;
		std::string canonical_module;
		std::string canonical_decl;  // e.g. `get`, `S.field`, `E.Case`
		std::string documentation;
	};

	struct Document
	{
		std::string                                     uri;
		std::string                                     path;
		std::string                                     text;
		std::optional<std::int64_t>                     version;
		std::vector<std::size_t>                        line_starts;
		std::unique_ptr<Module>                         ast;
		SemanticModel                                   semantics;
		std::vector<Diagnostic>                         diagnostics;
		std::unique_ptr<SymbolIndex>                    symbols;
		std::unordered_map<std::string, ExternalTarget> external_modules;
		std::unordered_map<std::string, ExternalTarget> external_symbols;
		std::unordered_set<std::string>                 attempted_import_modules;
		std::unordered_set<std::string>                 attempted_import_paths;
		bool                                            syntax_valid = false;

		json Position(std::size_t offset) const
		{
			const auto [line, character] = PositionFromOffset(text, line_starts, offset);
			return {
				{     "line",      line},
				{"character", character}
			};
		}

		json Range(const SourceSpan& span) const
		{
			json start = Position(span.begin.offset);
			json end   = Position(span.end.offset);
			return {
				{"start", std::move(start)},
				{  "end",   std::move(end)}
			};
		}

		std::size_t Offset(const json& position) const
		{
			return OffsetFromPosition(
				text,
				line_starts,
				position.Value("line", 0),
				position.Value("character", 0)
			);
		}
	};

	void AppendDiagnostics(std::vector<Diagnostic>& target, std::vector<Diagnostic> source)
	{
		target.insert(
			target.end(),
			std::make_move_iterator(source.begin()),
			std::make_move_iterator(source.end())
		);
	}

	json RangeForText(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		const SourceSpan&               span
	);

	struct ScannedModuleHeader
	{
		std::string name;
		SourceSpan  span;
	};

	std::optional<ScannedModuleHeader> ScanModuleHeaderFromSource(std::string_view text)
	{
		Lexer lexer(text);
		Token tok = lexer.Next();
		if (tok.kind != TokenKind::KwModule)
			return std::nullopt;
		Token first = lexer.Next();
		if (first.kind != TokenKind::Identifier)
			return std::nullopt;
		std::string name(first.text);
		SourceSpan  span = first.span;
		for (;;)
		{
			Token next = lexer.Next();
			if (next.kind == TokenKind::Semicolon)
				return ScannedModuleHeader{std::move(name), span};
			if (next.kind != TokenKind::Dot)
				return std::nullopt;
			Token part = lexer.Next();
			if (part.kind != TokenKind::Identifier)
				return std::nullopt;
			name.push_back('.');
			name.append(part.text);
			span.end = part.span.end;
		}
	}

	struct SourceModuleScan
	{
		std::unordered_map<std::string, std::string>              by_name;
		std::unordered_map<std::string, std::vector<std::string>> duplicates;
	};

	std::string PhysicalKey(const fs::path& p)
	{
		std::error_code ec;
		const fs::path  canon = fs::canonical(p, ec);
		if (!ec)
			return canon.string();
		return NormalizePath(p);
	}

	std::optional<std::string> ReadSourceWithOpenOverlay(
		const std::string&                                  path,
		const std::unordered_map<std::string, std::string>* open_texts
	)
	{
		if (open_texts)
		{
			const std::string norm = NormalizePath(path);
			if (const auto it = open_texts->find(norm); it != open_texts->end())
				return it->second;
			const std::string phys = PhysicalKey(path);
			if (const auto it = open_texts->find(phys); it != open_texts->end())
				return it->second;
		}
		return ReadSourceFile(path);
	}

	void ProbeModuleInSearchPaths(
		const std::string&                                  mod,
		const std::vector<std::string>&                     search_paths,
		const std::unordered_map<std::string, std::string>* open_texts,
		SourceModuleScan&                                   scan
	)
	{
		if (scan.by_name.count(mod) != 0 || scan.duplicates.count(mod) != 0)
			return;
		constexpr std::uintmax_t kMaxFileBytes = 1024u * 1024u;
		std::string              slash_path    = mod;
		std::replace(slash_path.begin(), slash_path.end(), '.', '/');
		std::string under_path = mod;
		std::replace(under_path.begin(), under_path.end(), '.', '_');
		const std::size_t last_dot = mod.rfind('.');
		const std::string leaf =
			last_dot == std::string::npos ? mod : mod.substr(last_dot + 1);
		const std::array<std::string, 4> rels = {
			slash_path + ".rhn",
			under_path + ".rhn",
			leaf + ".rhn",
			mod + ".rhn",
		};
		for (const std::string& dir: search_paths)
		{
			std::unordered_set<std::string> seen_phys;
			std::vector<std::string>        hits;
			for (const std::string& rel: rels)
			{
				const fs::path    cand     = fs::path(dir) / rel;
				const std::string norm     = NormalizePath(cand);
				const std::string phys     = PhysicalKey(cand);
				bool              has_open = false;
				if (open_texts
				    && (open_texts->count(norm) != 0 || open_texts->count(phys) != 0))
					has_open = true;
				if (!has_open)
				{
					std::error_code entry_ec;
					if (!fs::is_regular_file(cand, entry_ec) || entry_ec)
						continue;
					const auto sz = fs::file_size(cand, entry_ec);
					if (entry_ec || sz == 0 || sz > kMaxFileBytes)
						continue;
				}
				if (!seen_phys.insert(phys).second)
					continue;
				const auto text = ReadSourceWithOpenOverlay(norm, open_texts);
				if (!text || text->size() > kMaxFileBytes)
					continue;
				const auto header = ScanModuleHeaderFromSource(*text);
				if (header && header->name == mod)
					hits.push_back(norm);
			}
			if (hits.size() > 1)
			{
				std::sort(hits.begin(), hits.end());
				scan.duplicates.emplace(mod, std::move(hits));
				return;
			}
			if (hits.size() == 1)
			{
				scan.by_name.emplace(mod, hits.front());
				return;
			}
		}
	}

	SourceModuleScan ScanRheniumSourceModules(
		const std::vector<std::string>&                     search_paths,
		const std::vector<std::string>&                     requested_modules,
		const std::unordered_map<std::string, std::string>* open_texts = nullptr
	)
	{
		constexpr std::size_t    kMaxScannedFiles = 256;
		constexpr std::uintmax_t kMaxFileBytes    = 1024u * 1024u;
		SourceModuleScan         scan;
		std::unordered_set<std::string> seen_physical;
		std::size_t              scanned_count = 0;

		auto inspect_file = [&](const std::string& path,
		                        std::unordered_map<std::string, std::vector<std::string>>& tier_hits)
		{
			const std::string phys = PhysicalKey(path);
			if (!seen_physical.insert(phys).second)
				return;
			const auto text = ReadSourceWithOpenOverlay(path, open_texts);
			if (!text || text->size() > kMaxFileBytes)
				return;
			const auto header = ScanModuleHeaderFromSource(*text);
			if (!header || header->name.empty())
				return;
			tier_hits[header->name].push_back(NormalizePath(path));
		};

		auto commit_tier = [&](const std::unordered_map<std::string, std::vector<std::string>>& tier_hits)
		{
			for (const auto& [mname, paths]: tier_hits)
			{
				if (scan.by_name.count(mname) != 0 || scan.duplicates.count(mname) != 0)
					continue;
				if (paths.size() > 1)
				{
					std::vector<std::string> sorted_paths = paths;
					std::sort(sorted_paths.begin(), sorted_paths.end());
					scan.duplicates.emplace(mname, std::move(sorted_paths));
				}
				else if (paths.size() == 1)
				{
					scan.by_name.emplace(mname, paths.front());
				}
			}
		};

		// 1. Direct path probes + sibling scan + same-tier open overlays per search tier
		//    (L04: open overlays work even on 0-byte/unsaved files; L05: unsaved siblings
		//    participate in the same tier for duplicate module detection).
		for (const std::string& dir: search_paths)
		{
			const std::string norm_dir = NormalizePath(dir);
			std::error_code   dir_ec;
			const bool        dir_exists = fs::is_directory(dir, dir_ec);
			std::unordered_map<std::string, std::vector<std::string>> tier_hits;
			for (const std::string& mod: requested_modules)
			{
				std::string slash_path = mod;
				std::replace(slash_path.begin(), slash_path.end(), '.', '/');
				std::string under_path = mod;
				std::replace(under_path.begin(), under_path.end(), '.', '_');
				const std::size_t last_dot = mod.rfind('.');
				const std::string leaf =
					last_dot == std::string::npos ? mod : mod.substr(last_dot + 1);
				const std::array<std::string, 4> rels = {
					slash_path + ".rhn",
					under_path + ".rhn",
					leaf + ".rhn",
					mod + ".rhn",
				};
				for (const std::string& rel: rels)
				{
					const fs::path    cand     = fs::path(dir) / rel;
					const std::string norm     = NormalizePath(cand);
					const std::string phys     = PhysicalKey(cand);
					const bool        has_open = open_texts
					                   && (open_texts->count(norm) != 0
					                       || open_texts->count(phys) != 0);
					if (!has_open)
					{
						std::error_code entry_ec;
						if (!fs::is_regular_file(cand, entry_ec) || entry_ec)
							continue;
						const auto sz = fs::file_size(cand, entry_ec);
						if (entry_ec || sz == 0 || sz > kMaxFileBytes)
							continue;
					}
					inspect_file(norm, tier_hits);
				}
			}
			// Also merge open unsaved buffers living directly in `norm_dir` into this tier.
			if (open_texts)
			{
				std::vector<std::string> open_in_dir;
				for (const auto& [opath, otext]: *open_texts)
				{
					(void)otext;
					if (NormalizePath(fs::path(opath).parent_path()) == norm_dir)
						open_in_dir.push_back(opath);
				}
				std::sort(open_in_dir.begin(), open_in_dir.end());
				for (const std::string& opath: open_in_dir)
					inspect_file(opath, tier_hits);
			}
			if (dir_exists && scanned_count < kMaxScannedFiles)
			{
				std::error_code        iter_ec;
				fs::directory_iterator it(dir, iter_ec);
				fs::directory_iterator end;
				std::vector<fs::path>  entries;
				for (; !iter_ec && it != end; it.increment(iter_ec))
				{
					std::error_code entry_ec;
					const fs::path  p = it->path();
					if (p.extension() != ".rhn")
						continue;
					const std::string norm     = NormalizePath(p);
					const bool        has_open = open_texts && open_texts->count(norm) != 0;
					if (!has_open)
					{
						if (!it->is_regular_file(entry_ec) || entry_ec)
							continue;
						const auto sz = it->file_size(entry_ec);
						if (entry_ec || sz == 0 || sz > kMaxFileBytes)
							continue;
					}
					entries.push_back(p);
				}
				std::sort(entries.begin(), entries.end());
				for (const fs::path& p: entries)
				{
					if (scanned_count >= kMaxScannedFiles)
						break;
					const std::string phys = PhysicalKey(p);
					if (seen_physical.count(phys) != 0)
						continue;
					++scanned_count;
					inspect_file(p.string(), tier_hits);
				}
			}
			commit_tier(tier_hits);
		}
		return scan;
	}

	struct ExternalSourceMap
	{
		std::string                                  uri;
		json                                         module_range;
		std::string                                  module_documentation;
		std::unordered_map<std::string, json>        ranges;
		std::unordered_map<std::string, std::string> details;
		std::unordered_map<std::string, std::string> docs;
	};

	ExternalSourceMap CollectExternalSourceMap(
		const Module&                   module,
		const std::string&              uri,
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		const std::string&              alias
	)
	{
		ExternalSourceMap out;
		out.uri                  = uri;
		out.module_documentation = NormalizeDocumentation(text, module.doc);
		const auto header        = ScanModuleHeaderFromSource(text);
		out.module_range =
			RangeForText(text, line_starts, header ? header->span : SourceSpan{{0}, {0}});
		auto record = [&](const std::string& key,
		                  const SourceSpan&  sp,
		                  std::string        detail,
		                  DocRange           doc_range)
		{
			out.ranges.try_emplace(key, RangeForText(text, line_starts, sp));
			out.details.try_emplace(key, std::move(detail));
			// Always record authoritative source documentation (even when empty) so deleting a
			// docstring in workspace source suppresses fallback to a stale binary `.rhidoc`.
			out.docs.try_emplace(key, NormalizeDocumentation(text, doc_range));
		};
		for (const auto& declaration: module.declarations)
		{
			if (!declaration)
				continue;
			if (declaration->function && declaration->function->is_pub)
			{
				const FunctionDecl& fn = *declaration->function;
				record(alias + "." + fn.name, fn.name_span, RenderFunction(fn), declaration->doc);
			}
			else if (declaration->structure && declaration->structure->is_pub)
			{
				const StructDecl& st = *declaration->structure;
				record(
					alias + "." + st.name, st.name_span, "pub struct " + st.name, declaration->doc
				);
				for (const StructField& field: st.fields)
					record(
						alias + "." + st.name + "." + field.name,
						field.name_span,
						std::string(field.is_const && !field.type.is_const ? "const " : "")
							+ RenderType(field.type) + " " + alias + "." + st.name + "."
							+ field.name,
						field.doc
					);
			}
			else if (declaration->enumeration && declaration->enumeration->is_pub)
			{
				const EnumDecl& en = *declaration->enumeration;
				record(
					alias + "." + en.name,
					en.name_span,
					"pub enum " + en.name + ": " + RenderType(en.underlying_type),
					declaration->doc
				);
				for (const EnumCase& item: en.cases)
					record(
						alias + "." + en.name + "." + item.name,
						item.name_span,
						alias + "." + en.name + "." + item.name,
						item.doc
					);
			}
			else if (declaration->tagged_union && declaration->tagged_union->is_pub)
			{
				const UnionDecl& un = *declaration->tagged_union;
				record(
					alias + "." + un.name, un.name_span, "pub union " + un.name, declaration->doc
				);
				for (const UnionVariant& var: un.variants)
					record(
						alias + "." + un.name + "." + var.name,
						var.name_span,
						RenderType(var.type) + " " + alias + "." + un.name + "." + var.name,
						var.doc
					);
			}
			else if (declaration->type_alias && declaration->type_alias->is_pub)
			{
				const TypeAliasDecl& al = *declaration->type_alias;
				record(
					alias + "." + al.name,
					al.name_span,
					std::string("pub ") + (al.is_must_use ? "must_use " : "") + "type " + al.name
						+ " = " + RenderType(al.base_type) + (al.predicate ? " where ..." : ""),
					declaration->doc
				);
			}
			else if (declaration->global && declaration->global->is_pub)
			{
				const GlobalDecl& g = *declaration->global;
				record(
					alias + "." + g.name,
					g.name_span,
					"pub const " + RenderType(g.type) + " " + g.name,
					declaration->doc
				);
			}
		}
		return out;
	}

	void IndexExternalInterfaceModule(
		const Module&                                    iface_module,
		const std::string&                               mod_name,
		const std::string&                               alias,
		const ExternalSourceMap*                         src_map,
		std::unordered_map<std::string, ExternalTarget>* out_modules,
		std::unordered_map<std::string, ExternalTarget>* out_symbols,
		bool                                             synthesized_from_source = false,
		const ModuleDocCompanion*                        doc_companion           = nullptr
	)
	{
		if (out_modules)
		{
			std::string mod_doc;
			if (src_map)
				mod_doc = src_map->module_documentation;
			else if (doc_companion && !doc_companion->module_documentation.empty())
				mod_doc = doc_companion->module_documentation;
			out_modules->try_emplace(
				mod_name,
				ExternalTarget{
					src_map ? src_map->uri : std::string{},
					src_map ? src_map->module_range : json(),
					"module " + mod_name,
					mod_name,
					{},
					std::move(mod_doc),
				}
			);
		}
		if (!out_symbols || alias.empty())
			return;
		auto emit = [&](const std::string& key, const std::string& decl_tail, std::string detail)
		{
			std::string uri;
			json        range;
			std::string doc;
			bool        matched_source = false;
			if (src_map)
			{
				const auto dit = src_map->details.find(key);
				const auto rit = src_map->ranges.find(key);
				// L32: For a freshly synthesized source interface, trust the known source
				// location directly even when serialized canonical type spellings differ from
				// local import aliases in the source file.
				if (rit != src_map->ranges.end()
				    && (synthesized_from_source
				        || (dit != src_map->details.end() && dit->second == detail)))
				{
					uri            = src_map->uri;
					range          = rit->second;
					matched_source = true;
					if (const auto doc_it = src_map->docs.find(key); doc_it != src_map->docs.end())
						doc = doc_it->second;
				}
			}
			if (!matched_source && doc_companion)
			{
				if (const auto cit = doc_companion->item_documentation.find(decl_tail);
				    cit != doc_companion->item_documentation.end())
					doc = cit->second;
			}
			out_symbols->try_emplace(
				key,
				ExternalTarget{
					std::move(uri),
					std::move(range),
					std::move(detail),
					mod_name,
					decl_tail,
					std::move(doc),
				}
			);
		};
		for (const auto& declaration: iface_module.declarations)
		{
			if (!declaration)
				continue;
			if (declaration->function && declaration->function->is_pub)
			{
				const FunctionDecl& fn = *declaration->function;
				emit(alias + "." + fn.name, fn.name, RenderFunction(fn));
			}
			else if (declaration->structure && declaration->structure->is_pub)
			{
				const StructDecl& st = *declaration->structure;
				emit(alias + "." + st.name, st.name, "pub struct " + st.name);
				for (const StructField& field: st.fields)
					emit(
						alias + "." + st.name + "." + field.name,
						st.name + "." + field.name,
						std::string(field.is_const && !field.type.is_const ? "const " : "")
							+ RenderType(field.type) + " " + alias + "." + st.name + "."
							+ field.name
					);
			}
			else if (declaration->enumeration && declaration->enumeration->is_pub)
			{
				const EnumDecl& en = *declaration->enumeration;
				emit(
					alias + "." + en.name,
					en.name,
					"pub enum " + en.name + ": " + RenderType(en.underlying_type)
				);
				for (const EnumCase& item: en.cases)
					emit(
						alias + "." + en.name + "." + item.name,
						en.name + "." + item.name,
						alias + "." + en.name + "." + item.name
					);
			}
			else if (declaration->tagged_union && declaration->tagged_union->is_pub)
			{
				const UnionDecl& un = *declaration->tagged_union;
				emit(alias + "." + un.name, un.name, "pub union " + un.name);
				for (const UnionVariant& var: un.variants)
					emit(
						alias + "." + un.name + "." + var.name,
						un.name + "." + var.name,
						RenderType(var.type) + " " + alias + "." + un.name + "." + var.name
					);
			}
			else if (declaration->type_alias && declaration->type_alias->is_pub)
			{
				const TypeAliasDecl& al = *declaration->type_alias;
				emit(
					alias + "." + al.name,
					al.name,
					std::string("pub ") + (al.is_must_use ? "must_use " : "") + "type " + al.name
						+ " = " + RenderType(al.base_type) + (al.predicate ? " where ..." : "")
				);
			}
			else if (declaration->global && declaration->global->is_pub)
			{
				const GlobalDecl& g = *declaration->global;
				emit(
					alias + "." + g.name,
					g.name,
					"pub const " + RenderType(g.type) + " " + g.name
				);
			}
		}
	}

	std::vector<std::shared_ptr<LoadedModuleInterface>> LoadDocumentImports(
		const Module&                                       module,
		const std::string&                                  doc_path,
		const LspOptions&                                   options,
		const std::vector<std::string>&                     workspace_roots,
		const std::unordered_map<std::string, std::string>* open_texts,
		const std::unordered_map<std::string, std::string>* open_uris_by_path,
		std::vector<Diagnostic>*                            import_diagnostics = nullptr,
		std::unordered_map<std::string, ExternalTarget>*    external_modules   = nullptr,
		std::unordered_map<std::string, ExternalTarget>*    external_symbols   = nullptr,
		std::unordered_set<std::string>*                    attempted_modules  = nullptr,
		std::unordered_set<std::string>*                    attempted_paths    = nullptr
	)
	{
		if (module.imports.empty())
			return {};
		std::vector<std::string> search_paths = options.module_paths;
		auto add_dir = [&](const fs::path& p)
		{
			if (p.empty())
				return;
			std::error_code ec;
			if (!fs::is_directory(p, ec))
				return;
			const std::string s = p.lexically_normal().string();
			if (std::find(search_paths.begin(), search_paths.end(), s) == search_paths.end())
				search_paths.push_back(s);
		};
		if (!doc_path.empty())
		{
			const fs::path parent = fs::path(doc_path).parent_path();
			add_dir(parent);
			add_dir(parent / "ifaces");
			add_dir(parent / "build" / "ifaces");
			add_dir(parent.parent_path());
			add_dir(parent.parent_path() / "ifaces");
		}
		for (const std::string& root: workspace_roots)
		{
			const fs::path rp(root);
			add_dir(rp);
			add_dir(rp / "ifaces");
			add_dir(rp / "build" / "ifaces");
		}

		std::vector<std::string> requested_modules;
		for (const ImportDecl& imp: module.imports)
			requested_modules.push_back(imp.module_name);
		SourceModuleScan scan =
			ScanRheniumSourceModules(search_paths, requested_modules, open_texts);

		auto uri_for_source_path = [&](const std::string& spath) -> std::string
		{
			if (open_uris_by_path)
			{
				const std::string norm = NormalizePath(spath);
				if (const auto it = open_uris_by_path->find(norm); it != open_uris_by_path->end())
					return it->second;
				const std::string phys = PhysicalKey(spath);
				if (const auto it = open_uris_by_path->find(phys); it != open_uris_by_path->end())
					return it->second;
			}
			return PathToUri(spath);
		};

		enum class InterfaceOrigin : std::uint8_t
		{
			Binary,
			WorkspaceSource,
		};

		std::vector<std::shared_ptr<LoadedModuleInterface>>                     loaded;
		std::unordered_map<std::string, std::shared_ptr<LoadedModuleInterface>> loaded_by_name;
		std::unordered_map<std::string, InterfaceOrigin>                        loaded_origins;
		std::unordered_map<std::string, ModuleDocCompanion>                     loaded_companions;
		std::unordered_set<std::string>                                         in_progress;
		std::vector<std::string>                                                chain;
		if (!module.name.empty())
		{
			in_progress.insert(module.name);
			chain.push_back(module.name);
		}

		auto emit_diag = [&](SourceSpan span, std::string msg, std::string detail = {})
		{
			if (import_diagnostics)
				import_diagnostics->push_back(Diagnostic{
					DiagnosticSeverity::Error,
					DiagnosticPhase::Driver,
					span,
					std::move(msg),
					std::move(detail),
				});
		};

		auto format_chain = [&](const std::string& next_mod, bool force_append = false)
		{
			std::string s;
			for (const std::string& m: chain)
			{
				if (!s.empty())
					s += " -> ";
				s += m;
			}
			if (!next_mod.empty()
			    && (force_append || chain.empty() || chain.back() != next_mod))
			{
				if (!s.empty())
					s += " -> ";
				s += next_mod;
			}
			return s;
		};

		auto find_source_map = [&](const std::string& mod_name,
		                           const std::string& alias) -> std::optional<ExternalSourceMap>
		{
			const auto sit = scan.by_name.find(mod_name);
			if (sit == scan.by_name.end())
				return std::nullopt;
			const auto text = ReadSourceWithOpenOverlay(sit->second, open_texts);
			if (!text)
				return std::nullopt;
			ParseResult parsed = Parser(*text).ParseModule();
			if (!parsed.module || HasErrors(parsed.diagnostics))
				return std::nullopt;
			const std::vector<std::size_t> line_starts = ComputeLineStarts(*text);
			return CollectExternalSourceMap(
				*parsed.module, uri_for_source_path(sit->second), *text, line_starts, alias
			);
		};

		auto load_one = [&](auto&&             self,
		                    const std::string& mod_name,
		                    const std::string& alias,
		                    SourceSpan         root_span,
		                    int                depth) -> bool
		{
			// L01: Record every attempted module name (even if missing, cyclic, duplicate, or
			// syntactically invalid) so later opens/edits/closes always invalidate this consumer.
			if (attempted_modules)
				attempted_modules->insert(mod_name);
			if (depth > 16)
			{
				emit_diag(
					root_span,
					"module import depth limit exceeded at `" + mod_name + "`",
					"dependency chain: " + format_chain(mod_name)
				);
				return false;
			}
			if (in_progress.count(mod_name) != 0)
			{
				emit_diag(
					root_span,
					"circular module import dependency involving `" + mod_name + "`",
					"dependency chain: " + format_chain(mod_name, true)
				);
				return false;
			}
			if (const auto existing = loaded_by_name.find(mod_name);
			    existing != loaded_by_name.end())
			{
				if (!alias.empty() && existing->second && existing->second->module)
				{
					const auto src_map = find_source_map(mod_name, alias);
					const auto oit     = loaded_origins.find(mod_name);
					const bool from_source =
						oit != loaded_origins.end()
						&& oit->second == InterfaceOrigin::WorkspaceSource;
					const auto cit = loaded_companions.find(mod_name);
					IndexExternalInterfaceModule(
						*existing->second->module,
						mod_name,
						alias,
						src_map ? &*src_map : nullptr,
						external_modules,
						external_symbols,
						from_source,
						cit != loaded_companions.end() ? &cit->second : nullptr
					);
				}
				return true;
			}

			in_progress.insert(mod_name);
			chain.push_back(mod_name);

			auto finish_fail = [&]()
			{
				chain.pop_back();
				in_progress.erase(mod_name);
				return false;
			};

			// L03: Probe nested dotted candidates lazily for transitive imports too.
			ProbeModuleInSearchPaths(mod_name, search_paths, open_texts, scan);

			const auto found_rhi = ResolveModuleInterfacePath(mod_name, search_paths);
			if (found_rhi)
			{
				if (attempted_paths)
					attempted_paths->insert(NormalizePath(*found_rhi));
				std::string err;
				auto        iface = ReadModuleInterfaceFile(*found_rhi, err);
				if (!iface)
				{
					emit_diag(
						root_span,
						"failed to load module interface `" + *found_rhi + "`",
						err
					);
					return finish_fail();
				}
				if (iface->module_name != mod_name)
				{
					emit_diag(
						root_span,
						"module interface `" + *found_rhi + "` declares module `"
							+ iface->module_name + "`, expected `" + mod_name + "`"
					);
					return finish_fail();
				}
				iface->alias = alias;
				auto ptr     = std::make_shared<LoadedModuleInterface>(std::move(*iface));
				for (const auto& dep: ptr->dependencies)
				{
					if (!self(self, dep.module_name, "", root_span, depth + 1))
						return finish_fail();
				}
				const auto src_map = find_source_map(mod_name, alias);
				const ModuleDocCompanion* companion_ptr = nullptr;
				{
					std::string doc_err;
					const std::string doc_path = CompanionDocPathForInterface(*found_rhi);
					if (auto comp = ReadModuleDocCompanionFile(doc_path, doc_err);
					    comp && comp->interface_hash == ptr->interface_hash
					    && comp->module_name == mod_name)
					{
						auto [it, _]  = loaded_companions.emplace(mod_name, std::move(*comp));
						companion_ptr = &it->second;
					}
				}
				if (ptr->module)
					IndexExternalInterfaceModule(
						*ptr->module,
						mod_name,
						alias,
						src_map ? &*src_map : nullptr,
						external_modules,
						external_symbols,
						false,
						companion_ptr
					);
				loaded_by_name.emplace(mod_name, ptr);
				loaded_origins.emplace(mod_name, InterfaceOrigin::Binary);
				loaded.push_back(std::move(ptr));
				chain.pop_back();
				in_progress.erase(mod_name);
				return true;
			}

			if (const auto dup_it = scan.duplicates.find(mod_name); dup_it != scan.duplicates.end())
			{
				if (attempted_paths)
					for (const std::string& p: dup_it->second)
						attempted_paths->insert(NormalizePath(p));
				std::string detail = "conflicting declarations in: ";
				for (std::size_t i = 0; i < dup_it->second.size(); ++i)
				{
					if (i > 0)
						detail += ", ";
					detail += dup_it->second[i];
				}
				emit_diag(
					root_span,
					"duplicate module `" + mod_name + "` found in workspace",
					std::move(detail)
				);
				return finish_fail();
			}

			// Fallback: resolve directly from a sibling/workspace `.rhn` source file declaring
			// `module <mod_name>;`, type-checking it to capture stack & out-field metadata
			// before synthesizing the exact `pub`-only interface in memory.
			const auto sit = scan.by_name.find(mod_name);
			if (sit == scan.by_name.end())
			{
				if (depth > 0)
					emit_diag(
						root_span,
						"cannot find transitive module `" + mod_name + "`",
						"dependency chain: " + format_chain(mod_name)
					);
				return finish_fail();
			}

			const std::string src_path = sit->second;
			if (attempted_paths)
				attempted_paths->insert(NormalizePath(src_path));
			const auto text = ReadSourceWithOpenOverlay(src_path, open_texts);
			if (!text)
				return finish_fail();
			ParseResult parsed = Parser(*text).ParseModule();
			if (!parsed.module || HasErrors(parsed.diagnostics))
			{
				emit_diag(
					root_span,
					"imported module `" + mod_name + "` has syntax errors in `" + src_path + "`"
				);
				return finish_fail();
			}

			std::vector<std::shared_ptr<LoadedModuleInterface>> dep_ifaces;
			std::vector<InterfaceDependency>                    dep_refs;
			for (const ImportDecl& dep: parsed.module->imports)
			{
				if (!self(self, dep.module_name, "", root_span, depth + 1))
					return finish_fail();
				if (const auto dit = loaded_by_name.find(dep.module_name);
				    dit != loaded_by_name.end())
				{
					dep_ifaces.push_back(dit->second);
					dep_refs.push_back(
						InterfaceDependency{dit->second->module_name, dit->second->interface_hash}
					);
				}
			}

			CheckOptions dep_check_opts;
			dep_check_opts.cfg_flags = options.cfg_flags;
			SemanticModel dep_sem =
				TypeChecker().Check(*parsed.module, std::move(dep_ifaces), dep_check_opts);
			FunctionOutFieldMaskMap out_masks;
			for (const auto& [fname, fsym]: dep_sem.functions)
			{
				if (fsym.is_imported)
					continue;
				std::vector<std::pair<bool, std::uint64_t>> masks;
				masks.reserve(fsym.parameters.size());
				for (const ParameterSymbol& ps: fsym.parameters)
					masks.emplace_back(ps.out_fields_known, ps.out_written_field_mask);
				out_masks.emplace(fname, std::move(masks));
			}

			const InterfaceEmitResult emitted = SerializeModuleInterface(
				*parsed.module,
				dep_refs,
				InterfaceMetadata{},
				dep_sem.function_stack_bytes,
				out_masks,
				options.cfg_flags
			);
			if (!emitted.error.empty())
			{
				emit_diag(
					root_span,
					"failed to serialize module interface for `" + mod_name + "`",
					emitted.error
				);
				return finish_fail();
			}
			std::string err;
			auto        iface =
				DeserializeModuleInterface(emitted.bytes.data(), emitted.bytes.size(), err);
			if (!iface)
			{
				emit_diag(
					root_span,
					"failed to deserialize module interface for `" + mod_name + "`",
					err
				);
				return finish_fail();
			}
			iface->alias       = alias;
			iface->source_path = src_path;
			auto ptr           = std::make_shared<LoadedModuleInterface>(std::move(*iface));
			const std::vector<std::size_t> line_starts = ComputeLineStarts(*text);
			const ExternalSourceMap        src_map     = CollectExternalSourceMap(
                *parsed.module,
                uri_for_source_path(src_path),
                *text,
                line_starts,
                alias
            );
			if (ptr->module)
				IndexExternalInterfaceModule(
					*ptr->module,
					mod_name,
					alias,
					&src_map,
					external_modules,
					external_symbols,
					true,
					nullptr
				);
			loaded_by_name.emplace(mod_name, ptr);
			loaded_origins.emplace(mod_name, InterfaceOrigin::WorkspaceSource);
			loaded.push_back(std::move(ptr));
			chain.pop_back();
			in_progress.erase(mod_name);
			return true;
		};

		for (const ImportDecl& imp: module.imports)
		{
			std::string alias = imp.alias;
			if (alias.empty())
			{
				const std::size_t dot = imp.module_name.rfind('.');
				alias = dot == std::string::npos ? imp.module_name : imp.module_name.substr(dot + 1);
			}
			load_one(load_one, imp.module_name, alias, imp.module_span, 0);
		}
		return loaded;
	}

	void ParseDocument(
		Document&                                           document,
		const LspOptions&                                   options,
		const std::vector<std::string>&                     workspace_roots,
		const std::unordered_map<std::string, std::string>* open_texts        = nullptr,
		const std::unordered_map<std::string, std::string>* open_uris_by_path = nullptr
	)
	{
		document.line_starts = ComputeLineStarts(document.text);
		ParseResult parsed   = Parser(document.text).ParseModule();
		AppendDiagnostics(document.diagnostics, std::move(parsed.diagnostics));
		document.ast = std::move(parsed.module);
		if (!document.ast || HasErrors(document.diagnostics))
			return;
		document.syntax_valid = true;

		std::vector<Diagnostic> import_diags;
		auto                    imports = LoadDocumentImports(
            *document.ast,
            document.path,
            options,
            workspace_roots,
            open_texts,
            open_uris_by_path,
            &import_diags,
            &document.external_modules,
            &document.external_symbols,
            &document.attempted_import_modules,
            &document.attempted_import_paths
        );
		AppendDiagnostics(document.diagnostics, std::move(import_diags));
		CheckOptions check_opts;
		check_opts.cfg_flags = options.cfg_flags;
		document.semantics = TypeChecker().Check(*document.ast, std::move(imports), check_opts);
		AppendDiagnostics(document.diagnostics, document.semantics.diagnostics);
		document.symbols = std::make_unique<SymbolIndex>(*document.ast, document.semantics);
	}

	class DocumentStore
	{
	public:
		std::unordered_map<std::string, std::string> OpenTextsByPath() const
		{
			std::unordered_map<std::string, std::string> out;
			for (const auto& [uri, doc]: m_documents)
			{
				(void)uri;
				if (!doc.path.empty())
				{
					out[NormalizePath(doc.path)] = doc.text;
					out[PhysicalKey(doc.path)]   = doc.text;
				}
			}
			return out;
		}

		std::unordered_map<std::string, std::string> OpenUrisByPath() const
		{
			std::unordered_map<std::string, std::string> out;
			for (const auto& [uri, doc]: m_documents)
			{
				if (!doc.path.empty())
				{
					out[NormalizePath(doc.path)] = uri;
					out[PhysicalKey(doc.path)]   = uri;
				}
			}
			return out;
		}

		const std::unordered_map<std::string, Document>& Documents() const { return m_documents; }

		Document& Open(
			const std::string&              uri,
			std::string                     text,
			const LspOptions&               options,
			const std::vector<std::string>& workspace_roots,
			std::optional<std::int64_t>     version = std::nullopt
		)
		{
			auto [iterator, inserted] = m_documents.try_emplace(uri);
			(void)inserted;
			Document& document = iterator->second;
			// Destroy all source-backed views before replacing the source buffer.
			document.symbols.reset();
			document.ast.reset();
			document.semantics = {};
			document.diagnostics.clear();
			document.line_starts.clear();
			document.external_modules.clear();
			document.external_symbols.clear();
			document.attempted_import_modules.clear();
			document.attempted_import_paths.clear();
			document.syntax_valid = false;
			document.uri          = uri;
			document.path         = UriToPath(uri);
			document.text         = std::move(text);
			document.version      = version;
			const auto open_texts = OpenTextsByPath();
			const auto open_uris  = OpenUrisByPath();
			ParseDocument(document, options, workspace_roots, &open_texts, &open_uris);
			return document;
		}

		Document* Reanalyze(
			const std::string&              uri,
			const LspOptions&               options,
			const std::vector<std::string>& workspace_roots
		)
		{
			auto found = m_documents.find(uri);
			if (found == m_documents.end())
				return nullptr;
			Document& document = found->second;
			document.symbols.reset();
			document.ast.reset();
			document.semantics = {};
			document.diagnostics.clear();
			document.line_starts.clear();
			document.external_modules.clear();
			document.external_symbols.clear();
			document.attempted_import_modules.clear();
			document.attempted_import_paths.clear();
			document.syntax_valid = false;
			const auto open_texts = OpenTextsByPath();
			const auto open_uris  = OpenUrisByPath();
			ParseDocument(document, options, workspace_roots, &open_texts, &open_uris);
			return &document;
		}

		std::vector<std::string> DependentUris(const std::string& module_name,
		                                       const std::string& normalized_path,
		                                       const std::string& exclude_uri) const
		{
			std::vector<std::string> uris;
			if (module_name.empty() && normalized_path.empty())
				return uris;
			for (const auto& [uri, doc]: m_documents)
			{
				if (uri == exclude_uri)
					continue;
				bool depends = false;
				if (!module_name.empty())
				{
					if (doc.ast)
						for (const ImportDecl& imp: doc.ast->imports)
							if (imp.module_name == module_name)
								depends = true;
					if (!depends && doc.external_modules.count(module_name) != 0)
						depends = true;
					if (!depends && doc.attempted_import_modules.count(module_name) != 0)
						depends = true;
				}
				if (!depends && !normalized_path.empty()
				    && doc.attempted_import_paths.count(normalized_path) != 0)
					depends = true;
				if (depends)
					uris.push_back(uri);
			}
			return uris;
		}

		std::string DeclaredModuleName(const std::string& uri) const
		{
			auto found = m_documents.find(uri);
			if (found == m_documents.end())
				return {};
			if (found->second.ast && !found->second.ast->name.empty())
				return found->second.ast->name;
			if (const auto h = ScanModuleHeaderFromSource(found->second.text))
				return h->name;
			return {};
		}

		const Document* Get(
			const std::string&              uri,
			const LspOptions&               options,
			const std::vector<std::string>& workspace_roots
		)
		{
			if (auto found = m_documents.find(uri); found != m_documents.end())
				return &found->second;
			// L10: Match an already-open document with equivalent normalized path (e.g.
			// `file://localhost/...` vs `file:///...`) before reading from disk.
			const std::string norm = UriToPath(uri);
			if (!norm.empty())
			{
				for (const auto& [existing_uri, doc]: m_documents)
				{
					(void)existing_uri;
					if (!doc.path.empty() && NormalizePath(doc.path) == norm)
						return &doc;
				}
			}
			std::optional<std::string> text = ReadSourceFile(norm);
			if (!text)
				return nullptr;
			return &Open(uri, std::move(*text), options, workspace_roots);
		}

		void Close(const std::string& uri) { m_documents.erase(uri); }

	private:
		std::unordered_map<std::string, Document> m_documents;
	};

	struct Builtin
	{
		std::string_view name;
		std::string_view signature;
		std::string_view documentation;
		int              completion_kind;
	};

	// Generated from spec/builtins.def by tools/gen_builtins.cpp.
	constexpr Builtin kBuiltinTypes[] = {
#define RHN_TYPE(id, name, signature, summary) {name, signature, summary, 7},
#define RHN_INTRINSIC(id, name, category, signature, is_pure, is_unsafe, summary) \
		{name, signature, summary, 3},
#include "BuiltinsCatalog.inc"
	};

	std::optional<Builtin> BuiltinNamed(std::string_view name)
	{
		if (const HostedIODescriptor* function = FindHostedIOFunction(name))
			return Builtin{function->name, function->signature, function->documentation, 3};
		for (const Builtin& builtin: kBuiltinTypes)
			if (builtin.name == name)
				return builtin;
		if (const auto vec = Type::ParseBuiltinVectorTypeName(name))
		{
			return Builtin{
				name,
				name,
				vec->IsVectorMask() ? "Builtin SIMD boolean predicate mask type."
				                    : "Builtin fixed-width SIMD vector type.",
				7
			};
		}
		if (name.size() >= 2 && (name.front() == 'u' || name.front() == 'i'))
		{
			const bool all_digits = std::all_of(
				name.begin() + 1,
				name.end(),
				[](char value) { return std::isdigit(static_cast<unsigned char>(value)) != 0; }
			);
			if (all_digits)
				return Builtin{name, name, "Exact-width integer type.", 7};
		}
		return std::nullopt;
	}

	std::optional<Token> TokenAt(const Document& document, std::size_t offset)
	{
		Lexer                lexer(document.text);
		std::optional<Token> touching_before;
		for (;;)
		{
			const Token token = lexer.Next();
			if (ContainsOffset(token.span, offset))
			{
				if (token.kind != TokenKind::Identifier && touching_before
				    && touching_before->kind == TokenKind::Identifier)
					return touching_before;
				return token;
			}
			if (offset > 0 && token.span.end.offset == offset
			    && token.span.begin.offset < offset)
				touching_before = token;
			if (token.kind == TokenKind::End || token.span.begin.offset > offset)
				return touching_before;
		}
	}

	bool IsIdentifier(std::string_view name)
	{
		if (name.empty())
			return false;
		const auto starts_identifier = [](char value)
		{ return value == '_' || std::isalpha(static_cast<unsigned char>(value)) != 0; };
		const auto continues_identifier = [](char value)
		{ return value == '_' || std::isalnum(static_cast<unsigned char>(value)) != 0; };
		return starts_identifier(name.front())
		    && std::all_of(name.begin() + 1, name.end(), continues_identifier)
		    && Lexer::ClassifyIdentifier(name) == TokenKind::Identifier;
	}

	json Location(const Document& document, const SourceSpan& span)
	{
		return {
			{  "uri",         document.uri},
			{"range", document.Range(span)}
		};
	}

	json RangeForText(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		const SourceSpan&               span
	)
	{
		const auto [sl, sc] = PositionFromOffset(text, line_starts, span.begin.offset);
		const auto [el, ec] = PositionFromOffset(text, line_starts, span.end.offset);
		return {
			{"start", {{"line", sl}, {"character", sc}}},
			{  "end", {{"line", el}, {"character", ec}}}
		};
	}

	json DiagnosticJsonForText(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		const Diagnostic&               diagnostic
	)
	{
		std::string message = SanitizeUtf8(
			std::string(DiagnosticPhaseName(diagnostic.phase)) + ": " + diagnostic.message
		);
		if (!diagnostic.detail.empty())
			message += "\n" + SanitizeUtf8(diagnostic.detail);
		if (message.size() > kMaxDiagnosticMessageBytes)
		{
			std::size_t cut = kMaxDiagnosticMessageBytes - 3;
			while (cut > 0 && (static_cast<unsigned char>(message[cut]) & 0xC0u) == 0x80u)
				--cut;
			message.resize(cut);
			message += "...";
		}
		int severity = 1;
		if (diagnostic.severity == DiagnosticSeverity::Warning)
			severity = 2;
		else if (diagnostic.severity == DiagnosticSeverity::Note)
			severity = 3;
		json item = {
			{   "range", RangeForText(text, line_starts, diagnostic.span)},
			{"severity",                                         severity},
			{  "source",                                       "rhenium"},
			{    "code",            DiagnosticPhaseName(diagnostic.phase)},
			{ "message",                               std::move(message)},
		};
		if (!diagnostic.obligation.empty() || !diagnostic.counterexample.empty()
		    || !diagnostic.suggestion.empty())
		{
			std::vector<json::Member> data_members;
			data_members.reserve(3);
			if (!diagnostic.obligation.empty())
				data_members.push_back({"obligation", SanitizeUtf8(diagnostic.obligation)});
			if (!diagnostic.counterexample.empty())
			{
				std::vector<json::Member> ce_members;
				ce_members.reserve(diagnostic.counterexample.size());
				for (const auto& [k, v]: diagnostic.counterexample)
					ce_members.push_back({SanitizeUtf8(k), SanitizeUtf8(v)});
				data_members.push_back({"counterexample", json::Object(std::move(ce_members))});
			}
			if (!diagnostic.suggestion.empty())
				data_members.push_back({"suggestion", SanitizeUtf8(diagnostic.suggestion)});
			item["data"] = json::Object(std::move(data_members));
		}
		return item;
	}

	json DiagnosticsJsonForText(
		std::string_view                text,
		const std::vector<std::size_t>& line_starts,
		const std::vector<Diagnostic>&  diagnostics
	)
	{
		std::vector<const Diagnostic*> ordered;
		ordered.reserve(diagnostics.size());
		for (const Diagnostic& d: diagnostics)
			ordered.push_back(&d);
		std::stable_sort(
			ordered.begin(),
			ordered.end(),
			[](const Diagnostic* a, const Diagnostic* b)
			{
				if (a->span.begin.offset != b->span.begin.offset)
					return a->span.begin.offset < b->span.begin.offset;
				return a->span.end.offset < b->span.end.offset;
			}
		);
		const std::size_t      count = std::min(ordered.size(), kMaxDiagnosticsPerDocument);
		std::vector<json>      items;
		items.reserve(count);
		for (std::size_t index = 0; index < count; ++index)
			items.push_back(DiagnosticJsonForText(text, line_starts, *ordered[index]));
		if (ordered.size() > kMaxDiagnosticsPerDocument)
		{
			items.back() = {
				{   "range",
			     {{"start", {{"line", 0}, {"character", 0}}},
                 {"end", {{"line", 0}, {"character", 1}}}}           },
				{"severity",										2},
				{  "source",							   "rhenium"},
				{    "code",								  "limit"},
				{ "message",
			     "Too many diagnostics; showing the first "
                 + std::to_string(kMaxDiagnosticsPerDocument - 1)    },
			};
		}
		return json::Array(std::move(items));
	}

	json DocumentDiagnostics(const Document& document)
	{
		return DiagnosticsJsonForText(document.text, document.line_starts, document.diagnostics);
	}

	class LspServer
	{
	public:
		using MessageSink = std::function<void(json)>;

		explicit LspServer(
			MessageSink sink,
			bool        async_proving = false,
			LspOptions  options       = {}
		)
			: m_sink(std::move(sink))
			, m_async_proving(async_proving)
			, m_options(std::move(options))
		{
			if (m_async_proving)
				m_proof_worker = SizedThread([this]() { ProofWorkerLoop(); });
		}

		~LspServer() { StopWorker(); }

		LspServer(const LspServer&)            = delete;
		LspServer& operator=(const LspServer&) = delete;

		void WaitForIdle()
		{
			if (!m_async_proving)
				return;
			std::unique_lock<std::mutex> lock(m_queue_mutex);
			m_idle_cv.wait(lock, [this]() { return m_queue.empty() && !m_worker_busy; });
		}

		LspProofStats ProofStats() const
		{
			std::lock_guard<std::mutex> lock(m_state_mutex);
			return m_proof_stats;
		}

		void HandlePayload(std::string_view payload)
		{
			JsonParseLimits limits;
			limits.max_input_bytes     = kMaxMessageBytes;
			limits.max_depth           = 64u;
			limits.max_tokens          = kMaxLspTokens;
			limits.max_dom_bytes       = kMaxLspDomBytes;
			limits.require_object_root = false;

			JsonParseResult diag;
			auto            parsed = json::TryParse(payload, &diag, limits);
			if (!parsed)
			{
				SendError(json(), -32700, "Parse error");
				return;
			}
			if (!parsed->IsObject())
			{
				SendError(json(), -32600, "Invalid Request");
				return;
			}
			Handle(*parsed);
		}

		bool ShouldExit() const { return m_exit_requested; }
		int  ExitCode() const { return m_shutdown_received ? 0 : 1; }

	private:
		void Handle(const json& message)
		{
			static const json kNullValue;
			static const json kEmptyObject = json::Object();

			const json* id_ptr = message.Contains("id") ? &message.At("id") : nullptr;
			if (id_ptr != nullptr && !id_ptr->IsInt64() && !id_ptr->IsString())
			{
				SendError(kNullValue, -32600, "Invalid Request");
				return;
			}
			const json& id = id_ptr != nullptr ? *id_ptr : kNullValue;
			if (!message.Contains("jsonrpc") || !message.At("jsonrpc").IsString()
			    || message.At("jsonrpc").AsString() != "2.0")
			{
				SendError(id, -32600, "Invalid Request");
				return;
			}
			if (!message.Contains("method") || !message.At("method").IsString())
			{
				// Silently accept client responses to server-initiated requests (e.g.
				// `window/workDoneProgress/create`).
				if (!id.IsNull() && (message.Contains("result") || message.Contains("error")))
					return;
				if (!id.IsNull())
					SendError(id, -32600, "Invalid Request");
				return;
			}
			const std::string& method = message.At("method").AsString();
			const json&        params =
				message.Contains("params") ? message.At("params") : kEmptyObject;
			try
			{
				if (method == "initialize")
					HandleInitialize(id, params);
				else if (method == "exit")
					m_exit_requested = true;
				else if (!m_initialized)
				{
					if (!id.IsNull())
						SendError(id, -32002, "Server not initialized");
					return;
				}
				else if (method == "initialized")
					return;
				else if (method == "shutdown")
				{
					if (id.IsNull())
						return;
					m_shutdown_received = true;
					CancelAllPendingProofs();
					SendResult(id, json());
				}
				else if (m_shutdown_received)
					SendError(id, -32600, "Server has shut down");
				else if (method == "textDocument/didOpen")
					HandleDidOpen(params);
				else if (method == "textDocument/didChange")
					HandleDidChange(params);
				else if (method == "textDocument/didClose")
					HandleDidClose(params);
				else if (method == "textDocument/formatting")
					HandleFormatting(id, params);
				else if (method == "textDocument/documentSymbol")
					HandleDocumentSymbols(id, params);
				else if (method == "textDocument/hover")
					HandleHover(id, params);
				else if (method == "textDocument/definition")
					HandleDefinition(id, params);
				else if (method == "textDocument/references")
					HandleReferences(id, params);
				else if (method == "textDocument/prepareRename")
					HandlePrepareRename(id, params);
				else if (method == "textDocument/rename")
					HandleRename(id, params);
				else if (method == "textDocument/completion")
					HandleCompletion(id, params);
				else if (!id.IsNull())
					SendError(id, -32601, "Method not found");
			}
			catch (const JsonError& error)
			{
				if (!id.IsNull())
					SendError(id, -32602, std::string("Invalid params: ") + error.what());
			}
		}

		void HandleInitialize(const json& id, const json& params)
		{
			if (id.IsNull())
				return;
			if (m_initialized)
			{
				SendError(id, -32600, "Server already initialized");
				return;
			}
			if (!params.IsObject())
			{
				SendError(id, -32602, "Invalid params: initialize params must be an object");
				return;
			}

			bool                     staged_progress = m_client_supports_progress;
			std::vector<std::string> staged_roots;
			LspOptions               staged_options = m_options;

			if (params.IsObject())
			{
				if (params.Contains("capabilities") && params.At("capabilities").IsObject())
				{
					const json& caps = params.At("capabilities");
					if (caps.Contains("window") && caps.At("window").IsObject())
						staged_progress = caps.At("window").Value("workDoneProgress", false);
				}
				if (params.Contains("rootUri") && params.At("rootUri").IsString())
					staged_roots.push_back(UriToPath(params.At("rootUri").AsString()));
				else if (params.Contains("rootPath") && params.At("rootPath").IsString())
					staged_roots.push_back(params.At("rootPath").AsString());
				if (params.Contains("workspaceFolders") && params.At("workspaceFolders").IsArray())
				{
					for (const auto& wf: params.At("workspaceFolders").AsArray())
						if (wf.IsObject() && wf.Contains("uri") && wf.At("uri").IsString())
							staged_roots.push_back(UriToPath(wf.At("uri").AsString()));
				}
				if (params.Contains("initializationOptions")
				    && params.At("initializationOptions").IsObject())
				{
					const json& init = params.At("initializationOptions");
					if (init.Contains("modulePaths") && init.At("modulePaths").IsArray())
						for (const auto& mp: init.At("modulePaths").AsArray())
							if (mp.IsString())
								staged_options.module_paths.push_back(mp.AsString());
					if (init.Contains("cfgFlags") && init.At("cfgFlags").IsObject())
						for (const auto& entry: init.At("cfgFlags").AsObject())
							if (entry.value.IsBool())
								staged_options.cfg_flags[entry.key] = entry.value.AsBool();
					if (init.Contains("maxThreads") && init.At("maxThreads").IsUInt64())
						staged_options.max_threads = init.At("maxThreads").AsSizeT();
#if defined(__EMSCRIPTEN__) && !defined(__EMSCRIPTEN_PTHREADS__)
					staged_options.max_threads = 1;
#endif
				}
			}

			// Commit atomically after all options have been parsed and validated.
			m_client_supports_progress = staged_progress;
			m_workspace_roots.insert(
				m_workspace_roots.end(),
				std::make_move_iterator(staged_roots.begin()),
				std::make_move_iterator(staged_roots.end())
			);
			m_options     = std::move(staged_options);
			m_initialized = true;

			json capabilities;
			capabilities["positionEncoding"] = "utf-16";
			capabilities["textDocumentSync"] = {
				{"openClose", true},
				{   "change",    1}
			};
			capabilities["documentFormattingProvider"] = true;
			capabilities["documentSymbolProvider"]     = true;
			capabilities["hoverProvider"]              = true;
			capabilities["definitionProvider"]         = true;
			capabilities["referencesProvider"]         = true;
			capabilities["renameProvider"]             = {
                {"prepareProvider", true}
            };
			capabilities["completionProvider"] = {
				{  "resolveProvider",              false},
				{"triggerCharacters", json::Array({"."})},
			};
			SendResult(
				id,
				{
					{"capabilities",                          std::move(capabilities)},
					{  "serverInfo", {{"name", "rhenium-lsp"}, {"version", "0.1.0"}}}
            }
			);
		}

		static std::string DocumentUri(const json& params)
		{
			return params.At("textDocument").At("uri").AsString();
		}

		static std::optional<std::int64_t> DocumentVersion(const json& item)
		{
			if (!item.Contains("version") || item.At("version").IsNull())
				return std::nullopt;
			if (!item.At("version").IsInt64())
				throw JsonError("document version must be a signed 64-bit integer");
			return item.At("version").AsInt64();
		}

		static std::string DiskModuleNameForUri(const std::string& uri)
		{
			const std::string path = UriToPath(uri);
			if (path.empty())
				return {};
			const auto text = ReadSourceFile(path);
			if (!text)
				return {};
			if (const auto h = ScanModuleHeaderFromSource(*text))
				return h->name;
			return {};
		}

		void ReanalyzeDependentsOf(
			const std::string& mod_name,
			const std::string& source_uri,
			const std::string& source_path = {}
		)
		{
			if (mod_name.empty() && source_path.empty())
				return;
			std::unordered_set<std::string> visited;
			visited.insert(source_uri);
			std::deque<std::pair<std::string, std::string>> work;
			work.emplace_back(mod_name, source_path);
			while (!work.empty())
			{
				const auto [cur_mod, cur_path] = std::move(work.front());
				work.pop_front();
				for (const std::string& dep_uri:
				     m_documents.DependentUris(cur_mod, cur_path, source_uri))
				{
					if (!visited.insert(dep_uri).second)
						continue;
					if (Document* dep_doc =
					        m_documents.Reanalyze(dep_uri, m_options, m_workspace_roots))
					{
						AnalyzeAndPublish(*dep_doc);
						const std::string dep_mod = m_documents.DeclaredModuleName(dep_uri);
						if (!dep_mod.empty() || !dep_doc->path.empty())
							work.emplace_back(dep_mod, dep_doc->path);
					}
				}
			}
		}

		void HandleDidOpen(const json& params)
		{
			const json&       item     = params.At("textDocument");
			const std::string uri      = item.At("uri").AsString();
			const std::string text     = item.At("text").AsString();
			const std::string old_mod  = m_documents.DeclaredModuleName(uri);
			const std::string disk_mod = DiskModuleNameForUri(uri);
			const std::string norm_p   = UriToPath(uri);
			Document&         doc =
				m_documents.Open(uri, text, m_options, m_workspace_roots, DocumentVersion(item));
			AnalyzeAndPublish(doc);
			const std::string new_mod = m_documents.DeclaredModuleName(uri);
			std::unordered_set<std::string> mods;
			if (!old_mod.empty())
				mods.insert(old_mod);
			if (!disk_mod.empty())
				mods.insert(disk_mod);
			if (!new_mod.empty())
				mods.insert(new_mod);
			if (mods.empty())
				ReanalyzeDependentsOf({}, uri, norm_p);
			else
				for (const std::string& m: mods)
					ReanalyzeDependentsOf(m, uri, norm_p);
		}

		void HandleDidChange(const json& params)
		{
			const json&       item    = params.At("textDocument");
			const std::string uri     = item.At("uri").AsString();
			const json&       changes = params.At("contentChanges");
			if (!changes.IsArray() || changes.Empty())
				return;
			const std::string text    = changes.Back().At("text").AsString();
			const std::string old_mod = m_documents.DeclaredModuleName(uri);
			const std::string norm_p  = UriToPath(uri);
			Document&         doc =
				m_documents.Open(uri, text, m_options, m_workspace_roots, DocumentVersion(item));
			AnalyzeAndPublish(doc);
			const std::string new_mod = m_documents.DeclaredModuleName(uri);
			if (!old_mod.empty() && old_mod != new_mod)
				ReanalyzeDependentsOf(old_mod, uri, norm_p);
			if (!new_mod.empty() || !norm_p.empty())
				ReanalyzeDependentsOf(new_mod, uri, norm_p);
		}

		void HandleDidClose(const json& params)
		{
			const std::string uri      = DocumentUri(params);
			const std::string old_mod  = m_documents.DeclaredModuleName(uri);
			const std::string disk_mod = DiskModuleNameForUri(uri);
			const std::string norm_p   = UriToPath(uri);
			CancelUri(uri, true);
			m_documents.Close(uri);
			json close_msg = {
				{"jsonrpc",										  "2.0"},
				{ "method",              "textDocument/publishDiagnostics"},
				{ "params", {{"uri", uri}, {"diagnostics", json::Array()}}},
			};
			{
				std::lock_guard<std::mutex> lock(m_state_mutex);
				Send(std::move(close_msg));
			}
			std::unordered_set<std::string> mods;
			if (!old_mod.empty())
				mods.insert(old_mod);
			if (!disk_mod.empty())
				mods.insert(disk_mod);
			if (mods.empty())
				ReanalyzeDependentsOf({}, uri, norm_p);
			else
				for (const std::string& m: mods)
					ReanalyzeDependentsOf(m, uri, norm_p);
		}

		struct ProofJob
		{
			std::string                         uri;
			std::optional<std::int64_t>         version;
			std::uint64_t                       generation = 0;
			std::string                         text;
			std::vector<std::size_t>            line_starts;
			std::vector<Diagnostic>             base_diagnostics;
			VerificationModule                  ir_module;
			std::shared_ptr<FunctionProofCache> fn_cache;
			std::shared_ptr<std::atomic<bool>>  cancel;
			bool                                client_supports_progress = false;
			std::size_t                         max_threads              = 0;
		};

		std::pair<std::uint64_t, std::shared_ptr<FunctionProofCache>> CancelUri(
			const std::string& uri,
			bool               closing
		)
		{
			std::uint64_t                       generation = 0;
			std::shared_ptr<FunctionProofCache> fn_cache;
			{
				std::lock_guard<std::mutex> lock(m_state_mutex);
				generation = ++m_uri_generations[uri];
				if (auto it = m_uri_cancels.find(uri); it != m_uri_cancels.end() && it->second)
					it->second->store(true, std::memory_order_relaxed);
				if (closing)
				{
					m_uri_cancels.erase(uri);
					m_fn_caches.erase(uri);
					m_closed_uris.insert(uri);
				}
				else
				{
					m_closed_uris.erase(uri);
					auto& slot = m_fn_caches[uri];
					if (!slot)
						slot = std::make_shared<FunctionProofCache>();
					fn_cache = slot;
				}
			}
			if (m_async_proving)
			{
				std::size_t dropped = 0;
				{
					std::lock_guard<std::mutex> qlock(m_queue_mutex);
					for (auto it = m_queue.begin(); it != m_queue.end();)
					{
						if (it->uri == uri)
						{
							if (it->cancel)
								it->cancel->store(true, std::memory_order_relaxed);
							it = m_queue.erase(it);
							++dropped;
						}
						else
							++it;
					}
				}
				if (dropped > 0)
				{
					std::lock_guard<std::mutex> lock(m_state_mutex);
					m_proof_stats.jobs_cancelled += dropped;
				}
			}
			return {generation, std::move(fn_cache)};
		}

		void CancelAllPendingProofs()
		{
			{
				std::lock_guard<std::mutex> lock(m_state_mutex);
				for (auto& [uri, flag]: m_uri_cancels)
					if (flag)
						flag->store(true, std::memory_order_relaxed);
				for (auto& [uri, gen]: m_uri_generations)
					++gen;
			}
			if (m_async_proving)
			{
				std::size_t dropped = 0;
				{
					std::lock_guard<std::mutex> qlock(m_queue_mutex);
					for (auto& job: m_queue)
						if (job.cancel)
							job.cancel->store(true, std::memory_order_relaxed);
					dropped = m_queue.size();
					m_queue.clear();
				}
				if (dropped > 0)
				{
					std::lock_guard<std::mutex> lock(m_state_mutex);
					m_proof_stats.jobs_cancelled += dropped;
				}
				WaitForIdle();
			}
		}

		void StopWorker()
		{
			if (!m_async_proving)
				return;
			{
				std::lock_guard<std::mutex> lock(m_state_mutex);
				for (auto& [uri, flag]: m_uri_cancels)
					if (flag)
						flag->store(true, std::memory_order_relaxed);
			}
			{
				std::lock_guard<std::mutex> qlock(m_queue_mutex);
				m_stop_worker = true;
				m_queue.clear();
			}
			m_queue_cv.notify_all();
			if (m_proof_worker.joinable())
				m_proof_worker.join();
		}

		void AnalyzeAndPublish(Document& document)
		{
			const auto [generation, fn_cache] = CancelUri(document.uri, false);
			if (!document.syntax_valid || !document.ast || HasErrors(document.diagnostics))
			{
				PublishDiagnostics(document);
				return;
			}
			VerificationBuildResult built = BuildVerificationIR(*document.ast, document.semantics);
			if (HasErrors(built.diagnostics))
			{
				AppendDiagnostics(document.diagnostics, std::move(built.diagnostics));
				PublishDiagnostics(document);
				return;
			}

			auto effective_threads = [&]() -> std::size_t
			{
#if defined(__EMSCRIPTEN__) && !defined(__EMSCRIPTEN_PTHREADS__)
				return 1u;
#else
				if (m_options.max_threads > 0)
					return m_options.max_threads;
				const unsigned hw = std::thread::hardware_concurrency();
				return hw > 1 ? std::min<std::size_t>(hw, 4u) : 1u;
#endif
			};
			if (!m_async_proving)
			{
				ProofOptions opts;
				opts.max_threads    = effective_threads();
				opts.shared_cache   = &m_vc_cache;
				opts.function_cache = fn_cache.get();
				VerificationProofResult proof = ProveVerificationIR(built.module, opts);
				{
					std::lock_guard<std::mutex> lock(m_state_mutex);
					m_proof_stats.functions_cached   = proof.statistics.functions_cached;
					m_proof_stats.functions_reproved = proof.statistics.functions_reproved;
					++m_proof_stats.jobs_completed;
				}
				AppendDiagnostics(document.diagnostics, std::move(proof.diagnostics));
				PublishDiagnostics(document);
				return;
			}

			// Async mode: publish fast synchronous syntax/type diagnostics immediately,
			// then run incremental per-function proving on the background worker.
			PublishDiagnostics(document);
			auto cancel = std::make_shared<std::atomic<bool>>(false);
			{
				std::lock_guard<std::mutex> lock(m_state_mutex);
				m_uri_cancels[document.uri] = cancel;
			}
			ProofJob job;
			job.uri              = document.uri;
			job.version          = document.version;
			job.generation       = generation;
			job.text             = document.text;
			job.line_starts      = document.line_starts;
			job.base_diagnostics = document.diagnostics;
			job.ir_module        = std::move(built.module);
			job.fn_cache                 = fn_cache;
			job.cancel                   = std::move(cancel);
			job.client_supports_progress = m_client_supports_progress;
			job.max_threads              = m_options.max_threads;
			{
				std::lock_guard<std::mutex> qlock(m_queue_mutex);
				m_queue.push_back(std::move(job));
			}
			m_queue_cv.notify_one();
		}

		void ProofWorkerLoop()
		{
			for (;;)
			{
				ProofJob job;
				{
					std::unique_lock<std::mutex> qlock(m_queue_mutex);
					m_queue_cv.wait(qlock, [this]() { return m_stop_worker || !m_queue.empty(); });
					if (m_stop_worker)
						return;
					job           = std::move(m_queue.front());
					m_queue.pop_front();
					m_worker_busy = true;
				}

				try
				{
					if (job.cancel && job.cancel->load(std::memory_order_relaxed))
					{
						std::lock_guard<std::mutex> lock(m_state_mutex);
						++m_proof_stats.jobs_cancelled;
					}
					else
					{
						const std::uint64_t seq = ++m_progress_seq;
						const std::string   progress_token =
							"rhenium-proof-" + std::to_string(job.generation) + "-"
							+ std::to_string(seq);
						if (job.client_supports_progress)
						{
							Send({
								{"jsonrpc",                          "2.0"},
								{     "id",  "rhenium-progress-" + std::to_string(seq)},
								{ "method", "window/workDoneProgress/create"},
								{ "params",      {{"token", progress_token}}},
							});
							Send({
								{"jsonrpc", "2.0"},
								{ "method", "$/progress"},
								{ "params",
								 {{"token", progress_token},
								  {"value",
								   {{"kind", "begin"},
								    {"title", "Verifying Rhenium proofs"},
								    {"cancellable", false}}}}},
							});
						}
						ProofOptions opts;
						if (job.max_threads > 0)
							opts.max_threads = job.max_threads;
						else
						{
							const unsigned hw = std::thread::hardware_concurrency();
							opts.max_threads  = hw > 1 ? std::min<std::size_t>(hw, 4u) : 1u;
						}
						opts.shared_cache   = &m_vc_cache;
						opts.function_cache = job.fn_cache.get();
						opts.cancel_flag    = job.cancel.get();
						VerificationProofResult proof = ProveVerificationIR(job.ir_module, opts);

						bool stale = proof.cancelled
						          || (job.cancel && job.cancel->load(std::memory_order_relaxed));
						{
							std::lock_guard<std::mutex> lock(m_state_mutex);
							const auto                  gen_it = m_uri_generations.find(job.uri);
							if (gen_it == m_uri_generations.end() || gen_it->second != job.generation
							    || m_closed_uris.count(job.uri) != 0)
								stale = true;
							if (stale)
							{
								++m_proof_stats.jobs_cancelled;
							}
							else
							{
								m_proof_stats.functions_cached   = proof.statistics.functions_cached;
								m_proof_stats.functions_reproved = proof.statistics.functions_reproved;
								++m_proof_stats.jobs_completed;
							}
						}

						if (job.client_supports_progress)
						{
							std::size_t err_count = 0;
							for (const Diagnostic& d: proof.diagnostics)
								if (d.severity == DiagnosticSeverity::Error)
									++err_count;
							std::string end_msg;
							if (stale || proof.cancelled)
								end_msg = "Cancelled";
							else if (err_count > 0)
								end_msg = "Verification failed (" + std::to_string(err_count)
								        + (err_count == 1 ? " error)" : " errors)");
							else
								end_msg = "Verified ("
								        + std::to_string(proof.statistics.functions_reproved)
								        + " reproved, "
								        + std::to_string(proof.statistics.functions_cached)
								        + " cached)";
							Send({
								{"jsonrpc", "2.0"},
								{ "method", "$/progress"},
								{ "params",
								 {{"token", progress_token},
								  {"value", {{"kind", "end"}, {"message", std::move(end_msg)}}}}},
							});
						}

						if (!stale)
						{
							AppendDiagnostics(job.base_diagnostics, std::move(proof.diagnostics));
							json params = {
								{        "uri",                                                job.uri},
								{"diagnostics",
								 DiagnosticsJsonForText(job.text, job.line_starts, job.base_diagnostics)},
							};
							if (job.version)
								params["version"] = *job.version;
							json msg = {
								{"jsonrpc",                             "2.0"},
								{ "method", "textDocument/publishDiagnostics"},
								{ "params",                 std::move(params)},
							};
							// Serialize final generation check and diagnostic publication under
							// `m_state_mutex` so a concurrent edit/close cannot overtake a stale
							// async publish.
							std::lock_guard<std::mutex> lock(m_state_mutex);
							const auto                  gen_it = m_uri_generations.find(job.uri);
							if (gen_it != m_uri_generations.end() && gen_it->second == job.generation
							    && m_closed_uris.count(job.uri) == 0)
							{
								Send(std::move(msg));
							}
						}
					}
				}
				catch (const JsonError&)
				{
					// Never let serialization/JSON exceptions escape the background proof worker.
				}

				{
					std::lock_guard<std::mutex> qlock(m_queue_mutex);
					m_worker_busy = false;
				}
				m_idle_cv.notify_all();
			}
		}

		const Document* GetDocument(const json& params)
		{
			return m_documents.Get(DocumentUri(params), m_options, m_workspace_roots);
		}

		void HandleFormatting(const json& id, const json& params)
		{
			const Document* document = GetDocument(params);
			json            edits    = json::Array();
			if (document != nullptr && document->syntax_valid && document->ast)
			{
				int line_length = kDefaultFormatterLineLength;
				if (params.Contains("options") && params.At("options").IsObject())
					line_length =
						params.At("options").Value("rheniumLineLength", kDefaultFormatterLineLength);
				line_length = std::clamp(line_length, 40, 400);
				const std::string formatted =
					Formatter().Format(document->text, *document->ast, line_length);
				if (formatted != document->text)
				{
					edits.PushBack({
						{  "range",
					     {{"start", {{"line", 0}, {"character", 0}}},
                         {"end", document->Position(document->text.size())}} },
						{"newText",                                 formatted},
					});
				}
			}
			SendResult(id, std::move(edits));
		}

		json DocumentSymbolJson(const Document& document, const IndexedSymbol& symbol) const
		{
			return {
				{          "name",                      symbol.name},
				{        "detail",                    symbol.detail},
				{          "kind",                      symbol.kind},
				{         "range", document.Range(symbol.full_span)},
				{"selectionRange", document.Range(symbol.name_span)},
			};
		}

		void HandleDocumentSymbols(const json& id, const json& params)
		{
			const Document* document = GetDocument(params);
			json            result   = json::Array();
			if (document == nullptr || !document->symbols)
			{
				SendResult(id, std::move(result));
				return;
			}
			for (const IndexedSymbol& symbol: document->symbols->Symbols())
			{
				if (!symbol.top_level)
					continue;
				json item = DocumentSymbolJson(*document, symbol);
				if (symbol.kind == 10 || symbol.kind == 23)
				{
					const int child_kind = symbol.kind == 10 ? 22 : 8;
					item["children"]     = json::Array();
					for (const IndexedSymbol& child: document->symbols->Symbols())
						if (child.kind == child_kind
						    && ContainsOffset(symbol.full_span, child.name_span.begin.offset))
							item["children"].PushBack(DocumentSymbolJson(*document, child));
				}
				result.PushBack(std::move(item));
			}
			SendResult(id, std::move(result));
		}

		struct SymbolQuery
		{
			const Document*      document = nullptr;
			const IndexedSymbol* symbol   = nullptr;
			SourceSpan           occurrence_span;
		};

		SymbolQuery SymbolFromParams(const json& params)
		{
			const Document* document = GetDocument(params);
			if (document == nullptr || !document->symbols)
				return {document, nullptr, {}};
			const std::size_t offset   = document->Offset(params.At("position"));
			const auto        resolved = document->symbols->ResolveAt(offset);
			return resolved ? SymbolQuery{document, resolved->symbol, resolved->occurrence_span}
			                : SymbolQuery{document, nullptr, {}};
		}

		struct ExternalResolution
		{
			const ExternalTarget* target = nullptr;
			SourceSpan            occurrence_span;
			std::string           key;
			bool                  is_module = false;
		};

		std::optional<ExternalResolution> ResolveExternalAt(
			const Document& document,
			std::size_t     offset
		) const
		{
			if (!document.ast
			    || (document.external_modules.empty() && document.external_symbols.empty()))
				return std::nullopt;

			// Require cursor to sit on (or immediately after) an identifier token so clicking
			// on comments/punctuation inside `import demo /* note */ . dep;` never fires.
			const std::optional<Token> tok = TokenAt(document, offset);
			if (!tok || tok->kind != TokenKind::Identifier)
				return std::nullopt;

			// 1. Direct click/hover on an identifier token inside `import a.b [as c];`.
			for (const ImportDecl& imp: document.ast->imports)
			{
				if (ContainsOffset(imp.module_span, tok->span.begin.offset))
				{
					if (const auto it = document.external_modules.find(imp.module_name);
					    it != document.external_modules.end())
						return ExternalResolution{&it->second, tok->span, imp.module_name, true};
				}
				if (imp.has_explicit_alias
				    && ContainsOffset(imp.alias_span, tok->span.begin.offset))
				{
					if (const auto it = document.external_modules.find(imp.module_name);
					    it != document.external_modules.end())
						return ExternalResolution{&it->second, tok->span, imp.module_name, true};
				}
			}

			// 2. Exact AST-indexed external symbol/module reference (handles comments between
			//    `d./* call */get()`, exact semantic receiver types `d.Box2.value`, etc.).
			if (document.symbols)
			{
				if (const auto ext_occ = document.symbols->ResolveExternalAt(offset))
				{
					if (ext_occ->is_module)
					{
						if (const auto it = document.external_modules.find(ext_occ->key);
						    it != document.external_modules.end())
							return ExternalResolution{&it->second, ext_occ->span, ext_occ->key, true};
					}
					else
					{
						if (const auto it = document.external_symbols.find(ext_occ->key);
						    it != document.external_symbols.end())
							return ExternalResolution{&it->second, ext_occ->span, ext_occ->key, false};
					}
				}
			}

			// 3. Direct click/hover on an import alias identifier `<alias>` itself.
			if (const auto ait = document.semantics.import_aliases.find(std::string(tok->text));
			    ait != document.semantics.import_aliases.end())
			{
				if (const auto mit = document.external_modules.find(ait->second);
				    mit != document.external_modules.end())
					return ExternalResolution{&mit->second, tok->span, ait->second, true};
			}
			return std::nullopt;
		}

		static std::string FormatHoverMarkdown(std::string_view signature, std::string_view doc)
		{
			std::string value = "```rhenium\n" + std::string(signature) + "\n```";
			if (!doc.empty())
			{
				value += "\n\n";
				value.append(doc.data(), doc.size());
			}
			return value;
		}

		void HandleHover(const json& id, const json& params)
		{
			const SymbolQuery    query    = SymbolFromParams(params);
			const Document*      document = query.document;
			const IndexedSymbol* symbol   = query.symbol;
			if (document == nullptr)
			{
				SendResult(id, json());
				return;
			}
			if (symbol != nullptr)
			{
				const std::string user_doc = NormalizeDocumentation(document->text, symbol->doc);
				const std::string doc = CombineHoverDocs(user_doc, symbol->hover_semantic_doc);
				const std::string& sig =
					!symbol->hover_signature.empty() ? symbol->hover_signature : symbol->detail;
				const std::string value = FormatHoverMarkdown(sig, doc);
				SendResult(
					id,
					{
						{"contents", {{"kind", "markdown"}, {"value", value}}},
						{   "range",   document->Range(query.occurrence_span)}
                }
				);
				return;
			}
			const std::size_t offset = document->Offset(params.At("position"));
			if (const auto ext = ResolveExternalAt(*document, offset); ext && ext->target)
			{
				const std::string sig =
					FormatSignatureTextForHover(ext->target->detail, kHoverMaxCols);
				const std::string value =
					FormatHoverMarkdown(sig, ext->target->documentation);
				SendResult(
					id,
					{
						{"contents", {{"kind", "markdown"}, {"value", value}}},
						{   "range",     document->Range(ext->occurrence_span)}
					}
				);
				return;
			}
			if (document->symbols)
			{
				if (const auto member = document->symbols->ResolveBuiltinMemberAt(offset))
				{
					const std::string value =
						FormatHoverMarkdown(member->signature, member->documentation);
					SendResult(
						id,
						{
							{"contents", {{"kind", "markdown"}, {"value", value}}},
							{   "range",                document->Range(member->span)}
						}
					);
					return;
				}
			}
			std::optional<Token> token  = TokenAt(*document, offset);
			if (token)
			{
				if (const auto header = ScanModuleHeaderFromSource(document->text);
				    header && ContainsOffset(header->span, token->span.begin.offset))
				{
					const std::string doc =
						document->ast ? NormalizeDocumentation(document->text, document->ast->doc)
						              : std::string{};
					const std::string value = FormatHoverMarkdown("module " + header->name, doc);
					SendResult(
						id,
						{
							{"contents", {{"kind", "markdown"}, {"value", value}}},
							{   "range",             document->Range(header->span)}
						}
					);
					return;
				}
				if (const auto builtin = BuiltinNamed(token->text))
				{
					const std::string sig =
						FormatSignatureTextForHover(builtin->signature, kHoverMaxCols);
					std::string doc(builtin->documentation);
					if (token->text == "usize")
						doc = DescribeIntegerSemantics("usize", 64, false);
					else if (token->text == "isize")
						doc = DescribeIntegerSemantics("isize", 64, true);
					else if (token->text.size() >= 2u
					         && (token->text[0] == 'u' || token->text[0] == 'i'))
					{
						if (const auto int_ty = TypeFromSyntaxFallback(
								TypeSyntax::Named(token->text, token->span)
							);
						    int_ty && int_ty->kind == Type::Kind::Integer)
							doc = DescribeIntegerSemantics(
								int_ty->name, int_ty->bit_width, int_ty->is_signed
							);
					}
					const std::string value = FormatHoverMarkdown(sig, doc);
					SendResult(
						id,
						{
							{"contents", {{"kind", "markdown"}, {"value", value}}},
							{   "range",             document->Range(token->span)}
                    }
					);
					return;
				}
				if (const auto kw = KeywordHoverNamed(token->text))
				{
					const std::string value =
						FormatHoverMarkdown(kw->signature, kw->documentation);
					SendResult(
						id,
						{
							{"contents", {{"kind", "markdown"}, {"value", value}}},
							{   "range",             document->Range(token->span)}
						}
					);
					return;
				}
			}
			SendResult(id, json());
		}

		void HandleDefinition(const json& id, const json& params)
		{
			const SymbolQuery    query    = SymbolFromParams(params);
			const Document*      document = query.document;
			const IndexedSymbol* symbol   = query.symbol;
			if (document != nullptr && symbol != nullptr)
			{
				SendResult(id, json::Array({Location(*document, symbol->name_span)}));
				return;
			}
			if (document != nullptr)
			{
				const std::size_t offset = document->Offset(params.At("position"));
				if (const auto ext = ResolveExternalAt(*document, offset);
				    ext && ext->target && !ext->target->uri.empty()
				    && !ext->target->range.IsNull())
				{
					SendResult(
						id,
						json::Array({{{"uri", ext->target->uri}, {"range", ext->target->range}}})
					);
					return;
				}
			}
			SendResult(id, json::Array());
		}

		static bool IsReservedTopLevelTypeName(std::string_view name)
		{
			static constexpr std::string_view kReserved[] = {
				"void",    "bool",     "u8",       "u16",      "u32",      "u64",
				"i8",      "i16",      "i32",      "i64",      "usize",    "isize",
				"float16", "float32",  "float64",  "float128", "c_void",   "c_char",
				"u8x16",   "u8x32",    "i8x16",    "i8x32",    "u16x8",    "u16x16",
				"i16x8",   "i16x16",   "u32x4",    "u32x8",    "i32x4",    "i32x8",
				"u64x2",   "u64x4",    "i64x2",    "i64x4",    "f32x4",    "f32x8",
				"f64x2",   "f64x4",    "mask8x16", "mask8x32", "mask16x8", "mask16x16",
				"mask32x4","mask32x8", "mask64x2", "mask64x4",
			};
			return std::find(std::begin(kReserved), std::end(kReserved), name)
			    != std::end(kReserved);
		}

		void CollectOpenExternalRefsForCanonical(
			const std::string&                                      target_mod,
			const std::string&                                      target_decl,
			const std::string&                                      skip_uri,
			std::vector<std::pair<const Document*, SourceSpan>>&    out
		) const
		{
			if (target_mod.empty() || target_decl.empty())
				return;
			for (const auto& [ouri, odoc]: m_documents.Documents())
			{
				if (ouri == skip_uri || !odoc.symbols)
					continue;
				for (const ExternalOccurrence& occ: odoc.symbols->ExternalOccurrences())
				{
					if (occ.is_module)
						continue;
					const auto it = odoc.external_symbols.find(occ.key);
					if (it != odoc.external_symbols.end()
					    && it->second.canonical_module == target_mod
					    && it->second.canonical_decl == target_decl)
						out.emplace_back(&odoc, occ.span);
				}
			}
		}

		void HandleReferences(const json& id, const json& params)
		{
			const SymbolQuery    query    = SymbolFromParams(params);
			const Document*      document = query.document;
			const IndexedSymbol* symbol   = query.symbol;
			json                 result   = json::Array();
			const bool           include_declaration =
				params.Value("context", json::Object()).Value("includeDeclaration", false);
			if (document != nullptr && symbol != nullptr && document->symbols)
			{
				for (const SourceSpan& span:
				     document->symbols->References(*symbol, include_declaration))
					result.PushBack(Location(*document, span));
				// L12: Include cross-document references from open callers when querying a
				// public symbol declared in a named module.
				if (symbol->is_pub && !symbol->canonical_decl.empty() && document->ast
				    && !document->ast->name.empty())
				{
					std::vector<std::pair<const Document*, SourceSpan>> cross;
					CollectOpenExternalRefsForCanonical(
						document->ast->name,
						symbol->canonical_decl,
						document->uri,
						cross
					);
					for (const auto& [odoc, span]: cross)
						result.PushBack(Location(*odoc, span));
				}
			}
			else if (document != nullptr && document->symbols)
			{
				const std::size_t offset = document->Offset(params.At("position"));
				if (const auto ext = ResolveExternalAt(*document, offset); ext && ext->target)
				{
					if (include_declaration && !ext->target->uri.empty()
					    && !ext->target->range.IsNull())
						result.PushBack(
							{{"uri", ext->target->uri}, {"range", ext->target->range}}
						);
					for (const SourceSpan& span:
					     document->symbols->ExternalReferences(ext->key, ext->is_module))
						result.PushBack(Location(*document, span));
					if (!ext->is_module && !ext->target->canonical_module.empty()
					    && !ext->target->canonical_decl.empty())
					{
						std::vector<std::pair<const Document*, SourceSpan>> cross;
						CollectOpenExternalRefsForCanonical(
							ext->target->canonical_module,
							ext->target->canonical_decl,
							document->uri,
							cross
						);
						for (const auto& [odoc, span]: cross)
							result.PushBack(Location(*odoc, span));
					}
				}
			}
			SendResult(id, std::move(result));
		}

		void HandlePrepareRename(const json& id, const json& params)
		{
			const SymbolQuery    query    = SymbolFromParams(params);
			const Document*      document = query.document;
			const IndexedSymbol* symbol   = query.symbol;
			if (document == nullptr || symbol == nullptr || !symbol->renameable)
				SendResult(id, json());
			else
				SendResult(
					id,
					{
						{      "range", document->Range(query.occurrence_span)},
						{"placeholder",                           symbol->name}
                }
				);
		}

		void HandleRename(const json& id, const json& params)
		{
			const SymbolQuery    query    = SymbolFromParams(params);
			const Document*      document = query.document;
			const IndexedSymbol* symbol   = query.symbol;
			const std::string    new_name = params.Value("newName", "");
			if (document == nullptr || symbol == nullptr || !symbol->renameable
			    || !document->symbols || !IsIdentifier(new_name)
			    || (symbol->top_level && IsReservedTopLevelTypeName(new_name))
			    || (symbol->is_foreign_export && !IsForeignIdentifier(new_name))
			    || document->symbols->RenameWouldCapture(*symbol, new_name))
			{
				SendResult(id, json());
				return;
			}
			auto build_clean_edits = [&](const Document&          doc,
			                             std::vector<SourceSpan>& spans,
			                             json&                    edits_out) -> bool
			{
				std::sort(
					spans.begin(),
					spans.end(),
					[](const SourceSpan& a, const SourceSpan& b)
					{
						return a.begin.offset < b.begin.offset
						    || (a.begin.offset == b.begin.offset && a.end.offset < b.end.offset);
					}
				);
				std::vector<SourceSpan> clean;
				for (const SourceSpan& sp: spans)
				{
					if (sp.end.offset <= sp.begin.offset)
						continue;
					if (!clean.empty())
					{
						const SourceSpan& prev = clean.back();
						if (prev.begin.offset == sp.begin.offset
						    && prev.end.offset == sp.end.offset)
							continue;
						if (sp.begin.offset < prev.end.offset)
							return false;
					}
					clean.push_back(sp);
				}
				std::vector<json> edit_items;
				edit_items.reserve(clean.size());
				for (const SourceSpan& span: clean)
					edit_items.push_back({
						{  "range", doc.Range(span)},
						{"newText",        new_name}
					});
				edits_out = json::Array(std::move(edit_items));
				return true;
			};

			std::vector<SourceSpan> spans = document->symbols->References(*symbol, true);
			json                    primary_edits;
			if (!build_clean_edits(*document, spans, primary_edits))
			{
				SendResult(id, json());
				return;
			}
			std::vector<json::Member> change_members;
			change_members.push_back({document->uri, std::move(primary_edits)});

			// L12: Propagate public symbol renames consistently to all open callers.
			if (symbol->is_pub && !symbol->canonical_decl.empty() && document->ast
			    && !document->ast->name.empty())
			{
				std::vector<std::pair<const Document*, SourceSpan>> cross;
				CollectOpenExternalRefsForCanonical(
					document->ast->name,
					symbol->canonical_decl,
					document->uri,
					cross
				);
				std::unordered_map<const Document*, std::vector<SourceSpan>> per_doc;
				for (const auto& [odoc, sp]: cross)
					per_doc[odoc].push_back(sp);
				for (auto& [odoc, dsp]: per_doc)
				{
					json other_edits;
					if (!build_clean_edits(*odoc, dsp, other_edits))
					{
						SendResult(id, json());
						return;
					}
					change_members.push_back({odoc->uri, std::move(other_edits)});
				}
			}
			SendResult(id, {{"changes", json::Object(std::move(change_members))}});
		}

		void HandleCompletion(const json& id, const json& params)
		{
			const Document*                 document = GetDocument(params);
			std::vector<json>               items;
			std::unordered_set<std::string> emitted;
			auto add_item = [&](std::string name, int kind, std::string detail)
			{
				if (emitted.insert(name).second)
					items.push_back({
						{ "label",   std::move(name)},
						{  "kind",              kind},
						{"detail", std::move(detail)}
					});
			};
			if (document != nullptr)
			{
				const std::size_t offset = document->Offset(params.At("position"));
				// Receiver-typed `.` completion: detect `<expr>.<prefix>` at cursor.
				std::size_t scan = std::min(offset, document->text.size());
				while (scan > 0
				       && (std::isalnum(static_cast<unsigned char>(document->text[scan - 1])) != 0
				           || document->text[scan - 1] == '_'))
					--scan;
				if (scan > 0 && document->text[scan - 1] == '.')
				{
					const std::size_t dot_pos = scan - 1;
					std::size_t       recv_end = dot_pos;
					while (recv_end > 0
					       && std::isspace(static_cast<unsigned char>(document->text[recv_end - 1]))
					              != 0)
						--recv_end;
					std::size_t recv_start = recv_end;
					while (recv_start > 0
					       && (std::isalnum(
								   static_cast<unsigned char>(document->text[recv_start - 1])
							   ) != 0
					           || document->text[recv_start - 1] == '_'))
						--recv_start;
					const std::string recv_name =
						recv_start < recv_end
							? document->text.substr(recv_start, recv_end - recv_start)
							: std::string{};
					bool handled_dot = false;
					if (!recv_name.empty())
					{
						// 1. Direct enum/union type name (`Color.`, `Result.`).
						if (const auto eit = document->semantics.enums.find(recv_name);
						    eit != document->semantics.enums.end())
						{
							for (const auto& [cname, cval]: eit->second.cases)
								add_item(cname, 20, recv_name + "." + cname + " = " + std::to_string(cval));
							handled_dot = true;
						}
						else if (const auto uit = document->semantics.unions.find(recv_name);
						         uit != document->semantics.unions.end())
						{
							for (const auto& v: uit->second.variants)
								add_item(
									v.name,
									20,
									v.type.kind == Type::Kind::Void
										? recv_name + "." + v.name
										: recv_name + "." + v.name + "(" + v.type.ToString() + ")"
								);
							handled_dot = true;
						}
						else if (recv_name == "usize" || recv_name == "isize"
						         || (recv_name.size() >= 2
						             && (recv_name[0] == 'u' || recv_name[0] == 'i')
						             && std::all_of(
										 recv_name.begin() + 1,
										 recv_name.end(),
										 [](char c)
										 { return std::isdigit(static_cast<unsigned char>(c)) != 0; }
									 )))
						{
							add_item("min", 21, recv_name + ".min");
							add_item("max", 21, recv_name + ".max");
							handled_dot = true;
						}
						else
						{
							// 2. Imported module prefix (`dep.`) — include all public kinds.
							const std::string mod_prefix = recv_name + ".";
							for (const auto& [fname, fsym]: document->semantics.functions)
								if (fname.rfind(mod_prefix, 0) == 0 && fsym.is_pub)
									add_item(
										fname.substr(mod_prefix.size()),
										3,
										fsym.return_type.ToString() + " " + fname + "(...)"
									);
							for (const auto& [sname, ssym]: document->semantics.structs)
								if (sname.rfind(mod_prefix, 0) == 0 && ssym.is_pub)
									add_item(sname.substr(mod_prefix.size()), 22, "struct " + sname);
							for (const auto& [ename, esym]: document->semantics.enums)
								if (ename.rfind(mod_prefix, 0) == 0 && esym.is_pub)
									add_item(ename.substr(mod_prefix.size()), 13, "enum " + ename);
							for (const auto& [uname, usym]: document->semantics.unions)
								if (uname.rfind(mod_prefix, 0) == 0 && usym.is_pub)
									add_item(uname.substr(mod_prefix.size()), 22, "union " + uname);
							for (const auto& [aname, asym]: document->semantics.type_aliases)
								if (aname.rfind(mod_prefix, 0) == 0 && asym.is_pub)
									add_item(aname.substr(mod_prefix.size()), 7, "type " + aname);
							for (const auto& [gname, gsym]: document->semantics.globals)
								if (gname.rfind(mod_prefix, 0) == 0 && gsym.is_pub)
									add_item(
										gname.substr(mod_prefix.size()),
										21,
										"const " + gsym.type.ToString()
									);
							if (!items.empty())
								handled_dot = true;

							// 2b. Partial/unfinished document (`dep.` right after typing dot):
							//     resolve intact `import` headers directly without requiring
							//     the full file to type-check.
							if (!handled_dot && document->ast && !document->ast->imports.empty())
							{
								for (const ImportDecl& imp: document->ast->imports)
								{
									std::string imp_alias = imp.alias;
									if (imp_alias.empty())
									{
										const std::size_t d = imp.module_name.rfind('.');
										imp_alias = d == std::string::npos
										              ? imp.module_name
										              : imp.module_name.substr(d + 1);
									}
									if (imp_alias != recv_name)
										continue;
									Module header_only;
									header_only.name = document->ast->name;
									header_only.imports.push_back(imp);
									const auto open_texts = m_documents.OpenTextsByPath();
									const auto open_uris  = m_documents.OpenUrisByPath();
									std::unordered_map<std::string, ExternalTarget> tmp_mods;
									std::unordered_map<std::string, ExternalTarget> tmp_syms;
									auto loaded = LoadDocumentImports(
										header_only,
										document->path,
										m_options,
										m_workspace_roots,
										&open_texts,
										&open_uris,
										nullptr,
										&tmp_mods,
										&tmp_syms
									);
									for (const auto& iface: loaded)
									{
										if (!iface || !iface->module
										    || iface->module_name != imp.module_name)
											continue;
										for (const auto& decl: iface->module->declarations)
										{
											if (!decl)
												continue;
											if (decl->function && decl->function->is_pub)
												add_item(
													decl->function->name,
													3,
													RenderFunction(*decl->function)
												);
											else if (decl->structure && decl->structure->is_pub)
												add_item(
													decl->structure->name,
													22,
													"pub struct " + decl->structure->name
												);
											else if (decl->enumeration && decl->enumeration->is_pub)
												add_item(
													decl->enumeration->name,
													13,
													"pub enum " + decl->enumeration->name
												);
											else if (decl->tagged_union
											         && decl->tagged_union->is_pub)
												add_item(
													decl->tagged_union->name,
													22,
													"pub union " + decl->tagged_union->name
												);
											else if (decl->type_alias && decl->type_alias->is_pub)
												add_item(
													decl->type_alias->name,
													7,
													"pub type " + decl->type_alias->name
												);
											else if (decl->global && decl->global->is_pub)
												add_item(
													decl->global->name,
													21,
													"pub const " + RenderType(decl->global->type)
												);
										}
									}
									if (!items.empty())
										handled_dot = true;
									break;
								}
							}

							// 3. Local/parameter struct, array, or slice variable (`br.`).
							if (!handled_dot && document->symbols)
							{
								const auto resolved =
									document->symbols->ResolveAt(recv_start);
								if (resolved && resolved->symbol)
								{
									const std::string& exact_type = resolved->symbol->type_name;
									if (!exact_type.empty())
									{
										if (const auto sit =
										        document->semantics.structs.find(exact_type);
										    sit != document->semantics.structs.end())
										{
											for (const auto& f: sit->second.fields)
												add_item(
													f.name, 5, f.type.ToString() + " " + f.name
												);
											handled_dot = true;
										}
									}
									if (!handled_dot)
									{
										const std::string& type_text = resolved->symbol->detail;
										if (type_text.find("[]") != std::string::npos
										    || type_text.find('[') != std::string::npos)
										{
											add_item("len", 10, "usize len");
											handled_dot = true;
										}
									}
								}
							}
						}
					}
					else
					{
						// Leading shorthand `.` (e.g. `return .ok` or `Color c = .red`).
						for (const auto& [ename, esym]: document->semantics.enums)
							for (const auto& [cname, cval]: esym.cases)
								add_item(cname, 20, ename + "." + cname + " = " + std::to_string(cval));
						for (const auto& [uname, usym]: document->semantics.unions)
							for (const auto& v: usym.variants)
								add_item(v.name, 20, uname + "." + v.name);
						if (!items.empty())
							handled_dot = true;
					}
					if (handled_dot)
					{
						SendResult(
							id,
							{
								{"isIncomplete",                  false},
								{       "items", json::Array(std::move(items))},
							}
						);
						return;
					}
				}
			}
			if (document != nullptr && document->symbols)
			{
				const std::size_t offset = document->Offset(params.At("position"));
				for (const IndexedSymbol* symbol: document->symbols->VisibleSymbols(offset))
					add_item(symbol->name, symbol->kind == 12 ? 3 : 6, symbol->detail);
			}
			else if (document && document->ast)
			{
				const std::size_t offset = document->Offset(params.At("position"));
				if (const auto recovery = PrepareCompletionRecovery(document->text, *document->ast, offset))
				{
					// The normal parser's partial AST is borrowed only for this request.
					// Do not run type checking/proofs or publish navigation from this index.
					const SymbolIndex recovered(*document->ast, document->semantics, &*recovery);
					for (const IndexedSymbol* symbol : recovered.VisibleSymbols(offset))
						if (!symbol->name.empty() && symbol->name != "<error>")
							add_item(symbol->name, symbol->kind == 12 ? 3 : 6, symbol->detail);
				}
			}
			for (const HostedIODescriptor& function: kHostedIOFunctions)
				items.push_back({
					{        "label",          function.name},
					{         "kind",                      3},
					{       "detail",     function.signature},
					{"documentation", function.documentation}
				});
			for (const Builtin& builtin: kBuiltinTypes)
				add_item(
					std::string(builtin.name),
					builtin.completion_kind,
					std::string(builtin.signature)
				);
			for (const std::string_view keyword:
			     {"module",   "import",    "pub",      "must_use", "export",    "inline",
			      "extern",   "spec",      "lemma",    "forall",   "enum",      "struct",
			      "union",    "type",      "where",    "const",    "noalias",   "out",
			      "consume",  "defer",     "requires", "ensures",  "modifies",  "reads",
			      "decreases","invariant", "assert",   "old",      "if",        "else",
			      "while",    "for",       "in",       "return",   "break",     "continue",
			      "goto",     "wrapping",  "unsafe",   "match",    "lut",       "default",
			      "sizeof",   "alignof",   "true",     "false",    "null",
			      "target_feature",        "secret"})
				add_item(std::string(keyword), 14, "Rhenium keyword");
			SendResult(
				id,
				{
					{"isIncomplete", document && !document->symbols},
					{       "items", json::Array(std::move(items))}
            }
			);
		}

		void PublishDiagnostics(const Document& document)
		{
			json params = {
				{        "uri",                  document.uri},
				{"diagnostics", DocumentDiagnostics(document)},
			};
			if (document.version)
				params["version"] = *document.version;
			json msg = {
				{"jsonrpc",							 "2.0"},
				{ "method", "textDocument/publishDiagnostics"},
				{ "params",                 std::move(params)},
			};
			std::lock_guard<std::mutex> lock(m_state_mutex);
			Send(std::move(msg));
		}

		void SendResult(const json& id, json result)
		{
			if (id.IsNull())
				return;
			std::vector<json::Member> members;
			members.reserve(3);
			members.push_back({"jsonrpc", "2.0"});
			members.push_back({"id", id});
			members.push_back({"result", std::move(result)});
			Send(json::Object(std::move(members)));
		}

		void SendError(const json& id, int code, std::string message)
		{
			std::vector<json::Member> err_members;
			err_members.reserve(2);
			err_members.push_back({"code", code});
			err_members.push_back({"message", std::move(message)});
			std::vector<json::Member> members;
			members.reserve(3);
			members.push_back({"jsonrpc", "2.0"});
			members.push_back({"id", id});
			members.push_back({"error", json::Object(std::move(err_members))});
			Send(json::Object(std::move(members)));
		}

		void Send(json message)
		{
			std::lock_guard<std::mutex> lock(m_sink_mutex);
			m_sink(std::move(message));
		}

		DocumentStore                                                       m_documents;
		MessageSink                                                         m_sink;
		std::mutex                                                          m_sink_mutex;
		bool                                                                m_async_proving = false;
		LspOptions                                                          m_options;
		std::vector<std::string>                                            m_workspace_roots;
		bool                                                                m_initialized = false;
		bool                                                                m_client_supports_progress = false;
		std::atomic<std::uint64_t>                                          m_progress_seq{0};
		bool                                                                m_shutdown_received = false;
		bool                                                                m_exit_requested    = false;
		ProofCache                                                          m_vc_cache;
		mutable std::mutex                                                  m_state_mutex;
		std::unordered_map<std::string, std::uint64_t>                      m_uri_generations;
		std::unordered_map<std::string, std::shared_ptr<std::atomic<bool>>> m_uri_cancels;
		std::unordered_map<std::string, std::shared_ptr<FunctionProofCache>> m_fn_caches;
		std::unordered_set<std::string>                                     m_closed_uris;
		LspProofStats                                                       m_proof_stats;
		std::mutex                                                          m_queue_mutex;
		std::condition_variable                                             m_queue_cv;
		std::condition_variable                                             m_idle_cv;
		std::deque<ProofJob>                                                m_queue;
		bool                                                                m_stop_worker = false;
		bool                                                                m_worker_busy = false;
		SizedThread                                                         m_proof_worker;
	};

	enum class FrameStatus
	{
		Ok,
		End,
		Invalid,
		TooLarge,
	};

	FrameStatus ReadFrame(std::istream& input, std::string& payload)
	{
		std::string                line;
		std::optional<std::size_t> content_length;
		bool                       saw_header = false;
		while (std::getline(input, line))
		{
			if (!line.empty() && line.back() == '\r')
				line.pop_back();
			if (line.empty())
			{
				if (!saw_header)
					continue;
				break;
			}
			saw_header                  = true;
			const std::size_t separator = line.find(':');
			if (separator == std::string::npos)
				continue;
			if (LowerAscii(Trim(std::string_view(line).substr(0, separator))) != "content-length")
				continue;
			const std::string value = Trim(std::string_view(line).substr(separator + 1));
			if (value.empty()
			    || !std::all_of(
					value.begin(),
					value.end(),
					[](char character)
					{ return std::isdigit(static_cast<unsigned char>(character)) != 0; }
				))
				return FrameStatus::Invalid;
			try
			{
				const unsigned long long parsed = std::stoull(value);
				if (parsed > std::numeric_limits<std::size_t>::max())
					return FrameStatus::Invalid;
				content_length = static_cast<std::size_t>(parsed);
			}
			catch (...)
			{
				return FrameStatus::Invalid;
			}
		}
		if (!saw_header)
			return FrameStatus::End;
		if (!content_length)
			return FrameStatus::Invalid;
		if (*content_length > kMaxMessageBytes)
		{
			std::vector<char> discard(4096);
			std::size_t       remaining = *content_length;
			while (remaining > 0 && input)
			{
				const std::size_t chunk = std::min(remaining, discard.size());
				input.read(discard.data(), static_cast<std::streamsize>(chunk));
				remaining -= static_cast<std::size_t>(input.gcount());
				if (input.gcount() == 0)
					break;
			}
			return FrameStatus::TooLarge;
		}
		payload.assign(*content_length, '\0');
		input.read(payload.data(), static_cast<std::streamsize>(*content_length));
		return static_cast<std::size_t>(input.gcount()) == *content_length ? FrameStatus::Ok
		                                                                   : FrameStatus::End;
	}

	std::string SerializeFallbackForMessage(const json& message)
	{
		if (message.IsObject() && message.Contains("id"))
		{
			const json& id = message.At("id");
			if (id.IsInt64() || id.IsString())
			{
				try
				{
					return json{
						{"jsonrpc", "2.0"},
						{     "id",    id},
						{  "error",
						 {{"code", -32603}, {"message", "Internal serialization error"}}},
					}
					    .DumpReplaceInvalidUtf8();
				}
				catch (const JsonError&)
				{}
			}
		}
		return std::string(kFallbackInternalErrorJson.data(), kFallbackInternalErrorJson.size());
	}

	std::string SerializeBatchSafe(std::vector<json> messages)
	{
		if (messages.empty())
			return "[]";
		std::string out = "[";
		for (std::size_t i = 0; i < messages.size(); ++i)
		{
			if (i > 0)
				out.push_back(',');
			try
			{
				out += messages[i].DumpReplaceInvalidUtf8();
			}
			catch (const JsonError&)
			{
				out += SerializeFallbackForMessage(messages[i]);
			}
		}
		out.push_back(']');
		return out;
	}

	void WriteFrame(std::ostream& output, const json& message)
	{
		std::string payload;
		try
		{
			payload = message.DumpReplaceInvalidUtf8();
		}
		catch (const JsonError&)
		{
			payload = SerializeFallbackForMessage(message);
		}
		output << "Content-Length: " << payload.size() << "\r\n\r\n" << payload;
		output.flush();
	}
}  // namespace

struct Rhenium::LspSession::Impl
{
	std::mutex        emitted_mutex;
	std::thread::id   owner_thread = std::this_thread::get_id();
	std::vector<json> sync_emitted;
	std::vector<json> async_emitted;
	LspServer         server;

	explicit Impl(bool async_proving, LspOptions options)
		: server(
			  [this](json message)
			  {
				  std::lock_guard<std::mutex> lock(emitted_mutex);
				  if (std::this_thread::get_id() == owner_thread)
					  sync_emitted.push_back(std::move(message));
				  else
					  async_emitted.push_back(std::move(message));
			  },
			  async_proving,
			  std::move(options)
		  )
	{}
};

Rhenium::LspSession::LspSession(bool async_proving, LspOptions options)
	: m_impl(std::make_unique<Impl>(async_proving, std::move(options)))
{}

Rhenium::LspSession::~LspSession()                                          = default;
Rhenium::LspSession::LspSession(LspSession&&) noexcept                      = default;
Rhenium::LspSession& Rhenium::LspSession::operator=(LspSession&&) noexcept = default;

std::string Rhenium::LspSession::HandleMessage(std::string_view message_json)
{
	{
		std::lock_guard<std::mutex> lock(m_impl->emitted_mutex);
		m_impl->owner_thread = std::this_thread::get_id();
		m_impl->sync_emitted.clear();
	}
	m_impl->server.HandlePayload(message_json);
	// Transfer the owned messages once; serialization releases the whole tree on
	// return, instead of retaining a duplicate until the next request.
	std::vector<json> out;
	{
		std::lock_guard<std::mutex> lock(m_impl->emitted_mutex);
		out.swap(m_impl->sync_emitted);
	}
	return SerializeBatchSafe(std::move(out));
}

void Rhenium::LspSession::WaitForIdle() { m_impl->server.WaitForIdle(); }

std::string Rhenium::LspSession::DrainAsyncMessages()
{
	std::vector<json> drained;
	{
		std::lock_guard<std::mutex> lock(m_impl->emitted_mutex);
		drained.swap(m_impl->async_emitted);
	}
	return SerializeBatchSafe(std::move(drained));
}

Rhenium::LspProofStats Rhenium::LspSession::ProofStats() const
{
	return m_impl->server.ProofStats();
}

int Rhenium::RunLspServer(std::istream& input, std::ostream& output, LspOptions options)
{
	LspServer server(
		[&output](const json& message) { WriteFrame(output, message); },
		true,
		std::move(options)
	);
	while (!server.ShouldExit())
	{
		std::string payload;
		switch (ReadFrame(input, payload))
		{
			case FrameStatus::Ok: server.HandlePayload(payload); break;
			case FrameStatus::TooLarge: server.HandlePayload("{"); break;
			case FrameStatus::Invalid:
			case FrameStatus::End: return server.ShouldExit() ? server.ExitCode() : 0;
		}
	}
	return server.ExitCode();
}

int Rhenium::RunLspServer(LspOptions options)
{
	return RunLspServer(std::cin, std::cout, std::move(options));
}

std::string Rhenium::LspPathToUri(const std::string& path) { return PathToUri(path); }
