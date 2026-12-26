#include "Source.h"

#include <algorithm>
#include <fstream>
#include <iomanip>
#include <istream>
#include <iterator>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr const char* kResetStyle           = "\033[0m";
		constexpr const char* kBoldStyle            = "\033[1m";
		constexpr std::size_t kTabWidth             = 4;
		constexpr std::size_t kMaximumRenderedLines = 4;

		struct SourceLine
		{
			std::size_t   begin  = 0;
			std::size_t   end    = 0;
			std::uint32_t number = 1;
		};

		struct ExpandedLine
		{
			std::string              text;
			std::vector<std::size_t> columns;
		};

		const char* SeverityStyle(DiagnosticSeverity severity)
		{
			switch (severity)
			{
				case DiagnosticSeverity::Note: return "\033[1;36m";
				case DiagnosticSeverity::Warning: return "\033[1;33m";
				case DiagnosticSeverity::Error: return "\033[1;31m";
			}
			return "\033[1;31m";
		}

		std::string PrintableLabel(std::string_view text)
		{
			std::string result;
			result.reserve(text.size());
			for (const unsigned char value: text)
			{
				if (value < 0x20 || value == 0x7f)
					result.push_back('?');
				else
					result.push_back(static_cast<char>(value));
			}
			return result;
		}

		bool HasSourceLocation(const Diagnostic& diagnostic)
		{
			if (diagnostic.phase == DiagnosticPhase::Driver)
				return false;
			if (diagnostic.phase != DiagnosticPhase::CodeGenerator)
				return true;
			const SourceSpan& span = diagnostic.span;
			return span.begin.offset != 0 || span.end.offset != 0 || span.begin.line != 1
			    || span.end.line != 1 || span.begin.column != 1 || span.end.column != 1;
		}

		void AppendHeader(
			std::ostringstream& output,
			const Diagnostic&   diagnostic,
			const std::string&  file_name,
			bool                use_color
		)
		{
			const std::string display_name =
				PrintableLabel(file_name.empty() ? "unknown_file" : file_name);
			if (use_color)
				output << kBoldStyle;
			output << display_name;
			if (HasSourceLocation(diagnostic))
				output << ':' << std::max<std::uint32_t>(1, diagnostic.span.begin.line) << ':'
					   << std::max<std::uint32_t>(1, diagnostic.span.begin.column);
			if (use_color)
				output << kResetStyle;
			output << ": ";
			if (use_color)
				output << SeverityStyle(diagnostic.severity);
			output << DiagnosticSeverityName(diagnostic.severity) << '['
				   << DiagnosticPhaseName(diagnostic.phase) << ']';
			if (use_color)
				output << kResetStyle;
			output << ": " << PrintableLabel(diagnostic.message);
		}

		void AppendDetail(
			std::ostringstream& output,
			std::string_view    detail,
			std::string         prefix,
			bool                use_color
		)
		{
			if (detail.empty())
				return;

			std::size_t begin = 0;
			bool        first = true;
			for (;;)
			{
				const std::size_t end = detail.find('\n', begin);
				output << '\n' << prefix;
				if (first)
				{
					if (use_color)
						output << "\033[1;36m";
					output << "note";
					if (use_color)
						output << kResetStyle;
					output << ": ";
				}
				else
					output << "      ";
				output << PrintableLabel(detail.substr(begin, end - begin));
				first = false;
				if (end == std::string_view::npos)
					break;
				begin = end + 1;
			}
		}

		std::vector<SourceLine> BuildLines(std::string_view source)
		{
			std::vector<SourceLine> lines;
			std::size_t             begin  = 0;
			std::uint32_t           number = 1;
			for (std::size_t index = 0; index < source.size(); ++index)
			{
				if (source[index] != '\n')
					continue;
				std::size_t end = index;
				if (end > begin && source[end - 1] == '\r')
					--end;
				lines.push_back(SourceLine{begin, end, number++});
				begin = index + 1;
			}
			std::size_t end = source.size();
			if (end > begin && source[end - 1] == '\r')
				--end;
			lines.push_back(SourceLine{begin, end, number});
			return lines;
		}

		std::size_t FindLine(const std::vector<SourceLine>& lines, std::size_t offset)
		{
			std::size_t low  = 0;
			std::size_t high = lines.size();
			while (low < high)
			{
				const std::size_t middle = low + (high - low) / 2;
				if (lines[middle].begin <= offset)
					low = middle + 1;
				else
					high = middle;
			}
			return low == 0 ? 0 : low - 1;
		}

		ExpandedLine ExpandLine(std::string_view line)
		{
			ExpandedLine result;
			result.columns.resize(line.size() + 1);
			for (std::size_t index = 0; index < line.size(); ++index)
			{
				result.columns[index]       = result.text.size();
				const unsigned char current = static_cast<unsigned char>(line[index]);
				if (current == '\t')
				{
					const std::size_t count = kTabWidth - (result.text.size() % kTabWidth);
					result.text.append(count, ' ');
				}
				else if (current < 0x20 || current == 0x7f)
				{
					constexpr char digits[]  = "0123456789abcdef";
					result.text             += "\\x";
					result.text.push_back(digits[current >> 4]);
					result.text.push_back(digits[current & 0x0f]);
				}
				else
					result.text.push_back(static_cast<char>(current));
			}
			result.columns[line.size()] = result.text.size();
			return result;
		}

		std::vector<std::optional<std::size_t>> RenderedLineIndexes(
			std::size_t first,
			std::size_t last
		)
		{
			std::vector<std::optional<std::size_t>> indexes;
			const std::size_t                       count = last - first + 1;
			if (count <= kMaximumRenderedLines)
			{
				for (std::size_t index = first; index <= last; ++index)
					indexes.push_back(index);
				return indexes;
			}
			indexes.push_back(first);
			indexes.push_back(first + 1);
			indexes.push_back(std::nullopt);
			indexes.push_back(last - 1);
			indexes.push_back(last);
			return indexes;
		}
	}  // namespace

	std::optional<std::string> ReadSource(std::istream& input)
	{
		std::string source{std::istreambuf_iterator<char>(input), std::istreambuf_iterator<char>()};
		if (!input.good() && !input.eof())
			return std::nullopt;
		return source;
	}

	std::optional<std::string> ReadSourceFile(const std::string& path)
	{
		std::ifstream input(path, std::ios::binary);
		if (!input)
			return std::nullopt;
		return ReadSource(input);
	}

	std::string FormatDiagnostic(const Diagnostic& diagnostic, const std::string& file_name)
	{
		std::ostringstream output;
		AppendHeader(output, diagnostic, file_name, false);
		AppendDetail(output, diagnostic.detail, "  ", false);
		return output.str();
	}

	std::string FormatDiagnostic(
		const Diagnostic&  diagnostic,
		const std::string& file_name,
		std::string_view   source,
		bool               use_color
	)
	{
		std::ostringstream output;
		AppendHeader(output, diagnostic, file_name, use_color);
		if (!HasSourceLocation(diagnostic))
		{
			AppendDetail(output, diagnostic.detail, "  ", use_color);
			return output.str();
		}

		const std::vector<SourceLine> lines = BuildLines(source);
		const std::size_t             source_begin =
			std::min<std::size_t>(diagnostic.span.begin.offset, source.size());
		const std::size_t source_end =
			std::clamp<std::size_t>(diagnostic.span.end.offset, source_begin, source.size());
		const std::size_t end_probe    = source_end > source_begin ? source_end - 1 : source_begin;
		const std::size_t first_line   = FindLine(lines, source_begin);
		const std::size_t last_line    = FindLine(lines, end_probe);
		const std::size_t gutter_width = std::to_string(lines[last_line].number).size();
		bool              first_highlight = true;

		for (const std::optional<std::size_t> rendered_index:
		     RenderedLineIndexes(first_line, last_line))
		{
			if (!rendered_index)
			{
				output << '\n' << ' ' << std::string(gutter_width, ' ') << " | ...";
				continue;
			}

			const std::size_t      index    = *rendered_index;
			const SourceLine&      line     = lines[index];
			const std::string_view raw_line = source.substr(line.begin, line.end - line.begin);
			const ExpandedLine     expanded = ExpandLine(raw_line);
			output << '\n'
				   << ' ' << std::setw(static_cast<int>(gutter_width)) << line.number << " | "
				   << expanded.text;

			const std::size_t raw_highlight_begin =
				index == first_line ? std::min(source_begin, line.end) : line.begin;
			const std::size_t raw_highlight_end =
				index == last_line ? std::min(source_end, line.end) : line.end;
			const std::size_t local_begin   = raw_highlight_begin - line.begin;
			const std::size_t local_end     = std::max(local_begin, raw_highlight_end - line.begin);
			const std::size_t display_begin = expanded.columns[local_begin];
			const std::size_t display_end   = expanded.columns[local_end];
			const std::size_t marker_length = std::max<std::size_t>(1, display_end - display_begin);
			std::string       marker(marker_length, '~');
			if (first_highlight)
			{
				marker.front()  = '^';
				first_highlight = false;
			}

			output << '\n'
				   << ' ' << std::string(gutter_width, ' ') << " | "
				   << std::string(display_begin, ' ');
			if (use_color)
				output << SeverityStyle(diagnostic.severity);
			output << marker;
			if (use_color)
				output << kResetStyle;
		}

		AppendDetail(
			output,
			diagnostic.detail,
			" " + std::string(gutter_width, ' ') + " = ",
			use_color
		);
		return output.str();
	}

	namespace
	{
		void AppendJsonString(std::ostringstream& out, std::string_view text)
		{
			out << '"';
			for (const unsigned char ch: text)
			{
				switch (ch)
				{
					case '"': out << "\\\""; break;
					case '\\': out << "\\\\"; break;
					case '\b': out << "\\b"; break;
					case '\f': out << "\\f"; break;
					case '\n': out << "\\n"; break;
					case '\r': out << "\\r"; break;
					case '\t': out << "\\t"; break;
					default:
						if (ch < 0x20)
						{
							static constexpr char hex[] = "0123456789abcdef";
							out << "\\u00" << hex[ch >> 4] << hex[ch & 0x0f];
						}
						else
							out << static_cast<char>(ch);
						break;
				}
			}
			out << '"';
		}
	}  // namespace

	std::string FormatDiagnosticsJson(
		const std::vector<Diagnostic>& diagnostics,
		const std::string&             file_name,
		std::string_view               source
	)
	{
		(void)source;
		std::ostringstream out;
		out << "{\"ok\":" << (HasErrors(diagnostics) ? "false" : "true") << ",\"diagnostics\":[";
		for (std::size_t i = 0; i < diagnostics.size(); ++i)
		{
			const Diagnostic& d = diagnostics[i];
			if (i != 0)
				out << ',';
			out << '{';
			out << "\"file\":";
			AppendJsonString(out, file_name.empty() ? "unknown_file" : file_name);
			out << ",\"severity\":";
			AppendJsonString(out, DiagnosticSeverityName(d.severity));
			out << ",\"phase\":";
			AppendJsonString(out, DiagnosticPhaseName(d.phase));
			out << ",\"span\":{\"start\":{\"line\":" << std::max<std::uint32_t>(1, d.span.begin.line)
			    << ",\"column\":" << std::max<std::uint32_t>(1, d.span.begin.column)
			    << ",\"offset\":" << d.span.begin.offset
			    << "},\"end\":{\"line\":" << std::max<std::uint32_t>(1, d.span.end.line)
			    << ",\"column\":" << std::max<std::uint32_t>(1, d.span.end.column)
			    << ",\"offset\":" << d.span.end.offset << "}}";
			out << ",\"message\":";
			AppendJsonString(out, d.message);
			if (!d.detail.empty())
			{
				out << ",\"detail\":";
				AppendJsonString(out, d.detail);
			}
			if (!d.obligation.empty())
			{
				out << ",\"obligation\":";
				AppendJsonString(out, d.obligation);
			}
			if (!d.counterexample.empty())
			{
				out << ",\"counterexample\":{";
				for (std::size_t k = 0; k < d.counterexample.size(); ++k)
				{
					if (k != 0)
						out << ',';
					AppendJsonString(out, d.counterexample[k].first);
					out << ':';
					AppendJsonString(out, d.counterexample[k].second);
				}
				out << '}';
			}
			if (!d.suggestion.empty())
			{
				out << ",\"suggestion\":";
				AppendJsonString(out, d.suggestion);
			}
			out << '}';
		}
		out << "]}";
		return out.str();
	}
}  // namespace Rhenium
