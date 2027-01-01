#include "Source.h"

#include <algorithm>
#include <fstream>
#include <iomanip>
#include <istream>
#include <iterator>
#include <locale>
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
				if (source[index] == '\n')
				{
					std::size_t end = index;
					if (end > begin && source[end - 1] == '\r')
						--end;
					lines.push_back(SourceLine{begin, end, number++});
					begin = index + 1;
				}
				else if (source[index] == '\r'
				         && (index + 1 >= source.size() || source[index + 1] != '\n'))
				{
					lines.push_back(SourceLine{begin, index, number++});
					begin = index + 1;
				}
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
	}  // namespace

	void AppendJsonString(std::ostream& out, std::string_view text)
	{
		static constexpr char hex[] = "0123456789abcdef";
		out << '"';
		for (std::size_t i = 0; i < text.size();)
		{
			const unsigned char ch = static_cast<unsigned char>(text[i]);
			switch (ch)
			{
				case '"': out << "\\\""; ++i; break;
				case '\\': out << "\\\\"; ++i; break;
				case '\b': out << "\\b"; ++i; break;
				case '\f': out << "\\f"; ++i; break;
				case '\n': out << "\\n"; ++i; break;
				case '\r': out << "\\r"; ++i; break;
				case '\t': out << "\\t"; ++i; break;
				default:
					if (ch < 0x20u)
					{
						out << "\\u00" << hex[ch >> 4] << hex[ch & 0x0fu];
						++i;
					}
					else if (ch < 0x80u)
					{
						out << static_cast<char>(ch);
						++i;
					}
					else
					{
						std::size_t len = 0;
						if ((ch & 0xE0u) == 0xC0u && ch >= 0xC2u)
							len = 2;
						else if ((ch & 0xF0u) == 0xE0u)
							len = 3;
						else if ((ch & 0xF8u) == 0xF0u && ch <= 0xF4u)
							len = 4;
						bool ok = len >= 2 && i + len <= text.size();
						if (ok)
						{
							for (std::size_t k = 1; k < len; ++k)
								if ((static_cast<unsigned char>(text[i + k]) & 0xC0u) != 0x80u)
									ok = false;
							if (ok && len == 3)
							{
								const unsigned char c1 = static_cast<unsigned char>(text[i + 1]);
								if ((ch == 0xE0u && c1 < 0xA0u)
								    || (ch == 0xEDu && c1 >= 0xA0u))
									ok = false;
							}
							else if (ok && len == 4)
							{
								const unsigned char c1 = static_cast<unsigned char>(text[i + 1]);
								if ((ch == 0xF0u && c1 < 0x90u)
								    || (ch == 0xF4u && c1 >= 0x90u))
									ok = false;
							}
						}
						if (ok)
						{
							out.write(text.data() + i, static_cast<std::streamsize>(len));
							i += len;
						}
						else
						{
							out << "\\u00" << hex[ch >> 4] << hex[ch & 0x0fu];
							++i;
						}
					}
					break;
			}
		}
		out << '"';
	}

	void AppendDiagnosticsJsonArray(
		std::ostream&                  out,
		const std::vector<Diagnostic>& diagnostics,
		const std::string&             file_name
	)
	{
		std::ostringstream local;
		local.imbue(std::locale::classic());
		local << '[';
		for (std::size_t i = 0; i < diagnostics.size(); ++i)
		{
			const Diagnostic& d = diagnostics[i];
			if (i != 0)
				local << ',';
			local << '{';
			local << "\"file\":";
			const std::string& diag_file = !d.file.empty()
			                                 ? d.file
			                                 : (file_name.empty() ? std::string("unknown_file")
			                                                      : file_name);
			AppendJsonString(local, diag_file);
			local << ",\"severity\":";
			AppendJsonString(local, DiagnosticSeverityName(d.severity));
			local << ",\"phase\":";
			AppendJsonString(local, DiagnosticPhaseName(d.phase));
			local << ",\"span\":{\"start\":{\"line\":" << std::max<std::uint32_t>(1, d.span.begin.line)
			      << ",\"column\":" << std::max<std::uint32_t>(1, d.span.begin.column)
			      << ",\"offset\":" << d.span.begin.offset
			      << "},\"end\":{\"line\":" << std::max<std::uint32_t>(1, d.span.end.line)
			      << ",\"column\":" << std::max<std::uint32_t>(1, d.span.end.column)
			      << ",\"offset\":" << d.span.end.offset << "}}";
			local << ",\"message\":";
			AppendJsonString(local, d.message);
			if (!d.detail.empty())
			{
				local << ",\"detail\":";
				AppendJsonString(local, d.detail);
			}
			if (!d.obligation.empty())
			{
				local << ",\"obligation\":";
				AppendJsonString(local, d.obligation);
			}
			if (!d.counterexample.empty())
			{
				local << ",\"counterexample\":{";
				for (std::size_t k = 0; k < d.counterexample.size(); ++k)
				{
					if (k != 0)
						local << ',';
					AppendJsonString(local, d.counterexample[k].first);
					local << ':';
					AppendJsonString(local, d.counterexample[k].second);
				}
				local << '}';
			}
			if (!d.suggestion.empty())
			{
				local << ",\"suggestion\":";
				AppendJsonString(local, d.suggestion);
			}
			local << '}';
		}
		local << ']';
		out << local.str();
	}

	std::string FormatDiagnosticsJson(
		const std::vector<Diagnostic>& diagnostics,
		const std::string&             file_name,
		std::string_view               source
	)
	{
		(void)source;
		std::ostringstream out;
		out.imbue(std::locale::classic());
		out << "{\"ok\":" << (HasErrors(diagnostics) ? "false" : "true") << ",\"diagnostics\":";
		AppendDiagnosticsJsonArray(out, diagnostics, file_name);
		out << '}';
		return out.str();
	}

	std::array<std::uint8_t, 32> Sha256(const std::uint8_t* data, std::size_t size)
	{
		static constexpr std::uint32_t kRound[64] = {
			0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u,
			0x923f82a4u, 0xab1c5ed5u, 0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
			0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u, 0xe49b69c1u, 0xefbe4786u,
			0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
			0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u,
			0x06ca6351u, 0x14292967u, 0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
			0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u, 0xa2bfe8a1u, 0xa81a664bu,
			0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
			0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au,
			0x5b9cca4fu, 0x682e6ff3u, 0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
			0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u,
		};
		auto rotr = [](std::uint32_t x, unsigned n) -> std::uint32_t
		{ return (x >> n) | (x << (32u - n)); };

		std::uint32_t h[8] = {
			0x6a09e667u,
			0xbb67ae85u,
			0x3c6ef372u,
			0xa54ff53au,
			0x510e527fu,
			0x9b05688cu,
			0x1f83d9abu,
			0x5be0cd19u,
		};

		auto process_block = [&](const std::uint8_t blk[64])
		{
			std::uint32_t w[64];
			for (unsigned i = 0; i < 16; ++i)
				w[i] = (static_cast<std::uint32_t>(blk[i * 4]) << 24u)
				     | (static_cast<std::uint32_t>(blk[i * 4 + 1]) << 16u)
				     | (static_cast<std::uint32_t>(blk[i * 4 + 2]) << 8u)
				     | static_cast<std::uint32_t>(blk[i * 4 + 3]);
			for (unsigned i = 16; i < 64; ++i)
			{
				const std::uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
				const std::uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
				w[i]                   = w[i - 16] + s0 + w[i - 7] + s1;
			}
			std::uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
			std::uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
			for (unsigned i = 0; i < 64; ++i)
			{
				const std::uint32_t S1    = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
				const std::uint32_t ch    = (e & f) ^ ((~e) & g);
				const std::uint32_t temp1 = hh + S1 + ch + kRound[i] + w[i];
				const std::uint32_t S0    = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
				const std::uint32_t maj   = (a & b) ^ (a & c) ^ (b & c);
				const std::uint32_t temp2 = S0 + maj;
				hh                        = g;
				g                         = f;
				f                         = e;
				e                         = d + temp1;
				d                         = c;
				c                         = b;
				b                         = a;
				a                         = temp1 + temp2;
			}
			h[0] += a;
			h[1] += b;
			h[2] += c;
			h[3] += d;
			h[4] += e;
			h[5] += f;
			h[6] += g;
			h[7] += hh;
		};

		std::size_t pos = 0;
		while (pos + 64 <= size)
		{
			process_block(data + pos);
			pos += 64;
		}
		std::uint8_t tail[128] = {};
		const std::size_t rem  = size - pos;
		for (std::size_t i = 0; i < rem; ++i)
			tail[i] = data[pos + i];
		tail[rem] = 0x80u;
		const std::size_t total_len = rem < 56 ? 64 : 128;
		const std::uint64_t bit_len = static_cast<std::uint64_t>(size) * 8u;
		for (unsigned i = 0; i < 8; ++i)
			tail[total_len - 1 - i] = static_cast<std::uint8_t>((bit_len >> (i * 8u)) & 0xffu);
		process_block(tail);
		if (total_len == 128)
			process_block(tail + 64);

		std::array<std::uint8_t, 32> out{};
		for (unsigned i = 0; i < 8; ++i)
		{
			out[i * 4]     = static_cast<std::uint8_t>((h[i] >> 24u) & 0xffu);
			out[i * 4 + 1] = static_cast<std::uint8_t>((h[i] >> 16u) & 0xffu);
			out[i * 4 + 2] = static_cast<std::uint8_t>((h[i] >> 8u) & 0xffu);
			out[i * 4 + 3] = static_cast<std::uint8_t>(h[i] & 0xffu);
		}
		return out;
	}

	std::uint64_t Sha256U64(const std::uint8_t* data, std::size_t size)
	{
		const auto digest = Sha256(data, size);
		std::uint64_t out = 0;
		for (unsigned i = 0; i < 8; ++i)
			out |= static_cast<std::uint64_t>(digest[i]) << (i * 8u);
		return out;
	}

	std::string Sha256Hex(const std::array<std::uint8_t, 32>& digest)
	{
		static constexpr char kHex[] = "0123456789abcdef";
		std::string           out;
		out.reserve(64);
		for (std::uint8_t b: digest)
		{
			out.push_back(kHex[(b >> 4u) & 0xfu]);
			out.push_back(kHex[b & 0xfu]);
		}
		return out;
	}
}  // namespace Rhenium
