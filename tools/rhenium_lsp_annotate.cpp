// Zero-Python build-time static LSP hover annotator for `rhenium-doc`.
//
// Drives ONE persistent `rhenium-lsp` stdio child process across all Rhenium code
// blocks extracted in `doctests.jsonl` (plus any plain `rhenium`/`rhn` fenced blocks
// from `--docs-dir` when provided), queries `textDocument/hover` for identifier tokens,
// deduplicates hover payloads deterministically, and emits `annotations.jsonl`:
//
//   {"doc":"...","id":0,"kind":"card","sig":"..."}
//   ...
//   {"code":"...","id":"index#0","kind":"snippet","source":"index","spans":[[s,e,card_id],...]}
//
// All byte offsets are half-open UTF-8 byte ranges `[start, end)` aligned to lexical
// identifier token boundaries so `rhenium-doc` can verify exact source bytes and wrap
// tokens without altering `code.textContent`.

#include "Json.h"

#if defined(_WIN32)
#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <atomic>
#include <condition_variable>
#include <mutex>
#include <random>
#include <thread>
#else
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#endif

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using Clock  = std::chrono::steady_clock;

	constexpr std::size_t kMaxLspHeaderBytes = 64u * 1024u;
	constexpr std::size_t kMaxLspBodyBytes   = 16u * 1024u * 1024u;
	constexpr std::size_t kMaxStderrBytes    = 4096u;

	struct SnippetInput
	{
		std::string id;
		std::string source;
		std::string code;
	};

	struct HoverCard
	{
		std::uint32_t id = 0;
		std::string   sig;
		std::string   doc;
	};

	struct HoverSpan
	{
		std::uint32_t start   = 0;
		std::uint32_t end     = 0;
		std::uint32_t card_id = 0;
	};

	struct AnnotatedSnippet
	{
		std::string            id;
		std::string            source;
		std::string            code;
		std::vector<HoverSpan> spans;
	};

	std::string Trim(std::string_view s)
	{
		std::size_t a = 0;
		while (a < s.size() && (s[a] == ' ' || s[a] == '\t' || s[a] == '\r' || s[a] == '\n'))
			++a;
		std::size_t b = s.size();
		while (b > a
		       && (s[b - 1] == ' ' || s[b - 1] == '\t' || s[b - 1] == '\r' || s[b - 1] == '\n'))
			--b;
		return std::string(s.substr(a, b - a));
	}

	template <typename UInt>
	bool ParseStrictUnsigned(std::string_view sv, UInt& out) noexcept
	{
		if (sv.empty() || sv[0] < '0' || sv[0] > '9')
			return false;
		UInt       val = 0;
		const auto res = std::from_chars(sv.data(), sv.data() + sv.size(), val, 10);
		if (res.ec != std::errc{} || res.ptr != sv.data() + sv.size())
			return false;
		out = val;
		return true;
	}

	bool IsIdentStart(unsigned char c) noexcept
	{
		return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
	}

	bool IsIdentCont(unsigned char c) noexcept
	{
		return IsIdentStart(c) || (c >= '0' && c <= '9');
	}

	bool IsSkippedKeyword(std::string_view tok)
	{
		// Only skip hard language keywords that can never be ordinary identifier references.
		// Contextual names like `result`, `self`, and `stack_limit` are queried through LSP.
		static const std::unordered_set<std::string_view> kKeywords = {
			"module",   "import",    "as",       "pub",       "export",         "extern",
			"const",    "out",       "noalias",  "struct",    "union",          "enum",
			"type",     "where",     "consume",  "requires",  "ensures",        "invariant",
			"decreases","reads",     "modifies", "spec",      "lemma",          "forall",
			"assert",   "old",       "if",       "else",      "while",
			"for",      "in",        "match",    "return",    "break",          "continue",
			"goto",     "defer",     "wrapping", "unsafe",    "secret",         "inline",
			"target_feature",        "must_use", "lut",       "default",
			"sizeof",   "alignof",   "true",     "false",     "null",
		};
		return kKeywords.find(tok) != kKeywords.end();
	}

	struct TokenSpan
	{
		std::uint32_t start     = 0;
		std::uint32_t end       = 0;
		std::uint32_t line      = 0;
		std::uint32_t utf16_col = 0;
	};

	std::size_t ScanQuoted(std::string_view src, std::size_t start, char quote)
	{
		std::size_t p = start;
		while (p < src.size())
		{
			if (src[p] == '\\' && p + 2 <= src.size())
				p += 2;
			else if (src[p] == quote)
				return p + 1;
			else
				++p;
		}
		return p;
	}

	// Scan lexical identifier tokens in `src` (matching `rdoc.highlight` tokenization) and
	// compute each token's exact `(line, utf16_col)` for LSP hover queries.
	std::vector<TokenSpan> ScanCandidateTokens(std::string_view src)
	{
		std::vector<TokenSpan> out;
		std::size_t            pos       = 0;
		std::uint32_t          line      = 0;
		std::uint32_t          utf16_col = 0;

		auto advance_range = [&](std::size_t from, std::size_t to)
		{
			std::size_t i = from;
			while (i < to)
			{
				const unsigned char c = static_cast<unsigned char>(src[i]);
				if (c == '\r')
				{
					++line;
					utf16_col = 0;
					if (i + 1 < to && src[i + 1] == '\n')
						i += 2;
					else
						++i;
				}
				else if (c == '\n')
				{
					++line;
					utf16_col = 0;
					++i;
				}
				else if (c < 0x80u)
				{
					++utf16_col;
					++i;
				}
				else if ((c & 0xE0u) == 0xC0u)
				{
					++utf16_col;
					i += std::min<std::size_t>(2u, to - i);
				}
				else if ((c & 0xF0u) == 0xE0u)
				{
					++utf16_col;
					i += std::min<std::size_t>(3u, to - i);
				}
				else if ((c & 0xF8u) == 0xF0u)
				{
					utf16_col += 2u;  // UTF-16 surrogate pair
					i += std::min<std::size_t>(4u, to - i);
				}
				else
				{
					++utf16_col;
					++i;
				}
			}
		};

		while (pos < src.size())
		{
			const unsigned char c = static_cast<unsigned char>(src[pos]);
			// Line comment
			if (c == '/' && pos + 1 < src.size() && src[pos + 1] == '/')
			{
				std::size_t p = pos + 2;
				while (p < src.size() && src[p] != '\n' && src[p] != '\r')
					++p;
				advance_range(pos, p);
				pos = p;
				continue;
			}
			// Block comment
			if (c == '/' && pos + 1 < src.size() && src[pos + 1] == '*')
			{
				std::size_t p = pos + 2;
				while (p + 1 < src.size() && !(src[p] == '*' && src[p + 1] == '/'))
					++p;
				p = (p + 2 <= src.size()) ? (p + 2) : src.size();
				advance_range(pos, p);
				pos = p;
				continue;
			}
			// String / byte string / byte char
			if (c == '"')
			{
				const std::size_t p = ScanQuoted(src, pos + 1, '"');
				advance_range(pos, p);
				pos = p;
				continue;
			}
			if (c == 'b' && pos + 1 < src.size() && (src[pos + 1] == '"' || src[pos + 1] == '\''))
			{
				const std::size_t p = ScanQuoted(src, pos + 2, src[pos + 1]);
				advance_range(pos, p);
				pos = p;
				continue;
			}
			// Numeric literal
			if (c >= '0' && c <= '9')
			{
				const bool is_prefixed =
					c == '0' && pos + 1 < src.size()
					&& (src[pos + 1] == 'x' || src[pos + 1] == 'X' || src[pos + 1] == 'b'
				        || src[pos + 1] == 'B' || src[pos + 1] == 'o' || src[pos + 1] == 'O');
				std::size_t p = pos + 1;
				while (p < src.size())
				{
					const unsigned char ch = static_cast<unsigned char>(src[p]);
					if (!is_prefixed && (ch == 'e' || ch == 'E') && p + 2 <= src.size()
					    && (src[p + 1] == '+' || src[p + 1] == '-'))
					{
						p += 2;
					}
					else if (IsIdentCont(ch)
					         || (!is_prefixed && ch == '.' && p + 1 < src.size()
					             && src[p + 1] >= '0' && src[p + 1] <= '9'))
					{
						++p;
					}
					else
					{
						break;
					}
				}
				advance_range(pos, p);
				pos = p;
				continue;
			}
			// Identifier
			if (IsIdentStart(c))
			{
				std::size_t p = pos + 1;
				while (p < src.size() && IsIdentCont(static_cast<unsigned char>(src[p])))
					++p;
				const std::string_view tok = src.substr(pos, p - pos);
				if (!IsSkippedKeyword(tok) && p <= UINT32_MAX)
				{
					out.push_back(
						TokenSpan{
							static_cast<std::uint32_t>(pos),
							static_cast<std::uint32_t>(p),
							line,
							utf16_col,
						}
					);
				}
				advance_range(pos, p);
				pos = p;
				continue;
			}
			// CRLF pair must be stepped together so `\r\n` counts as 1 line break.
			if (c == '\r' && pos + 1 < src.size() && src[pos + 1] == '\n')
			{
				advance_range(pos, pos + 2);
				pos += 2;
				continue;
			}
			advance_range(pos, pos + 1);
			++pos;
		}
		return out;
	}

	// Split LSP Markdown hover payload into `(sig, doc)`:
	//   ```rhenium\n<sig>\n```\n\n<doc>
	void SplitHoverMarkdown(std::string_view md, std::string& out_sig, std::string& out_doc)
	{
		out_sig.clear();
		out_doc.clear();
		const std::string trimmed = Trim(md);
		if (trimmed.empty())
			return;
		constexpr std::string_view kFencePrefix = "```";
		if (trimmed.rfind(kFencePrefix, 0) == 0)
		{
			const std::size_t nl = trimmed.find('\n');
			if (nl != std::string::npos)
			{
				const std::size_t body_start = nl + 1;
				const std::size_t close_pos  = trimmed.find("\n```", body_start);
				if (close_pos != std::string::npos)
				{
					out_sig = Trim(std::string_view(trimmed).substr(body_start, close_pos - body_start));
					const std::size_t after_close = close_pos + 4;
					if (after_close < trimmed.size())
						out_doc = Trim(std::string_view(trimmed).substr(after_close));
					return;
				}
			}
		}
		out_doc = trimmed;
	}

#if defined(_WIN32)
	bool EndsWithCaseInsensitive(std::string_view s, std::string_view suf)
	{
		if (s.size() < suf.size())
			return false;
		const std::size_t off = s.size() - suf.size();
		for (std::size_t i = 0; i < suf.size(); ++i)
			if (std::tolower(static_cast<unsigned char>(s[off + i]))
			    != std::tolower(static_cast<unsigned char>(suf[i])))
				return false;
		return true;
	}

	bool Win32FileExists(const std::string& p)
	{
		const DWORD attr = GetFileAttributesA(p.c_str());
		return attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) == 0;
	}

	std::string ResolveWindowsExe(std::string_view exe)
	{
		if (exe.empty() || EndsWithCaseInsensitive(exe, ".bat")
		    || EndsWithCaseInsensitive(exe, ".cmd"))
			return {};
		if (exe.find_first_of("\\/") != std::string_view::npos)
		{
			auto try_full = [&](const std::string& p) -> std::string
			{
				char        full_buf[32768];
				const DWORD n = GetFullPathNameA(
					p.c_str(), static_cast<DWORD>(sizeof(full_buf)), full_buf, nullptr
				);
				if (n == 0 || n >= sizeof(full_buf))
					return {};
				std::string full(full_buf, n);
				if (EndsWithCaseInsensitive(full, ".bat") || EndsWithCaseInsensitive(full, ".cmd"))
					return {};
				return Win32FileExists(full) ? full : std::string{};
			};
			const std::string raw(exe);
			if (std::string r = try_full(raw); !r.empty())
				return r;
			if (!EndsWithCaseInsensitive(raw, ".exe"))
				if (std::string r = try_full(raw + ".exe"); !r.empty())
					return r;
			return {};
		}
		const char* path_env = std::getenv("PATH");
		if (!path_env || !*path_env)
			return {};
		std::string_view rem(path_env);
		while (!rem.empty())
		{
			const std::size_t sep = rem.find(';');
			std::string_view  d   = sep == std::string_view::npos ? rem : rem.substr(0, sep);
			while (d.size() >= 2 && d.front() == '"' && d.back() == '"')
			{
				d.remove_prefix(1);
				d.remove_suffix(1);
			}
			const bool is_abs =
				(d.size() >= 3 && std::isalpha(static_cast<unsigned char>(d[0])) && d[1] == ':'
				 && (d[2] == '\\' || d[2] == '/'))
				|| (d.size() >= 2 && (d[0] == '\\' || d[0] == '/')
				    && (d[1] == '\\' || d[1] == '/'));
			if (is_abs)
			{
				std::string base(d);
				if (base.back() != '\\' && base.back() != '/')
					base.push_back('\\');
				base.append(exe.data(), exe.size());
				if (EndsWithCaseInsensitive(exe, ".exe"))
				{
					if (Win32FileExists(base))
						return base;
				}
				else
				{
					if (Win32FileExists(base + ".exe"))
						return base + ".exe";
					if (Win32FileExists(base))
						return base;
				}
			}
			if (sep == std::string_view::npos)
				break;
			rem.remove_prefix(sep + 1);
		}
		return {};
	}

	std::string QuoteWindowsArg(std::string_view arg)
	{
		if (!arg.empty() && arg.find_first_of(" \t\n\v\"") == std::string_view::npos)
			return std::string(arg);
		std::string out;
		out.push_back('"');
		for (std::size_t i = 0; i < arg.size();)
		{
			std::size_t bs = 0;
			while (i < arg.size() && arg[i] == '\\')
			{
				++bs;
				++i;
			}
			if (i == arg.size())
			{
				out.append(bs * 2u, '\\');
				break;
			}
			if (arg[i] == '"')
			{
				out.append(bs * 2u + 1u, '\\');
				out.push_back('"');
				++i;
			}
			else
			{
				out.append(bs, '\\');
				out.push_back(arg[i]);
				++i;
			}
		}
		out.push_back('"');
		return out;
	}

	class LspClient
	{
	public:
		explicit LspClient(int timeout_sec) : m_timeout_sec(timeout_sec) {}

		~LspClient() { ShutdownAndClose(true); }

		bool Start(const std::string& lsp_bin, std::string& err)
		{
			const std::string resolved_exe = ResolveWindowsExe(lsp_bin);
			if (resolved_exe.empty())
			{
				err = "cannot execute `" + lsp_bin + "`: executable not found";
				return false;
			}

			SECURITY_ATTRIBUTES sa{};
			sa.nLength        = sizeof(sa);
			sa.bInheritHandle = TRUE;

			HANDLE in_r = nullptr, in_w = nullptr;
			HANDLE out_r = nullptr, out_w = nullptr;
			HANDLE err_r = nullptr, err_w = nullptr;
			auto close_all = [&]()
			{
				for (HANDLE h: {in_r, in_w, out_r, out_w, err_r, err_w})
					if (h) CloseHandle(h);
			};

			if (!CreatePipe(&in_r, &in_w, &sa, 0) || !CreatePipe(&out_r, &out_w, &sa, 0)
			    || !CreatePipe(&err_r, &err_w, &sa, 0))
			{
				err = "CreatePipe() failed: Win32 error " + std::to_string(GetLastError());
				close_all();
				return false;
			}
			SetHandleInformation(in_w, HANDLE_FLAG_INHERIT, 0);
			SetHandleInformation(out_r, HANDLE_FLAG_INHERIT, 0);
			SetHandleInformation(err_r, HANDLE_FLAG_INHERIT, 0);

			std::string       cmdline = QuoteWindowsArg(resolved_exe);
			std::vector<char> cmd_buf(cmdline.begin(), cmdline.end());
			cmd_buf.push_back('\0');

			HANDLE inherit_list[3]{in_r, out_w, err_w};
			STARTUPINFOEXA siex{};
			siex.StartupInfo.cb         = sizeof(siex);
			siex.StartupInfo.dwFlags    = STARTF_USESTDHANDLES;
			siex.StartupInfo.hStdInput  = in_r;
			siex.StartupInfo.hStdOutput = out_w;
			siex.StartupInfo.hStdError  = err_w;

			std::vector<char> attr_buf;
			bool              has_attr_list = false;
			SIZE_T            attr_size     = 0;
			InitializeProcThreadAttributeList(nullptr, 1, 0, &attr_size);
			if (attr_size > 0)
			{
				attr_buf.resize(attr_size);
				auto* attr_list = reinterpret_cast<LPPROC_THREAD_ATTRIBUTE_LIST>(attr_buf.data());
				if (InitializeProcThreadAttributeList(attr_list, 1, 0, &attr_size))
				{
					if (UpdateProcThreadAttribute(
					        attr_list, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, inherit_list,
					        sizeof(inherit_list), nullptr, nullptr
					    ))
					{
						siex.lpAttributeList = attr_list;
						has_attr_list        = true;
					}
					else
					{
						DeleteProcThreadAttributeList(attr_list);
					}
				}
			}

			PROCESS_INFORMATION pi{};
			const DWORD         create_flags =
				CREATE_SUSPENDED | CREATE_NO_WINDOW
				| (has_attr_list ? EXTENDED_STARTUPINFO_PRESENT : 0u);
			const BOOL ok = CreateProcessA(
				resolved_exe.c_str(), cmd_buf.data(), nullptr, nullptr, TRUE, create_flags, nullptr,
				nullptr, &siex.StartupInfo, &pi
			);
			const DWORD spawn_err = ok ? 0u : GetLastError();
			if (has_attr_list)
				DeleteProcThreadAttributeList(siex.lpAttributeList);
			CloseHandle(in_r);
			CloseHandle(out_w);
			CloseHandle(err_w);
			if (!ok)
			{
				CloseHandle(in_w);
				CloseHandle(out_r);
				CloseHandle(err_r);
				err = "CreateProcessA() failed: Win32 error " + std::to_string(spawn_err);
				return false;
			}

			m_job = CreateJobObjectA(nullptr, nullptr);
			if (m_job != nullptr)
			{
				JOBOBJECT_EXTENDED_LIMIT_INFORMATION jeli{};
				jeli.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
				if (!SetInformationJobObject(
				        m_job, JobObjectExtendedLimitInformation, &jeli, sizeof(jeli)
				    )
				    || !AssignProcessToJobObject(m_job, pi.hProcess))
				{
					CloseHandle(m_job);
					m_job = nullptr;
				}
			}
			ResumeThread(pi.hThread);
			CloseHandle(pi.hThread);

			m_proc  = pi.hProcess;
			m_to    = in_w;
			m_alive = true;

			// Dedicated reader threads continuously drain stdout and stderr so large
			// `Send()` frames can never deadlock against server diagnostics.
			m_out_thread = std::thread(
				[this, out_r]()
				{
					char  buf[8192];
					DWORD got = 0;
					while (ReadFile(out_r, buf, static_cast<DWORD>(sizeof(buf)), &got, nullptr)
					       && got > 0)
					{
						std::lock_guard<std::mutex> lk(m_io_mu);
						m_buf.append(buf, static_cast<std::size_t>(got));
						m_io_cv.notify_all();
					}
					CloseHandle(out_r);
					std::lock_guard<std::mutex> lk(m_io_mu);
					m_out_eof = true;
					m_io_cv.notify_all();
				}
			);
			m_err_thread = std::thread(
				[this, err_r]()
				{
					char  buf[1024];
					DWORD got = 0;
					while (ReadFile(err_r, buf, static_cast<DWORD>(sizeof(buf)), &got, nullptr)
					       && got > 0)
					{
						std::lock_guard<std::mutex> lk(m_io_mu);
						if (m_stderr_buf.size() < kMaxStderrBytes)
						{
							const std::size_t take = std::min<std::size_t>(
								static_cast<std::size_t>(got), kMaxStderrBytes - m_stderr_buf.size()
							);
							m_stderr_buf.append(buf, take);
						}
					}
					CloseHandle(err_r);
				}
			);
			return true;
		}

		bool Send(const Rhenium::JsonValue& msg, std::string& err)
		{
			const std::string body = msg.Dump();
			const std::string frame =
				"Content-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
			HANDLE self_thread = nullptr;
			(void)DuplicateHandle(
				GetCurrentProcess(), GetCurrentThread(), GetCurrentProcess(), &self_thread,
				THREAD_ALL_ACCESS, FALSE, 0
			);
			std::mutex              wd_mu;
			std::condition_variable wd_cv;
			bool                    wd_done      = false;
			bool                    wd_timed_out = false;
			const auto              deadline =
				Clock::now() + std::chrono::seconds(std::max(1, m_timeout_sec));
			std::thread watchdog(
				[&]()
				{
					std::unique_lock<std::mutex> lk(wd_mu);
					if (!wd_cv.wait_until(lk, deadline, [&]() { return wd_done; }))
					{
						wd_timed_out = true;
						if (self_thread != nullptr)
							(void)CancelSynchronousIo(self_thread);
					}
				}
			);

			bool        ok  = true;
			DWORD       werr = 0;
			std::size_t off = 0;
			while (off < frame.size())
			{
				const DWORD chunk = static_cast<DWORD>(
					std::min<std::size_t>(frame.size() - off, 65536u)
				);
				DWORD wrote = 0;
				if (!WriteFile(m_to, frame.data() + off, chunk, &wrote, nullptr) || wrote == 0)
				{
					werr = GetLastError();
					ok   = false;
					break;
				}
				off += static_cast<std::size_t>(wrote);
			}

			{
				std::lock_guard<std::mutex> lk(wd_mu);
				wd_done = true;
			}
			wd_cv.notify_all();
			watchdog.join();
			if (self_thread != nullptr)
				CloseHandle(self_thread);

			if (!ok)
			{
				m_transport_failed = true;
				err                = FormatFailure(
					wd_timed_out
						? "timed out writing to rhenium-lsp"
						: ("WriteFile() to rhenium-lsp failed: Win32 error "
						   + std::to_string(werr))
				);
				return false;
			}
			return true;
		}

		std::optional<Rhenium::JsonValue> RecvResponse(std::int64_t want_id, std::string& err)
		{
			const auto deadline = Clock::now() + std::chrono::seconds(m_timeout_sec);
			for (;;)
			{
				auto msg = ReadOneMessage(deadline, err);
				if (!msg)
				{
					m_transport_failed = true;
					err                = FormatFailure(err);
					return std::nullopt;
				}
				if (msg->IsObject() && msg->Contains("id") && (*msg)["id"].IsInteger()
				    && (*msg)["id"].AsInt64() == want_id)
				{
					return msg;
				}
			}
		}

		bool ShutdownAndClose(bool graceful)
		{
			if (!m_alive)
				return true;
			bool        clean_exit = true;
			std::string ignore;
			if (graceful && !m_transport_failed && m_to != nullptr)
			{
				const int saved_timeout = m_timeout_sec;
				m_timeout_sec           = std::min(m_timeout_sec, 3);
				Rhenium::JsonValue req  = {
					{"id", static_cast<std::int64_t>(999999)},
					{"jsonrpc", "2.0"},
					{"method", "shutdown"},
					{"params", nullptr},
				};
				if (Send(req, ignore))
					(void)RecvResponse(999999, ignore);
				Rhenium::JsonValue exit_msg = {
					{"jsonrpc", "2.0"},
					{"method", "exit"},
					{"params", nullptr},
				};
				(void)Send(exit_msg, ignore);
				m_timeout_sec = saved_timeout;
			}
			if (m_to != nullptr) { CloseHandle(m_to); m_to = nullptr; }
			if (m_proc != nullptr)
			{
				DWORD wait_rc = WAIT_TIMEOUT;
				if (graceful && !m_transport_failed)
					wait_rc = WaitForSingleObject(m_proc, 2000u);
				if (wait_rc != WAIT_OBJECT_0)
				{
					if (m_job != nullptr)
						TerminateJobObject(m_job, 1u);
					TerminateProcess(m_proc, 1u);
					WaitForSingleObject(m_proc, 2000u);
					clean_exit = false;
				}
				DWORD code = 1u;
				if (GetExitCodeProcess(m_proc, &code))
				{
					m_exit_status_known = true;
					m_exit_status       = static_cast<int>(code);
					if (code != 0u)
						clean_exit = false;
				}
				CloseHandle(m_proc);
				m_proc = nullptr;
			}
			if (m_job != nullptr) { CloseHandle(m_job); m_job = nullptr; }
			if (m_out_thread.joinable())
				m_out_thread.join();
			if (m_err_thread.joinable())
				m_err_thread.join();
			m_alive = false;
			return clean_exit;
		}

		std::string LastDiagnostics() const { return FormatChildState(); }

	private:
		std::string FormatChildState() const
		{
			std::ostringstream os;
			if (m_exit_status_known && m_exit_status != 0)
				os << " (child exited with code " << m_exit_status << ")";
			std::string stderr_copy;
			{
				std::lock_guard<std::mutex> lk(m_io_mu);
				stderr_copy = m_stderr_buf;
			}
			const std::string stderr_trimmed = Trim(stderr_copy);
			if (!stderr_trimmed.empty())
				os << " [stderr: " << stderr_trimmed << "]";
			return os.str();
		}

		std::string FormatFailure(const std::string& base) { return base + FormatChildState(); }

		bool FillBufferLocked(
			std::unique_lock<std::mutex>& lk,
			std::size_t                   min_bytes,
			Clock::time_point             deadline,
			std::string&                  err
		)
		{
			while (m_buf.size() < min_bytes)
			{
				if (m_out_eof)
				{
					err = "unexpected EOF from rhenium-lsp";
					return false;
				}
				if (!m_io_cv.wait_until(
				        lk, deadline, [&]() { return m_buf.size() >= min_bytes || m_out_eof; }
				    ))
				{
					err = "timed out waiting for response from rhenium-lsp";
					return false;
				}
			}
			return true;
		}

		std::optional<Rhenium::JsonValue> ReadOneMessage(Clock::time_point deadline, std::string& err)
		{
			std::unique_lock<std::mutex> lk(m_io_mu);
			std::size_t                  header_end = std::string::npos;
			while ((header_end = m_buf.find("\r\n\r\n")) == std::string::npos)
			{
				if (m_buf.size() > kMaxLspHeaderBytes)
				{
					err = "LSP header exceeded 64 KiB limit";
					return std::nullopt;
				}
				const std::size_t want = m_buf.size() + 1u;
				if (!FillBufferLocked(lk, want, deadline, err))
					return std::nullopt;
			}
			if (header_end > kMaxLspHeaderBytes)
			{
				err = "LSP header exceeded 64 KiB limit";
				return std::nullopt;
			}

			const std::string_view headers(m_buf.data(), header_end);
			std::size_t            content_length = 0;
			bool                   found_len      = false;
			std::size_t            hpos           = 0;
			while (hpos < headers.size())
			{
				const std::size_t      eol = headers.find("\r\n", hpos);
				const std::string_view line =
					(eol == std::string_view::npos) ? headers.substr(hpos) : headers.substr(hpos, eol - hpos);
				const std::size_t colon = line.find(':');
				if (colon != std::string_view::npos)
				{
					std::string key = Trim(line.substr(0, colon));
					for (char& ch: key)
						ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
					if (key == "content-length")
					{
						if (found_len)
						{
							err = "duplicate Content-Length header in LSP message";
							return std::nullopt;
						}
						const std::string val = Trim(line.substr(colon + 1));
						std::uint64_t     len = 0;
						if (!ParseStrictUnsigned(val, len) || len > kMaxLspBodyBytes)
						{
							err = "invalid or oversized Content-Length header `" + val + "`";
							return std::nullopt;
						}
						content_length = static_cast<std::size_t>(len);
						found_len      = true;
					}
				}
				if (eol == std::string_view::npos)
					break;
				hpos = eol + 2;
			}
			if (!found_len)
			{
				err = "LSP message missing Content-Length header";
				return std::nullopt;
			}

			const std::size_t body_start = header_end + 4;
			if (!FillBufferLocked(lk, body_start + content_length, deadline, err))
				return std::nullopt;
			const std::string body = m_buf.substr(body_start, content_length);
			m_buf.erase(0, body_start + content_length);
			lk.unlock();

			Rhenium::JsonParseResult diag;
			auto                     parsed = Rhenium::JsonValue::TryParse(body, &diag);
			if (!parsed)
			{
				err = "invalid JSON from rhenium-lsp: " + diag.error_message;
				return std::nullopt;
			}
			return parsed;
		}

		int                             m_timeout_sec       = 30;
		HANDLE                          m_proc              = nullptr;
		HANDLE                          m_job               = nullptr;
		HANDLE                          m_to                = nullptr;
		std::thread                     m_out_thread;
		std::thread                     m_err_thread;
		mutable std::mutex              m_io_mu;
		std::condition_variable         m_io_cv;
		bool                            m_out_eof           = false;
		bool                            m_alive             = false;
		bool                            m_transport_failed  = false;
		bool                            m_exit_status_known = false;
		int                             m_exit_status       = 0;
		std::string                     m_buf;
		std::string                     m_stderr_buf;
	};
#else
	bool SetFdFlags(int fd, int flags_to_add, bool is_fd_flag)
	{
		const int get_cmd = is_fd_flag ? F_GETFD : F_GETFL;
		const int set_cmd = is_fd_flag ? F_SETFD : F_SETFL;
		const int cur     = fcntl(fd, get_cmd, 0);
		if (cur < 0)
			return false;
		return fcntl(fd, set_cmd, cur | flags_to_add) == 0;
	}

	class LspClient
	{
	public:
		explicit LspClient(int timeout_sec) : m_timeout_sec(timeout_sec) {}

		~LspClient() { ShutdownAndClose(true); }

		bool Start(const std::string& lsp_bin, std::string& err)
		{
			int in_pipe[2]  = {-1, -1};
			int out_pipe[2] = {-1, -1};
			int err_pipe[2] = {-1, -1};
			auto close_all = [&]()
			{
				for (int fd: {in_pipe[0], in_pipe[1], out_pipe[0], out_pipe[1], err_pipe[0], err_pipe[1]})
					if (fd >= 0) close(fd);
			};

			if (pipe(in_pipe) != 0 || pipe(out_pipe) != 0 || pipe(err_pipe) != 0)
			{
				err = std::string("pipe() failed: ") + std::strerror(errno);
				close_all();
				return false;
			}
			for (int fd: {in_pipe[0], in_pipe[1], out_pipe[0], out_pipe[1], err_pipe[0], err_pipe[1]})
			{
				if (!SetFdFlags(fd, FD_CLOEXEC, true))
				{
					err = std::string("fcntl(FD_CLOEXEC) failed: ") + std::strerror(errno);
					close_all();
					return false;
				}
			}

			const pid_t pid = fork();
			if (pid < 0)
			{
				err = std::string("fork() failed: ") + std::strerror(errno);
				close_all();
				return false;
			}
			if (pid == 0)
			{
				if (dup2(in_pipe[0], STDIN_FILENO) < 0 || dup2(out_pipe[1], STDOUT_FILENO) < 0
				    || dup2(err_pipe[1], STDERR_FILENO) < 0)
					_exit(126);
				char* argv[2];
				argv[0] = const_cast<char*>(lsp_bin.c_str());
				argv[1] = nullptr;
				execvp(lsp_bin.c_str(), argv);
				_exit(127);
			}

			close(in_pipe[0]);
			close(out_pipe[1]);
			close(err_pipe[1]);
			m_pid   = pid;
			m_to    = in_pipe[1];
			m_from  = out_pipe[0];
			m_errfd = err_pipe[0];
			m_alive = true;

			if (!SetFdFlags(m_to, O_NONBLOCK, false) || !SetFdFlags(m_from, O_NONBLOCK, false)
			    || !SetFdFlags(m_errfd, O_NONBLOCK, false))
			{
				err = std::string("fcntl(O_NONBLOCK) failed: ") + std::strerror(errno);
				m_transport_failed = true;
				ShutdownAndClose(false);
				return false;
			}
			return true;
		}

		// Non-blocking send with poll() deadline while simultaneously draining child stdout/stderr
		// so large didOpen payloads can never deadlock against server diagnostics.
		bool Send(const Rhenium::JsonValue& msg, std::string& err)
		{
			const auto        deadline = Clock::now() + std::chrono::seconds(m_timeout_sec);
			const std::string body     = msg.Dump();
			const std::string frame =
				"Content-Length: " + std::to_string(body.size()) + "\r\n\r\n" + body;
			std::size_t off = 0;
			while (off < frame.size())
			{
				const auto now = Clock::now();
				if (now >= deadline)
				{
					m_transport_failed = true;
					err                = FormatFailure("timed out writing to rhenium-lsp");
					return false;
				}
				const auto rem_ms =
					std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();

				struct pollfd pfds[3];
				nfds_t        nfds    = 0;
				const int     idx_to  = static_cast<int>(nfds);
				pfds[nfds++]          = pollfd{m_to, POLLOUT, 0};
				int idx_from          = -1;
				if (m_from >= 0 && m_buf.size() < kMaxLspBodyBytes + kMaxLspHeaderBytes)
				{
					idx_from     = static_cast<int>(nfds);
					pfds[nfds++] = pollfd{m_from, POLLIN, 0};
				}
				int idx_err = -1;
				if (m_errfd >= 0)
				{
					idx_err      = static_cast<int>(nfds);
					pfds[nfds++] = pollfd{m_errfd, POLLIN, 0};
				}

				const int pr = poll(pfds, nfds, static_cast<int>(std::clamp<long long>(rem_ms, 1, 200)));
				if (pr < 0)
				{
					if (errno == EINTR)
						continue;
					m_transport_failed = true;
					err = FormatFailure(std::string("poll() during send failed: ") + std::strerror(errno));
					return false;
				}
				if (pr == 0)
					continue;

				if (idx_err >= 0 && (pfds[idx_err].revents & (POLLIN | POLLHUP | POLLERR)))
					DrainStderrNonBlocking();
				if (idx_from >= 0 && (pfds[idx_from].revents & POLLIN))
				{
					if (!ReadStdoutChunkNonBlocking(err))
					{
						m_transport_failed = true;
						err                = FormatFailure(err);
						return false;
					}
				}
				if (pfds[idx_to].revents & (POLLOUT | POLLERR | POLLHUP))
				{
					const ssize_t n = write(m_to, frame.data() + off, frame.size() - off);
					if (n > 0)
					{
						off += static_cast<std::size_t>(n);
					}
					else if (n < 0 && (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK))
					{
						continue;
					}
					else
					{
						m_transport_failed = true;
						err = FormatFailure(std::string("write() to rhenium-lsp failed: ") + std::strerror(errno));
						return false;
					}
				}
			}
			return true;
		}

		std::optional<Rhenium::JsonValue> RecvResponse(std::int64_t want_id, std::string& err)
		{
			const auto deadline = Clock::now() + std::chrono::seconds(m_timeout_sec);
			for (;;)
			{
				auto msg = ReadOneMessage(deadline, err);
				if (!msg)
				{
					m_transport_failed = true;
					err                = FormatFailure(err);
					return std::nullopt;
				}
				if (msg->IsObject() && msg->Contains("id") && (*msg)["id"].IsInteger()
				    && (*msg)["id"].AsInt64() == want_id)
				{
					return msg;
				}
				// Ignore interleaved server notifications (e.g., textDocument/publishDiagnostics).
			}
		}

		bool ShutdownAndClose(bool graceful)
		{
			if (!m_alive)
				return true;
			bool        clean_exit = true;
			std::string ignore;
			if (graceful && !m_transport_failed && m_to >= 0)
			{
				const int saved_timeout = m_timeout_sec;
				m_timeout_sec           = std::min(m_timeout_sec, 3);
				Rhenium::JsonValue req  = {
					{"id", static_cast<std::int64_t>(999999)},
					{"jsonrpc", "2.0"},
					{"method", "shutdown"},
					{"params", nullptr},
				};
				if (Send(req, ignore))
					(void)RecvResponse(999999, ignore);
				Rhenium::JsonValue exit_msg = {
					{"jsonrpc", "2.0"},
					{"method", "exit"},
					{"params", nullptr},
				};
				(void)Send(exit_msg, ignore);
				m_timeout_sec = saved_timeout;
			}
			if (m_to >= 0)
			{
				close(m_to);
				m_to = -1;
			}
			if (m_from >= 0)
			{
				close(m_from);
				m_from = -1;
			}
			DrainStderrNonBlocking();
			if (m_errfd >= 0)
			{
				close(m_errfd);
				m_errfd = -1;
			}
			if (m_pid > 0)
			{
				int  status = 0;
				bool reaped = false;
				if (graceful && !m_transport_failed)
				{
					const auto deadline = Clock::now() + std::chrono::seconds(2);
					while (Clock::now() < deadline)
					{
						const pid_t r = waitpid(m_pid, &status, WNOHANG);
						if (r == m_pid)
						{
							reaped = true;
							break;
						}
						if (r < 0 && errno != EINTR)
						{
							reaped = true;
							break;
						}
						usleep(5000);
					}
				}
				if (!reaped)
				{
					(void)kill(m_pid, SIGKILL);
					for (;;)
					{
						const pid_t r = waitpid(m_pid, &status, 0);
						if (r == m_pid || (r < 0 && errno != EINTR))
							break;
					}
					clean_exit = false;
				}
				else if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
				{
					clean_exit = false;
				}
				m_exit_status_known = true;
				m_exit_status       = status;
				m_pid               = -1;
			}
			m_alive = false;
			return clean_exit;
		}

		std::string LastDiagnostics() const
		{
			return FormatChildState();
		}

	private:
		void DrainStderrNonBlocking()
		{
			if (m_errfd < 0)
				return;
			char buf[1024];
			for (;;)
			{
				const ssize_t n = read(m_errfd, buf, sizeof(buf));
				if (n > 0)
				{
					if (m_stderr_buf.size() < kMaxStderrBytes)
					{
						const std::size_t take =
							std::min<std::size_t>(static_cast<std::size_t>(n), kMaxStderrBytes - m_stderr_buf.size());
						m_stderr_buf.append(buf, take);
					}
					continue;
				}
				if (n == 0)
				{
					close(m_errfd);
					m_errfd = -1;
				}
				break;
			}
		}

		std::string FormatChildState() const
		{
			std::ostringstream os;
			if (m_pid > 0)
			{
				int         st = 0;
				const pid_t r  = waitpid(m_pid, &st, WNOHANG);
				if (r == m_pid)
				{
					if (WIFEXITED(st))
						os << " (child exited with code " << WEXITSTATUS(st) << ")";
					else if (WIFSIGNALED(st))
						os << " (child killed by signal " << WTERMSIG(st) << ")";
				}
			}
			else if (m_exit_status_known)
			{
				if (WIFEXITED(m_exit_status) && WEXITSTATUS(m_exit_status) != 0)
					os << " (child exited with code " << WEXITSTATUS(m_exit_status) << ")";
				else if (WIFSIGNALED(m_exit_status))
					os << " (child killed by signal " << WTERMSIG(m_exit_status) << ")";
			}
			const std::string stderr_trimmed = Trim(m_stderr_buf);
			if (!stderr_trimmed.empty())
				os << " [stderr: " << stderr_trimmed << "]";
			return os.str();
		}

		std::string FormatFailure(const std::string& base)
		{
			DrainStderrNonBlocking();
			return base + FormatChildState();
		}

		bool ReadStdoutChunkNonBlocking(std::string& err)
		{
			char          buf[8192];
			const ssize_t n = read(m_from, buf, sizeof(buf));
			if (n > 0)
			{
				m_buf.append(buf, static_cast<std::size_t>(n));
				return true;
			}
			if (n == 0)
			{
				err = "unexpected EOF from rhenium-lsp";
				return false;
			}
			if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)
				return true;
			err = std::string("read() failed: ") + std::strerror(errno);
			return false;
		}

		bool FillBuffer(Clock::time_point deadline, std::string& err)
		{
			const std::size_t before = m_buf.size();
			while (m_buf.size() == before)
			{
				const auto now = Clock::now();
				if (now >= deadline)
				{
					err = "timed out waiting for response from rhenium-lsp";
					return false;
				}
				const auto rem_ms =
					std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
				struct pollfd pfds[2];
				nfds_t        nfds = 0;
				pfds[nfds++]       = pollfd{m_from, POLLIN, 0};
				int idx_err        = -1;
				if (m_errfd >= 0)
				{
					idx_err      = static_cast<int>(nfds);
					pfds[nfds++] = pollfd{m_errfd, POLLIN, 0};
				}
				const int pr = poll(pfds, nfds, static_cast<int>(std::clamp<long long>(rem_ms, 1, 200)));
				if (pr < 0)
				{
					if (errno == EINTR)
						continue;
					err = std::string("poll() failed: ") + std::strerror(errno);
					return false;
				}
				if (pr == 0)
					continue;
				if (idx_err >= 0 && (pfds[idx_err].revents & (POLLIN | POLLHUP | POLLERR)))
					DrainStderrNonBlocking();
				if (pfds[0].revents & (POLLIN | POLLHUP | POLLERR))
				{
					if (!ReadStdoutChunkNonBlocking(err))
						return false;
				}
			}
			return true;
		}

		std::optional<Rhenium::JsonValue> ReadOneMessage(Clock::time_point deadline, std::string& err)
		{
			std::size_t header_end = std::string::npos;
			while ((header_end = m_buf.find("\r\n\r\n")) == std::string::npos)
			{
				if (m_buf.size() > kMaxLspHeaderBytes)
				{
					err = "LSP header exceeded 64 KiB limit";
					return std::nullopt;
				}
				if (!FillBuffer(deadline, err))
					return std::nullopt;
			}
			if (header_end > kMaxLspHeaderBytes)
			{
				err = "LSP header exceeded 64 KiB limit";
				return std::nullopt;
			}

			const std::string_view headers(m_buf.data(), header_end);
			std::size_t            content_length = 0;
			bool                   found_len      = false;
			std::size_t            hpos           = 0;
			while (hpos < headers.size())
			{
				const std::size_t      eol = headers.find("\r\n", hpos);
				const std::string_view line =
					(eol == std::string_view::npos) ? headers.substr(hpos) : headers.substr(hpos, eol - hpos);
				const std::size_t colon = line.find(':');
				if (colon != std::string_view::npos)
				{
					std::string key = Trim(line.substr(0, colon));
					for (char& ch: key)
						ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
					if (key == "content-length")
					{
						if (found_len)
						{
							err = "duplicate Content-Length header in LSP message";
							return std::nullopt;
						}
						const std::string val = Trim(line.substr(colon + 1));
						std::uint64_t     len = 0;
						if (!ParseStrictUnsigned(val, len) || len > kMaxLspBodyBytes)
						{
							err = "invalid or oversized Content-Length header `" + val + "`";
							return std::nullopt;
						}
						content_length = static_cast<std::size_t>(len);
						found_len      = true;
					}
				}
				if (eol == std::string_view::npos)
					break;
				hpos = eol + 2;
			}
			if (!found_len)
			{
				err = "LSP message missing Content-Length header";
				return std::nullopt;
			}

			const std::size_t body_start = header_end + 4;
			while (m_buf.size() - body_start < content_length)
			{
				if (!FillBuffer(deadline, err))
					return std::nullopt;
			}
			const std::string_view   body(m_buf.data() + body_start, content_length);
			Rhenium::JsonParseResult diag;
			auto                     parsed = Rhenium::JsonValue::TryParse(body, &diag);
			m_buf.erase(0, body_start + content_length);
			if (!parsed)
			{
				err = "invalid JSON from rhenium-lsp: " + diag.error_message;
				return std::nullopt;
			}
			return parsed;
		}

		int         m_timeout_sec       = 30;
		pid_t       m_pid               = -1;
		int         m_to                = -1;
		int         m_from              = -1;
		int         m_errfd             = -1;
		bool        m_alive             = false;
		bool        m_transport_failed  = false;
		bool        m_exit_status_known = false;
		int         m_exit_status       = 0;
		std::string m_buf;
		std::string m_stderr_buf;
	};
#endif

	// Also scan plain ```rhenium / ```rhn fences from Markdown pages listed in `site.manifest`
	// so non-doctest illustrative snippets (e.g. multi-module imports) also get hover cards.
	void AppendPlainMarkdownFences(
		const fs::path&                                docs_dir,
		std::vector<SnippetInput>&                     snippets,
		std::set<std::pair<std::string, std::string>>& seen
	)
	{
		std::ifstream man(docs_dir / "site.manifest", std::ios::binary);
		if (!man)
			return;
		std::string line;
		while (std::getline(man, line))
		{
			if (!line.empty() && line.back() == '\r')
				line.pop_back();
			if (line.empty() || line[0] == '#')
				continue;
			std::vector<std::string> fields;
			std::size_t              p = 0;
			while (p <= line.size())
			{
				const std::size_t tab = line.find('\t', p);
				if (tab == std::string::npos)
				{
					fields.push_back(line.substr(p));
					break;
				}
				fields.push_back(line.substr(p, tab - p));
				p = tab + 1;
			}
			if (fields.size() < 5 || fields[4] != "md")
				continue;
			const std::string& slug = fields[1];
			const fs::path     md_p = docs_dir / fields[3];
			std::ifstream      in(md_p, std::ios::binary);
			if (!in)
				continue;
			std::ostringstream ss;
			ss << in.rdbuf();
			const std::string text = ss.str();

			std::size_t pos      = 0;
			std::size_t block_no = 0;
			while (pos < text.size())
			{
				const std::size_t eol = text.find('\n', pos);
				const std::size_t end = (eol == std::string::npos) ? text.size() : eol;
				std::string_view  ln(text.data() + pos, end - pos);
				if (!ln.empty() && ln.back() == '\r')
					ln.remove_suffix(1);
				const std::size_t next_p = (eol == std::string::npos) ? text.size() : (eol + 1);
				const std::string t      = Trim(ln);
				if (t.rfind("```", 0) == 0)
				{
					std::size_t ticks = 3;
					while (ticks < t.size() && t[ticks] == '`')
						++ticks;
					const std::string info = Trim(std::string_view(t).substr(ticks));
					const std::size_t sp   = info.find_first_of(" \t");
					const std::string lang = (sp == std::string::npos) ? info : info.substr(0, sp);

					const std::size_t body_start = next_p;
					std::size_t       scan       = body_start;
					std::size_t       body_end   = text.size();
					pos                          = text.size();  // guarantee termination on unclosed fence at EOF
					while (scan < text.size())
					{
						const std::size_t ceol = text.find('\n', scan);
						const std::size_t cend = (ceol == std::string::npos) ? text.size() : ceol;
						const std::string cln  = Trim(std::string_view(text.data() + scan, cend - scan));
						if (cln.size() >= ticks && cln.find_first_not_of('`') == std::string::npos)
						{
							body_end = scan;
							pos      = (ceol == std::string::npos) ? text.size() : (ceol + 1);
							break;
						}
						scan = (ceol == std::string::npos) ? text.size() : (ceol + 1);
					}
					if (lang == "rhenium" || lang == "rhn")
					{
						std::string code = text.substr(body_start, body_end - body_start);
						auto        key  = std::make_pair(slug, code);
						if (seen.insert(key).second)
						{
							snippets.push_back(
								SnippetInput{
									slug + "#plain" + std::to_string(block_no),
									slug,
									std::move(code),
								}
							);
						}
						++block_no;
					}
					continue;
				}
				pos = next_p;
			}
		}
	}

#if !defined(_WIN32)
	bool WriteAllFd(int fd, std::string_view data, std::string& err)
	{
		std::size_t off = 0;
		while (off < data.size())
		{
			const ssize_t n = write(fd, data.data() + off, data.size() - off);
			if (n > 0)
			{
				off += static_cast<std::size_t>(n);
			}
			else if (n < 0 && errno == EINTR)
			{
				continue;
			}
			else
			{
				err = std::string("write() failed: ") + std::strerror(errno);
				return false;
			}
		}
		return true;
	}
#endif

	bool WriteAtomicFile(const fs::path& final_out, const std::string& payload, std::string& err)
	{
		const fs::path parent = final_out.has_parent_path() ? final_out.parent_path() : fs::path(".");
		std::error_code ec;
		fs::create_directories(parent, ec);
		if (ec)
		{
			err = "cannot create directory `" + parent.string() + "`: " + ec.message();
			return false;
		}
#if defined(_WIN32)
		const DWORD     pid = GetCurrentProcessId();
		std::mt19937_64 rng(
			static_cast<std::uint64_t>(Clock::now().time_since_epoch().count())
			^ (static_cast<std::uint64_t>(pid) << 32u)
		);
		HANDLE      h = INVALID_HANDLE_VALUE;
		std::string tmp_str;
		DWORD       last_err = 0;
		for (int attempt = 0; attempt < 256; ++attempt)
		{
			tmp_str = (parent
			           / (final_out.filename().string() + ".tmp." + std::to_string(pid) + "."
			              + std::to_string(rng())))
			              .string();
			h = CreateFileA(
				tmp_str.c_str(), GENERIC_WRITE, 0, nullptr, CREATE_NEW, FILE_ATTRIBUTE_NORMAL,
				nullptr
			);
			if (h != INVALID_HANDLE_VALUE)
				break;
			last_err = GetLastError();
			if (last_err != ERROR_FILE_EXISTS)
				break;
		}
		if (h == INVALID_HANDLE_VALUE)
		{
			err = "CreateFileA() failed: Win32 error " + std::to_string(last_err);
			return false;
		}
		bool        ok  = true;
		std::size_t off = 0;
		while (off < payload.size())
		{
			const DWORD chunk = static_cast<DWORD>(
				std::min<std::size_t>(payload.size() - off, 0x7fff0000u)
			);
			DWORD wrote = 0;
			if (!WriteFile(h, payload.data() + off, chunk, &wrote, nullptr) || wrote == 0)
			{
				err = "WriteFile() failed: Win32 error " + std::to_string(GetLastError());
				ok  = false;
				break;
			}
			off += static_cast<std::size_t>(wrote);
		}
		if (!CloseHandle(h))
		{
			if (ok)
				err = "CloseHandle() failed: Win32 error " + std::to_string(GetLastError());
			ok = false;
		}
		if (!ok)
		{
			DeleteFileA(tmp_str.c_str());
			return false;
		}
		bool  moved  = false;
		DWORD mv_err = 0;
		for (int retry = 0; retry < 20; ++retry)
		{
			if (MoveFileExA(tmp_str.c_str(), final_out.string().c_str(), MOVEFILE_REPLACE_EXISTING))
			{
				moved = true;
				break;
			}
			mv_err = GetLastError();
			if (mv_err != ERROR_SHARING_VIOLATION && mv_err != ERROR_ACCESS_DENIED)
				break;
			Sleep(50u);
		}
		if (!moved)
		{
			DeleteFileA(tmp_str.c_str());
			err = "MoveFileExA `" + tmp_str + "` -> `" + final_out.string()
			    + "` failed: Win32 error " + std::to_string(mv_err);
			return false;
		}
		return true;
#else
		std::string       tmpl = (parent / (final_out.filename().string() + ".tmp.XXXXXX")).string();
		std::vector<char> buf(tmpl.begin(), tmpl.end());
		buf.push_back('\0');
		const int fd = mkstemp(buf.data());
		if (fd < 0)
		{
			err = std::string("mkstemp() failed: ") + std::strerror(errno);
			return false;
		}
		const fs::path tmp_path(buf.data());
		bool           ok = WriteAllFd(fd, payload, err);
		if (close(fd) != 0)
		{
			if (ok)
				err = std::string("close() failed: ") + std::strerror(errno);
			ok = false;
		}
		if (!ok)
		{
			(void)unlink(tmp_path.c_str());
			return false;
		}
		fs::rename(tmp_path, final_out, ec);
		if (ec)
		{
			(void)unlink(tmp_path.c_str());
			err = "rename `" + tmp_path.string() + "` -> `" + final_out.string() + "` failed: " + ec.message();
			return false;
		}
		return true;
#endif
	}

	void PrintUsage()
	{
		std::cerr << "Usage: rhenium-lsp-annotate --lsp PATH --doctests JSONL --out PATH "
		             "[--docs-dir DIR] [--timeout SEC]\n";
	}
}  // namespace

int main(int argc, char** argv)
{
#if defined(_WIN32)
	(void)SetDllDirectoryA("");
#else
	signal(SIGPIPE, SIG_IGN);
#endif

	std::string lsp_path;
	std::string doctests_path;
	std::string out_path;
	std::string docs_dir;
	int         timeout_sec = 30;

	for (int i = 1; i < argc; ++i)
	{
		const std::string_view arg(argv[i]);
		auto consume_value = [&](std::string_view prefix, std::string& dst) -> bool
		{
			if (arg == prefix && i + 1 < argc)
			{
				dst = argv[++i];
				return true;
			}
			if (arg.size() > prefix.size() + 1 && arg.rfind(prefix, 0) == 0
			    && arg[prefix.size()] == '=')
			{
				dst = std::string(arg.substr(prefix.size() + 1));
				return true;
			}
			return false;
		};
		std::string num_str;
		if (arg == "-h" || arg == "--help")
		{
			PrintUsage();
			return 0;
		}
		else if (consume_value("--lsp", lsp_path))
		{
		}
		else if (consume_value("--doctests", doctests_path))
		{
		}
		else if (consume_value("--out", out_path))
		{
		}
		else if (consume_value("--docs-dir", docs_dir))
		{
		}
		else if (consume_value("--timeout", num_str))
		{
			std::uint32_t parsed = 0;
			if (!ParseStrictUnsigned(num_str, parsed) || parsed == 0 || parsed > 3600u)
			{
				std::cerr << "ERROR: invalid --timeout `" << num_str << "` (expected 1..3600)\n";
				return 2;
			}
			timeout_sec = static_cast<int>(parsed);
		}
		else
		{
			std::cerr << "ERROR: unknown argument `" << arg << "`\n";
			PrintUsage();
			return 2;
		}
	}

	if (lsp_path.empty() || doctests_path.empty() || out_path.empty())
	{
		std::cerr << "ERROR: --lsp, --doctests, and --out are required\n";
		PrintUsage();
		return 2;
	}

	const auto t_start = Clock::now();

	std::ifstream in(doctests_path, std::ios::binary);
	if (!in)
	{
		std::cerr << "ERROR: cannot open doctests file `" << doctests_path << "`\n";
		return 2;
	}

	std::vector<SnippetInput>                     snippets;
	std::set<std::pair<std::string, std::string>> seen;
	std::string                                   raw_line;
	std::size_t                                   lineno = 0;
	while (std::getline(in, raw_line))
	{
		++lineno;
		const std::string line = Trim(raw_line);
		if (line.empty())
			continue;
		Rhenium::JsonParseResult diag;
		const auto               parsed = Rhenium::JsonValue::TryParse(line, &diag);
		if (!parsed || !parsed->IsObject())
		{
			std::cerr << "ERROR: invalid JSON on " << doctests_path << ":" << lineno << "\n";
			return 2;
		}
		const auto& obj = *parsed;
		if (!obj.Contains("code") || !obj["code"].IsString())
			continue;
		std::string id     = obj.Contains("id") && obj["id"].IsString() ? obj["id"].AsString() : ("#" + std::to_string(lineno));
		std::string source = obj.Contains("source") && obj["source"].IsString() ? obj["source"].AsString() : "";
		std::string code   = obj["code"].AsString();
		auto        key    = std::make_pair(source, code);
		if (seen.insert(key).second)
			snippets.push_back(SnippetInput{std::move(id), std::move(source), std::move(code)});
	}

	if (!docs_dir.empty())
		AppendPlainMarkdownFences(fs::path(docs_dir), snippets, seen);

	LspClient   client(timeout_sec);
	std::string err;
	if (!client.Start(lsp_path, err))
	{
		std::cerr << "ERROR: failed to launch `" << lsp_path << "`: " << err << "\n";
		return 1;
	}

	std::int64_t next_id = 1;
	{
		Rhenium::JsonValue init_req = {
			{"id", next_id},
			{"jsonrpc", "2.0"},
			{"method", "initialize"},
			{"params",
		     Rhenium::JsonValue{
				 {"capabilities", Rhenium::JsonValue::Object()},
				 {"processId", nullptr},
				 {"rootUri", nullptr},
			 }},
		};
		if (!client.Send(init_req, err))
		{
			std::cerr << "ERROR: LSP initialize send failed: " << err << "\n";
			return 1;
		}
		auto init_resp = client.RecvResponse(next_id, err);
		if (!init_resp)
		{
			std::cerr << "ERROR: LSP initialize failed: " << err << "\n";
			return 1;
		}
		if (init_resp->Contains("error") && !(*init_resp)["error"].IsNull())
		{
			std::cerr << "ERROR: LSP initialize returned error: " << (*init_resp)["error"].Dump() << "\n";
			return 1;
		}
		++next_id;
		Rhenium::JsonValue inited = {
			{"jsonrpc", "2.0"},
			{"method", "initialized"},
			{"params", Rhenium::JsonValue::Object()},
		};
		if (!client.Send(inited, err))
		{
			std::cerr << "ERROR: LSP initialized failed: " << err << "\n";
			return 1;
		}
	}

	std::vector<HoverCard>                                       cards;
	std::map<std::pair<std::string, std::string>, std::uint32_t> card_index;
	std::vector<AnnotatedSnippet>                                annotated;
	std::size_t                                                  total_spans = 0;

	for (std::size_t si = 0; si < snippets.size(); ++si)
	{
		const SnippetInput& snip = snippets[si];
		const std::string   uri  = "file:///virtual/doc_" + std::to_string(si) + ".rhn";

		Rhenium::JsonValue open_msg = {
			{"jsonrpc", "2.0"},
			{"method", "textDocument/didOpen"},
			{"params",
		     Rhenium::JsonValue{
				 {"textDocument",
		          Rhenium::JsonValue{
					  {"languageId", "rhenium"},
					  {"text", snip.code},
					  {"uri", uri},
					  {"version", static_cast<std::int64_t>(1)},
				  }},
			 }},
		};
		if (!client.Send(open_msg, err))
		{
			std::cerr << "ERROR: didOpen failed on " << snip.id << ": " << err << "\n";
			return 1;
		}

		const std::vector<TokenSpan> tokens = ScanCandidateTokens(snip.code);
		std::vector<HoverSpan>       spans;
		spans.reserve(tokens.size());

		for (const TokenSpan& tok: tokens)
		{
			const std::int64_t req_id = next_id++;
			Rhenium::JsonValue hover_req = {
				{"id", req_id},
				{"jsonrpc", "2.0"},
				{"method", "textDocument/hover"},
				{"params",
			     Rhenium::JsonValue{
					 {"position",
			          Rhenium::JsonValue{
						  {"character", static_cast<std::int64_t>(tok.utf16_col)},
						  {"line", static_cast<std::int64_t>(tok.line)},
					  }},
					 {"textDocument", Rhenium::JsonValue{{"uri", uri}}},
				 }},
			};
			if (!client.Send(hover_req, err))
			{
				std::cerr << "ERROR: hover send failed on " << snip.id << ": " << err << "\n";
				return 1;
			}
			auto resp = client.RecvResponse(req_id, err);
			if (!resp)
			{
				std::cerr << "ERROR: hover recv failed on " << snip.id << ": " << err << "\n";
				return 1;
			}
			if (resp->Contains("error") && !(*resp)["error"].IsNull())
			{
				std::cerr << "ERROR: LSP hover error on " << snip.id << ": "
				          << (*resp)["error"].Dump() << "\n";
				return 1;
			}
			if (!resp->Contains("result") || !(*resp)["result"].IsObject())
				continue;
			const auto& res = (*resp)["result"];
			if (!res.Contains("contents") || !res["contents"].IsObject())
				continue;
			const auto& contents = res["contents"];
			if (!contents.Contains("value") || !contents["value"].IsString())
				continue;

			std::string sig;
			std::string doc;
			SplitHoverMarkdown(contents["value"].AsString(), sig, doc);
			if (sig.empty() && doc.empty())
				continue;

			const auto    key = std::make_pair(sig, doc);
			auto          it  = card_index.find(key);
			std::uint32_t cid = 0;
			if (it == card_index.end())
			{
				cid = static_cast<std::uint32_t>(cards.size());
				cards.push_back(HoverCard{cid, sig, doc});
				card_index.emplace(key, cid);
			}
			else
			{
				cid = it->second;
			}
			spans.push_back(HoverSpan{tok.start, tok.end, cid});
		}

		Rhenium::JsonValue close_msg = {
			{"jsonrpc", "2.0"},
			{"method", "textDocument/didClose"},
			{"params",
		     Rhenium::JsonValue{
				 {"textDocument", Rhenium::JsonValue{{"uri", uri}}},
			 }},
		};
		if (!client.Send(close_msg, err))
		{
			std::cerr << "ERROR: didClose failed on " << snip.id << ": " << err << "\n";
			return 1;
		}

		if (!spans.empty())
		{
			total_spans += spans.size();
			annotated.push_back(
				AnnotatedSnippet{snip.id, snip.source, snip.code, std::move(spans)}
			);
		}
	}

	if (!client.ShutdownAndClose(true))
	{
		std::cerr << "ERROR: rhenium-lsp did not exit cleanly" << client.LastDiagnostics() << "\n";
		return 1;
	}

	if (!snippets.empty() && annotated.empty())
	{
		std::cerr << "ERROR: rhenium-lsp returned zero hover annotations across " << snippets.size()
		          << " snippets\n";
		return 1;
	}

	std::ostringstream payload;
	for (const HoverCard& card: cards)
	{
		Rhenium::JsonValue obj = {
			{"doc", card.doc},
			{"id", static_cast<std::uint64_t>(card.id)},
			{"kind", "card"},
			{"sig", card.sig},
		};
		payload << obj.Dump() << '\n';
	}
	for (const AnnotatedSnippet& snip: annotated)
	{
		Rhenium::JsonValue::ArrayStorage sp_arr;
		sp_arr.reserve(snip.spans.size());
		for (const HoverSpan& sp: snip.spans)
		{
			sp_arr.push_back(
				Rhenium::JsonValue::Array(
					{static_cast<std::uint64_t>(sp.start),
			         static_cast<std::uint64_t>(sp.end),
			         static_cast<std::uint64_t>(sp.card_id)}
				)
			);
		}
		Rhenium::JsonValue obj = {
			{"code", snip.code},
			{"id", snip.id},
			{"kind", "snippet"},
			{"source", snip.source},
			{"spans", Rhenium::JsonValue::Array(std::move(sp_arr))},
		};
		payload << obj.Dump() << '\n';
	}

	if (!WriteAtomicFile(fs::path(out_path), payload.str(), err))
	{
		std::cerr << "ERROR: " << err << "\n";
		return 1;
	}

	const auto ms =
		std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t_start).count();
	std::cout << "rhenium-lsp-annotate: annotated " << annotated.size() << " snippets ("
	          << total_spans << " hover tokens, " << cards.size() << " unique cards) in " << ms
	          << " ms\n";
	return 0;
}
