// Parallel zero-Python doctest runner for `doctests.jsonl` emitted by `rhenium-doc`.
//
// Each JSONL line has:
//   {"id":"...","source":"...","mode":"check"|"compile_fail"|"fail","code":"..."}
//   or {"page":"...","index":N,"mode":"check"|"compile_fail"|"fail","code":"..."}
//
// - mode == "check":                  `rheniumc --check --diagnostics=json` MUST exit 0.
// - mode == "compile_fail" | "fail":  `rheniumc --check --diagnostics=json` MUST exit 1 with
//                                     structured JSON error diagnostics (never missing binary,
//                                     driver/CLI error, silent exit, or crash/signal!).

#include "Json.h"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <atomic>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

namespace
{
	namespace fs = std::filesystem;
	using Clock  = std::chrono::steady_clock;

	constexpr std::size_t kMaxCapturedBytes = 1024u * 1024u;  // 1 MiB per stream
	constexpr int         kMaxJobs          = 256;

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

	struct DoctestEntry
	{
		std::size_t line = 0;
		std::string label;
		std::string mode;
		std::string code;
	};

	struct DoctestOutcome
	{
		bool        ok = false;
		std::string message;
	};

	struct ProcessResult
	{
		bool        spawn_ok  = false;
		bool        io_error  = false;
		bool        timed_out = false;
		bool        exited    = false;
		bool        signaled  = false;
		int         exit_code = -1;
		int         term_sig  = 0;
		std::string stdout_text;
		std::string stderr_text;
		std::string error_detail;
	};

	struct ScopedTempDir
	{
		fs::path path;

		bool Create()
		{
			const char* env_tmp = std::getenv("TMPDIR");
			std::string base =
				(env_tmp != nullptr && env_tmp[0] != '\0') ? std::string(env_tmp) : "/tmp";
			while (base.size() > 1 && base.back() == '/')
				base.pop_back();
			std::string       tmpl = base + "/rhn_doctest_XXXXXX";
			std::vector<char> buf(tmpl.begin(), tmpl.end());
			buf.push_back('\0');
			char* made = mkdtemp(buf.data());
			if (made == nullptr)
				return false;
			path = made;
			return true;
		}

		~ScopedTempDir()
		{
			if (!path.empty())
			{
				std::error_code ec;
				fs::remove_all(path, ec);
			}
		}
	};

	bool SetFdFlags(int fd, int flags_to_add, bool is_fd_flag)
	{
		const int get_cmd = is_fd_flag ? F_GETFD : F_GETFL;
		const int set_cmd = is_fd_flag ? F_SETFD : F_SETFL;
		const int cur     = fcntl(fd, get_cmd, 0);
		if (cur < 0)
			return false;
		return fcntl(fd, set_cmd, cur | flags_to_add) == 0;
	}

	// Safely wire pipe write ends onto STDOUT_FILENO / STDERR_FILENO even when
	// inherited fd 1 or fd 2 was closed before spawn (so pipe() returned 1 or 2).
	bool RedirectChildStdio(int out_w, int err_w)
	{
		if (out_w == STDERR_FILENO)
		{
			const int duped = fcntl(out_w, F_DUPFD_CLOEXEC, 3);
			if (duped < 0)
				return false;
			out_w = duped;
		}
		if (err_w == STDOUT_FILENO)
		{
			const int duped = fcntl(err_w, F_DUPFD_CLOEXEC, 3);
			if (duped < 0)
				return false;
			err_w = duped;
		}

		if (out_w == STDOUT_FILENO)
		{
			const int flags = fcntl(STDOUT_FILENO, F_GETFD, 0);
			if (flags < 0 || fcntl(STDOUT_FILENO, F_SETFD, flags & ~FD_CLOEXEC) != 0)
				return false;
		}
		else if (dup2(out_w, STDOUT_FILENO) < 0)
		{
			return false;
		}

		if (err_w == STDERR_FILENO)
		{
			const int flags = fcntl(STDERR_FILENO, F_GETFD, 0);
			if (flags < 0 || fcntl(STDERR_FILENO, F_SETFD, flags & ~FD_CLOEXEC) != 0)
				return false;
		}
		else if (dup2(err_w, STDERR_FILENO) < 0)
		{
			return false;
		}
		return true;
	}

	void WriteChildExecErrno(int fd, int err_val)
	{
		const char* ptr = reinterpret_cast<const char*>(&err_val);
		std::size_t rem = sizeof(err_val);
		while (rem > 0)
		{
			const ssize_t n = write(fd, ptr, rem);
			if (n > 0)
			{
				ptr += n;
				rem -= static_cast<std::size_t>(n);
			}
			else if (n < 0 && errno == EINTR)
			{
				continue;
			}
			else
			{
				break;
			}
		}
	}

	std::mutex g_fork_mutex;

	ProcessResult RunRheniumcCheck(
		const std::string& rheniumc,
		const std::string& file_path,
		int                timeout_sec
	)
	{
		ProcessResult res;
		int           out_pipe[2]  = {-1, -1};
		int           err_pipe[2]  = {-1, -1};
		int           exec_pipe[2] = {-1, -1};

		auto close_fd = [](int& fd)
		{
			if (fd >= 0)
			{
				close(fd);
				fd = -1;
			}
		};
		auto close_all_pipes = [&]()
		{
			close_fd(out_pipe[0]);
			close_fd(out_pipe[1]);
			close_fd(err_pipe[0]);
			close_fd(err_pipe[1]);
			close_fd(exec_pipe[0]);
			close_fd(exec_pipe[1]);
		};

		pid_t pid = -1;
		{
			// Serialize pipe creation + FD_CLOEXEC + fork so sibling worker threads
			// never inherit each other's pipe write ends.
			std::lock_guard<std::mutex> lock(g_fork_mutex);
			if (pipe(out_pipe) != 0 || pipe(err_pipe) != 0 || pipe(exec_pipe) != 0)
			{
				res.error_detail = std::string("pipe() failed: ") + std::strerror(errno);
				close_all_pipes();
				return res;
			}
			for (int fd:
			     {out_pipe[0], out_pipe[1], err_pipe[0], err_pipe[1], exec_pipe[0], exec_pipe[1]})
			{
				if (!SetFdFlags(fd, FD_CLOEXEC, true))
				{
					res.error_detail =
						std::string("fcntl(FD_CLOEXEC) failed: ") + std::strerror(errno);
					close_all_pipes();
					return res;
				}
			}

			pid = fork();
			if (pid < 0)
			{
				res.error_detail = std::string("fork() failed: ") + std::strerror(errno);
				close_all_pipes();
				return res;
			}
			if (pid == 0)
			{
				// Make sure exec_pipe[1] cannot be clobbered by STDOUT/STDERR redirection.
				int status_fd = exec_pipe[1];
				if (status_fd == STDOUT_FILENO || status_fd == STDERR_FILENO)
				{
					status_fd = fcntl(status_fd, F_DUPFD_CLOEXEC, 3);
					if (status_fd < 0)
						_exit(126);
				}

				if (setpgid(0, 0) != 0)
				{
					WriteChildExecErrno(status_fd, errno);
					_exit(126);
				}
				if (!RedirectChildStdio(out_pipe[1], err_pipe[1]))
				{
					WriteChildExecErrno(status_fd, errno);
					_exit(126);
				}

				// All original pipe FDs have FD_CLOEXEC; close non-stdio ones eagerly too.
				for (int fd: {out_pipe[0], out_pipe[1], err_pipe[0], err_pipe[1], exec_pipe[0]})
					if (fd >= 0 && fd != STDOUT_FILENO && fd != STDERR_FILENO && fd != status_fd)
						close(fd);
				if (exec_pipe[1] != status_fd && exec_pipe[1] != STDOUT_FILENO
				    && exec_pipe[1] != STDERR_FILENO)
					close(exec_pipe[1]);

				char* argv[5];
				argv[0] = const_cast<char*>(rheniumc.c_str());
				argv[1] = const_cast<char*>("--check");
				argv[2] = const_cast<char*>("--diagnostics=json");
				argv[3] = const_cast<char*>(file_path.c_str());
				argv[4] = nullptr;
				execvp(rheniumc.c_str(), argv);
				WriteChildExecErrno(status_fd, errno);
				_exit(127);
			}
			close_fd(out_pipe[1]);
			close_fd(err_pipe[1]);
			close_fd(exec_pipe[1]);
		}

		// Read exec_pipe[0]: EOF (0 bytes) means execvp() succeeded cleanly (FD_CLOEXEC closed it);
		// an int payload means setup or execvp() failed before the compiler ever ran.
		int         child_errno = 0;
		char*       ep_buf      = reinterpret_cast<char*>(&child_errno);
		std::size_t ep_got      = 0;
		while (ep_got < sizeof(child_errno))
		{
			const ssize_t n = read(exec_pipe[0], ep_buf + ep_got, sizeof(child_errno) - ep_got);
			if (n > 0)
				ep_got += static_cast<std::size_t>(n);
			else if (n == 0)
				break;
			else if (errno != EINTR)
				break;
		}
		close_fd(exec_pipe[0]);

		bool reaped = false;
		int  status = 0;
		auto kill_and_reap = [&]()
		{
			(void)kill(-pid, SIGKILL);
			(void)kill(pid, SIGKILL);
			close_fd(out_pipe[0]);
			close_fd(err_pipe[0]);
			while (!reaped)
			{
				const pid_t r = waitpid(pid, &status, 0);
				if (r == pid || (r < 0 && errno != EINTR))
					reaped = true;
			}
		};

		if (ep_got == sizeof(child_errno) && child_errno != 0)
		{
			res.spawn_ok     = false;
			res.error_detail = "cannot execute `" + rheniumc + "`: " + std::strerror(child_errno);
			kill_and_reap();
			return res;
		}

		res.spawn_ok = true;
		if (!SetFdFlags(out_pipe[0], O_NONBLOCK, false)
		    || !SetFdFlags(err_pipe[0], O_NONBLOCK, false))
		{
			res.io_error     = true;
			res.error_detail = std::string("fcntl(O_NONBLOCK) failed: ") + std::strerror(errno);
			kill_and_reap();
			return res;
		}

		const auto deadline = Clock::now() + std::chrono::seconds(timeout_sec);

		char buf[4096];
		while (out_pipe[0] >= 0 || err_pipe[0] >= 0)
		{
			const auto now = Clock::now();
			if (now >= deadline)
			{
				res.timed_out = true;
				kill_and_reap();
				return res;
			}
			const auto rem_ms =
				std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
			const int poll_ms = static_cast<int>(std::min<long long>(rem_ms, 200));

			struct pollfd pfds[2];
			nfds_t        nfds    = 0;
			int           out_idx = -1;
			int           err_idx = -1;
			if (out_pipe[0] >= 0)
			{
				out_idx            = static_cast<int>(nfds);
				pfds[nfds].fd      = out_pipe[0];
				pfds[nfds].events  = POLLIN;
				pfds[nfds].revents = 0;
				++nfds;
			}
			if (err_pipe[0] >= 0)
			{
				err_idx            = static_cast<int>(nfds);
				pfds[nfds].fd      = err_pipe[0];
				pfds[nfds].events  = POLLIN;
				pfds[nfds].revents = 0;
				++nfds;
			}

			const int pr = poll(pfds, nfds, std::max(1, poll_ms));
			if (pr < 0)
			{
				if (errno == EINTR)
					continue;
				res.io_error     = true;
				res.error_detail = std::string("poll() failed: ") + std::strerror(errno);
				kill_and_reap();
				return res;
			}

			auto drain = [&](int& fd, std::string& dst) -> bool
			{
				for (int iter = 0; iter < 64; ++iter)
				{
					if (Clock::now() >= deadline)
						return false;
					const ssize_t n = read(fd, buf, sizeof(buf));
					if (n > 0)
					{
						if (dst.size() < kMaxCapturedBytes)
						{
							const std::size_t keep = std::min<std::size_t>(
								static_cast<std::size_t>(n),
								kMaxCapturedBytes - dst.size()
							);
							dst.append(buf, keep);
						}
					}
					else if (n == 0)
					{
						close_fd(fd);
						break;
					}
					else
					{
						if (errno == EINTR)
							continue;
						if (errno == EAGAIN || errno == EWOULDBLOCK)
							break;
						res.io_error     = true;
						res.error_detail = std::string("read() failed: ") + std::strerror(errno);
						close_fd(fd);
						break;
					}
				}
				return true;
			};

			if (out_idx >= 0 && (pfds[out_idx].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)))
			{
				if (!drain(out_pipe[0], res.stdout_text))
				{
					res.timed_out = true;
					kill_and_reap();
					return res;
				}
			}
			if (err_idx >= 0 && (pfds[err_idx].revents & (POLLIN | POLLHUP | POLLERR | POLLNVAL)))
			{
				if (!drain(err_pipe[0], res.stderr_text))
				{
					res.timed_out = true;
					kill_and_reap();
					return res;
				}
			}
			if (res.io_error)
			{
				kill_and_reap();
				return res;
			}
		}

		// Pipes closed; wait for child exit within remaining timeout budget.
		while (!reaped)
		{
			const pid_t r = waitpid(pid, &status, WNOHANG);
			if (r == pid)
			{
				reaped = true;
				break;
			}
			if (r < 0)
			{
				if (errno == EINTR)
					continue;
				res.io_error     = true;
				res.error_detail = std::string("waitpid() failed: ") + std::strerror(errno);
				break;
			}
			if (Clock::now() >= deadline)
			{
				res.timed_out = true;
				kill_and_reap();
				return res;
			}
			std::this_thread::sleep_for(std::chrono::milliseconds(5));
		}

		if (reaped)
		{
			if (WIFEXITED(status))
			{
				res.exited    = true;
				res.exit_code = WEXITSTATUS(status);
			}
			else if (WIFSIGNALED(status))
			{
				res.signaled = true;
				res.term_sig = WTERMSIG(status);
			}
		}
		return res;
	}

	bool HasStructuredCompilerErrorJson(std::string_view output)
	{
		const std::string trimmed = Trim(output);
		if (trimmed.empty())
			return false;
		const auto parsed = Rhenium::JsonValue::TryParse(trimmed);
		if (!parsed || !parsed->IsObject())
			return false;
		if (!parsed->Contains("ok") || !(*parsed)["ok"].IsBool() || (*parsed)["ok"].AsBool())
			return false;
		if (!parsed->Contains("diagnostics") || !(*parsed)["diagnostics"].IsArray()
		    || (*parsed)["diagnostics"].Empty())
			return false;
		const auto& diags = (*parsed)["diagnostics"].AsArray();
		for (const Rhenium::JsonValue& d: diags)
		{
			if (d.IsObject() && d.Contains("severity") && d["severity"].IsString()
			    && d["severity"].AsString() == "error")
				return true;
		}
		return false;
	}

	DoctestOutcome RunOne(
		const std::string&  rheniumc,
		const fs::path&     tmp_dir,
		std::size_t         idx,
		const DoctestEntry& entry,
		int                 timeout_sec
	)
	{
		const fs::path tmp_file = tmp_dir / ("doctest_" + std::to_string(idx) + ".rhn");
		{
			std::ofstream out(tmp_file, std::ios::binary | std::ios::trunc);
			if (!out)
				return {false, "FAIL " + entry.label + ": cannot create temp file " + tmp_file.string()};
			out.write(entry.code.data(), static_cast<std::streamsize>(entry.code.size()));
			if (entry.code.empty() || entry.code.back() != '\n')
				out.put('\n');
			out.flush();
			out.close();
			if (!out)
				return {false, "FAIL " + entry.label + ": failed writing temp file " + tmp_file.string()};
		}

		const ProcessResult proc = RunRheniumcCheck(rheniumc, tmp_file.string(), timeout_sec);
		std::error_code     ec;
		fs::remove(tmp_file, ec);

		if (!proc.spawn_ok)
			return {false, "FAIL " + entry.label + ": " + proc.error_detail};
		if (proc.io_error)
			return {false, "FAIL " + entry.label + ": I/O error: " + proc.error_detail};
		if (proc.timed_out)
			return {
				false,
				"TIMEOUT " + entry.label + " (exceeded " + std::to_string(timeout_sec) + "s)"
			};

		const std::string detail =
			Trim(!proc.stderr_text.empty() ? proc.stderr_text : proc.stdout_text);

		if (proc.signaled)
		{
			return {
				false,
				"FAIL " + entry.label + ": compiler crashed with signal "
					+ std::to_string(proc.term_sig) + " instead of exiting cleanly"
					+ (detail.empty() ? "" : ("\n" + detail))
			};
		}

		if (entry.mode == "check")
		{
			if (proc.exited && proc.exit_code == 0)
				return {true, "PASS " + entry.label};
			return {
				false,
				"FAIL " + entry.label + ": expected exit 0, got "
					+ std::to_string(proc.exit_code) + (detail.empty() ? "" : ("\n" + detail))
			};
		}

		if (entry.mode == "compile_fail" || entry.mode == "fail")
		{
			if (proc.exited && proc.exit_code == 0)
				return {
					false,
					"FAIL " + entry.label + ": expected " + entry.mode
						+ " (non-zero), but proved cleanly!"
				};
			if (!proc.exited || proc.exit_code != 1)
				return {
					false,
					"FAIL " + entry.label + ": expected compiler diagnostic exit 1, got "
						+ std::to_string(proc.exit_code) + (detail.empty() ? "" : ("\n" + detail))
				};
			if (HasStructuredCompilerErrorJson(proc.stderr_text)
			    || HasStructuredCompilerErrorJson(proc.stdout_text))
				return {true, "PASS " + entry.label};
			return {
				false,
				"FAIL " + entry.label
					+ ": exited 1 without structured JSON error diagnostics (driver/CLI error?)"
					+ (detail.empty() ? "" : ("\n" + detail))
			};
		}

		return {
			false,
			"FAIL " + entry.label + ": unknown doctest mode `" + entry.mode
				+ "` (allowed: check, compile_fail, fail)"
		};
	}

	void PrintUsage()
	{
		std::cerr << "Usage: rhenium-doctest --rheniumc PATH --doctests JSONL "
		             "[--jobs N] [--timeout SEC]\n";
	}

	bool ParseBoundedPositiveInt(std::string_view s, int max_val, int& out)
	{
		if (s.empty())
			return false;
		long long val = 0;
		for (char c: s)
		{
			if (c < '0' || c > '9')
				return false;
			val = val * 10 + (c - '0');
			if (val > max_val)
				return false;
		}
		if (val <= 0)
			return false;
		out = static_cast<int>(val);
		return true;
	}
}  // namespace

int main(int argc, char** argv)
{
	std::string        rheniumc_path;
	std::string        doctests_path;
	const unsigned int hw          = std::thread::hardware_concurrency();
	int                jobs        = static_cast<int>(std::clamp(hw == 0 ? 4u : hw, 1u, 8u));
	int                timeout_sec = 60;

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
		else if (consume_value("--rheniumc", rheniumc_path))
		{
		}
		else if (consume_value("--doctests", doctests_path))
		{
		}
		else if (consume_value("--jobs", num_str))
		{
			if (!ParseBoundedPositiveInt(num_str, kMaxJobs, jobs))
			{
				std::cerr << "ERROR: invalid --jobs value `" << num_str << "` (allowed: 1.."
				          << kMaxJobs << ")\n";
				return 2;
			}
		}
		else if (consume_value("--timeout", num_str))
		{
			if (!ParseBoundedPositiveInt(num_str, 86400, timeout_sec))
			{
				std::cerr << "ERROR: invalid --timeout value `" << num_str
				          << "` (allowed: 1..86400)\n";
				return 2;
			}
		}
		else
		{
			std::cerr << "ERROR: unknown or incomplete argument `" << arg << "`\n";
			PrintUsage();
			return 2;
		}
	}

	if (rheniumc_path.empty() || doctests_path.empty())
	{
		std::cerr << "ERROR: --rheniumc and --doctests are required\n";
		PrintUsage();
		return 2;
	}

	std::ifstream in(doctests_path, std::ios::binary);
	if (!in)
	{
		std::cerr << "ERROR: cannot open doctests file `" << doctests_path << "`\n";
		return 2;
	}

	std::vector<DoctestEntry> entries;
	std::string               raw_line;
	std::size_t               lineno = 0;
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
			std::cerr << "ERROR: invalid JSON object on " << doctests_path << ":" << lineno << ": "
			          << (diag.error_message.empty() ? "expected JSON object" : diag.error_message)
			          << "\n";
			return 2;
		}

		const Rhenium::JsonValue& obj = *parsed;
		if (!obj.Contains("code") || !obj["code"].IsString())
		{
			std::cerr << "ERROR: missing or non-string `code` on " << doctests_path << ":"
			          << lineno << "\n";
			return 2;
		}

		std::string mode = "check";
		if (obj.Contains("mode"))
		{
			if (!obj["mode"].IsString())
			{
				std::cerr << "ERROR: non-string `mode` on " << doctests_path << ":" << lineno
				          << "\n";
				return 2;
			}
			mode = obj["mode"].AsString();
		}

		std::string id;
		if (obj.Contains("id") && obj["id"].IsString() && !obj["id"].AsString().empty())
		{
			id = obj["id"].AsString();
		}
		else
		{
			std::string page = "<unknown>";
			if (obj.Contains("page") && obj["page"].IsString() && !obj["page"].AsString().empty())
				page = obj["page"].AsString();
			else if (obj.Contains("source") && obj["source"].IsString()
			         && !obj["source"].AsString().empty())
				page = obj["source"].AsString();

			std::string idx_str = std::to_string(lineno);
			if (obj.Contains("index") && obj["index"].IsInteger())
				idx_str = obj["index"].IsInt64() ? std::to_string(obj["index"].AsInt64())
				                                 : std::to_string(obj["index"].AsUInt64());
			id = page + "#" + idx_str;
		}

		if (obj.Contains("title") && obj["title"].IsString() && !obj["title"].AsString().empty())
			id += " [" + obj["title"].AsString() + "]";

		DoctestEntry entry;
		entry.line  = lineno;
		entry.label = id + " (" + mode + ")";
		entry.mode  = std::move(mode);
		entry.code  = obj["code"].AsString();
		entries.push_back(std::move(entry));
	}

	if (in.bad())
	{
		std::cerr << "ERROR: I/O error reading `" << doctests_path << "`\n";
		return 2;
	}

	if (entries.empty())
	{
		std::cerr << "ERROR: no doctests found in `" << doctests_path << "`\n";
		return 2;
	}

	ScopedTempDir tmp_dir;
	if (!tmp_dir.Create())
	{
		std::cerr << "ERROR: cannot create temporary directory for doctests\n";
		return 2;
	}

	const std::size_t           total = entries.size();
	std::vector<DoctestOutcome> outcomes(total);
	std::atomic<std::size_t>    next_idx{0};
	const int                   worker_count =
		static_cast<int>(std::min<std::size_t>(static_cast<std::size_t>(jobs), total));
	std::vector<std::thread>    workers;
	workers.reserve(static_cast<std::size_t>(worker_count));

	for (int w = 0; w < worker_count; ++w)
	{
		workers.emplace_back(
			[&]()
			{
				for (;;)
				{
					const std::size_t idx = next_idx.fetch_add(1, std::memory_order_relaxed);
					if (idx >= total)
						break;
					outcomes[idx] =
						RunOne(rheniumc_path, tmp_dir.path, idx, entries[idx], timeout_sec);
				}
			}
		);
	}

	for (std::thread& t: workers)
		t.join();

	std::size_t passed = 0;
	std::size_t failed = 0;
	for (std::size_t i = 0; i < total; ++i)
	{
		if (outcomes[i].ok)
			++passed;
		else
			++failed;
	}

	std::cout << "rhenium-doctest: " << passed << "/" << total << " passed, " << failed
	          << " failed\n";
	for (std::size_t i = 0; i < total; ++i)
	{
		if (!outcomes[i].ok)
			std::cerr << "\n" << outcomes[i].message << "\n";
	}
	return failed == 0 ? 0 : 1;
}
