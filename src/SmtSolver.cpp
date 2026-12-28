#include "SmtSolver.h"
#include "SmtWire.h"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cctype>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr SmtInt128 kInt128Max = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
		constexpr SmtInt128 kInt128Min = -kInt128Max - 1;

		SmtInt128 VarMinValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool || !decl.is_signed)
				return 0;
			if (decl.bit_width == 0 || decl.bit_width >= 127)
				return kInt128Min;
			return -(SmtInt128{1} << (decl.bit_width - 1));
		}

		std::optional<SmtInt128> ParseSmtIntAtom(std::string_view text)
		{
			while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
				text.remove_prefix(1);
			while (!text.empty() && std::isspace(static_cast<unsigned char>(text.back())))
				text.remove_suffix(1);
			if (text.empty())
				return std::nullopt;
			if (text == "true")
				return SmtInt128{1};
			if (text == "false")
				return SmtInt128{0};
			bool neg = false;
			if (text.size() >= 4 && text.front() == '(' && text.back() == ')')
			{
				text.remove_prefix(1);
				text.remove_suffix(1);
				while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
					text.remove_prefix(1);
				if (!text.empty() && text.front() == '-')
				{
					neg = true;
					text.remove_prefix(1);
					while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
						text.remove_prefix(1);
				}
			}
			else if (text.front() == '-')
			{
				neg = true;
				text.remove_prefix(1);
			}
			if (text.empty())
				return std::nullopt;
			SmtUInt128 mag = 0;
			if (text.size() >= 2 && text[0] == '#' && (text[1] == 'x' || text[1] == 'X'))
			{
				text.remove_prefix(2);
				for (char c: text)
				{
					unsigned d = 0;
					if (c >= '0' && c <= '9')
						d = static_cast<unsigned>(c - '0');
					else if (c >= 'a' && c <= 'f')
						d = 10u + static_cast<unsigned>(c - 'a');
					else if (c >= 'A' && c <= 'F')
						d = 10u + static_cast<unsigned>(c - 'A');
					else
						return std::nullopt;
					if (mag > ((~SmtUInt128{0}) >> 4))
						return std::nullopt;
					mag = (mag << 4) | d;
				}
			}
			else if (text.size() >= 2 && text[0] == '#' && (text[1] == 'b' || text[1] == 'B'))
			{
				text.remove_prefix(2);
				for (char c: text)
				{
					if (c != '0' && c != '1')
						return std::nullopt;
					if (mag > ((~SmtUInt128{0}) >> 1))
						return std::nullopt;
					mag = (mag << 1) | static_cast<unsigned>(c - '0');
				}
			}
			else
			{
				for (char c: text)
				{
					if (c < '0' || c > '9')
						return std::nullopt;
					const unsigned d = static_cast<unsigned>(c - '0');
					if (mag > ((~SmtUInt128{0}) - d) / 10u)
						return std::nullopt;
					mag = mag * 10u + d;
				}
			}
			if (!neg)
			{
				if (mag > static_cast<SmtUInt128>(kInt128Max))
					return std::nullopt;
				return static_cast<SmtInt128>(mag);
			}
			if (mag > (SmtUInt128{1} << 127))
				return std::nullopt;
			if (mag == (SmtUInt128{1} << 127))
				return kInt128Min;
			return -static_cast<SmtInt128>(mag);
		}

		// Parse `(define-fun vN () <Sort> <val>)` entries from SMT-LIB2 get-model output.
		std::unordered_map<std::string, SmtInt128> ParseSmtModel(std::string_view output)
		{
			std::unordered_map<std::string, SmtInt128> parsed;
			std::size_t                                pos = 0;
			while ((pos = output.find("define-fun", pos)) != std::string_view::npos)
			{
				pos += 10;
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				const std::size_t name_begin = pos;
				while (pos < output.size() && !std::isspace(static_cast<unsigned char>(output[pos]))
				       && output[pos] != '(' && output[pos] != ')')
					++pos;
				const std::string name(output.substr(name_begin, pos - name_begin));
				const std::size_t lp = output.find('(', pos);
				if (lp == std::string_view::npos)
					break;
				const std::size_t rp = output.find(')', lp);
				if (rp == std::string_view::npos)
					break;
				pos = rp + 1;
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				if (pos < output.size() && output[pos] == '(')
				{
					int depth = 0;
					while (pos < output.size())
					{
						if (output[pos] == '(')
							++depth;
						else if (output[pos] == ')' && --depth == 0)
						{
							++pos;
							break;
						}
						++pos;
					}
				}
				else
				{
					while (pos < output.size()
					       && !std::isspace(static_cast<unsigned char>(output[pos])))
						++pos;
				}
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				const std::size_t val_begin = pos;
				if (pos < output.size() && output[pos] == '(')
				{
					int depth = 0;
					while (pos < output.size())
					{
						if (output[pos] == '(')
							++depth;
						else if (output[pos] == ')' && --depth == 0)
						{
							++pos;
							break;
						}
						++pos;
					}
				}
				else
				{
					while (pos < output.size()
					       && !std::isspace(static_cast<unsigned char>(output[pos]))
					       && output[pos] != ')')
						++pos;
				}
				const std::string_view val_text = output.substr(val_begin, pos - val_begin);
				if (const auto val = ParseSmtIntAtom(val_text))
					parsed[name] = *val;
			}
			return parsed;
		}

		// Optional external SMT-LIB2 subprocess backend (for dev/CI differential parity testing).
		// Production `rheniumc` defaults to the zero-dependency self-hosted Rhenium SMT solver.
		class ExternalSmtLibBackend final : public SmtBackend
		{
		public:
			ExternalSmtLibBackend(std::string executable, std::vector<std::string> extra_args)
				: m_executable(std::move(executable))
				, m_extra_args(std::move(extra_args))
			{}

			std::string Version() const override
			{
				std::string v = "smtlib2:" + m_executable;
				for (const std::string& arg: m_extra_args)
				{
					v.push_back(' ');
					v += arg;
				}
				return v;
			}

			SmtResult Check(const SmtQuery& query, std::uint64_t rlimit) override
			{
				SmtResult res;
				res.solver_version             = Version();
				const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, rlimit);
				res.vc_hash                    = canonical.hash;
				if (query.Goal() == kInvalidSmtExpr || rlimit == 0 || canonical.legacy_int_bv)
					return res;

				int in_pipe[2]  = {-1, -1};
				int out_pipe[2] = {-1, -1};
				if (pipe(in_pipe) != 0)
					return res;
				if (pipe(out_pipe) != 0)
				{
					close(in_pipe[0]);
					close(in_pipe[1]);
					return res;
				}

				const pid_t child = fork();
				if (child < 0)
				{
					close(in_pipe[0]);
					close(in_pipe[1]);
					close(out_pipe[0]);
					close(out_pipe[1]);
					return res;
				}
				if (child == 0)
				{
					dup2(in_pipe[0], STDIN_FILENO);
					dup2(out_pipe[1], STDOUT_FILENO);
					const int devnull = open("/dev/null", O_WRONLY);
					if (devnull >= 0)
					{
						dup2(devnull, STDERR_FILENO);
						close(devnull);
					}
					close(in_pipe[0]);
					close(in_pipe[1]);
					close(out_pipe[0]);
					close(out_pipe[1]);
					std::vector<char*> argv;
					argv.push_back(const_cast<char*>(m_executable.c_str()));
					for (const std::string& arg: m_extra_args)
						argv.push_back(const_cast<char*>(arg.c_str()));
					argv.push_back(nullptr);
					execvp(m_executable.c_str(), argv.data());
					_exit(127);
				}

				close(in_pipe[0]);
				close(out_pipe[1]);

				const std::string& script  = canonical.smtlib2;
				std::size_t        written = 0;
				while (written < script.size())
				{
					const ssize_t n =
						write(in_pipe[1], script.data() + written, script.size() - written);
					if (n <= 0)
						break;
					written += static_cast<std::size_t>(n);
				}
				close(in_pipe[1]);

				std::string output;
				char        buf[4096];
				bool        timed_out = false;
				for (;;)
				{
					pollfd pfd{};
					pfd.fd       = out_pipe[0];
					pfd.events   = POLLIN;
					const int pr = poll(&pfd, 1, 5000);
					if (pr == 0)
					{
						timed_out = true;
						break;
					}
					if (pr < 0)
						break;
					const ssize_t n = read(out_pipe[0], buf, sizeof(buf));
					if (n <= 0)
						break;
					output.append(buf, static_cast<std::size_t>(n));
					if (output.size() > 1024u * 1024u)
						break;
				}
				close(out_pipe[0]);
				if (timed_out)
					kill(child, SIGKILL);
				int status = 0;
				waitpid(child, &status, 0);
				if (timed_out || !WIFEXITED(status) || WEXITSTATUS(status) != 0)
					return res;

				std::istringstream lines(output);
				std::string        first_line;
				while (std::getline(lines, first_line))
				{
					while (!first_line.empty()
					       && std::isspace(static_cast<unsigned char>(first_line.back())))
						first_line.pop_back();
					if (!first_line.empty())
						break;
				}
				if (first_line == "unsat")
				{
					res.verdict = SmtVerdict::Unsat;
					return res;
				}
				if (first_line == "sat")
				{
					const auto                  parsed_model = ParseSmtModel(output);
					const std::vector<SmtVarId> order        = CanonicalSmtVarOrder(query);
					DecodedSmtModel             decoded;
					decoded.vars.resize(query.Vars().size());
					for (std::size_t ci = 0; ci < order.size(); ++ci)
					{
						const SmtVarId    orig = order[ci];
						const SmtVarDecl& decl = query.Vars()[orig];
						const std::string cname = "v" + std::to_string(ci);
						SmtInt128         val   = VarMinValue(decl);
						if (const auto it = parsed_model.find(cname); it != parsed_model.end())
							val = it->second;
						SmtModelValue mv;
						const SmtSortKind sk =
							decl.sort < query.Sorts().size()
								? query.Sorts()[decl.sort].kind
								: (decl.is_bool ? SmtSortKind::Bool : SmtSortKind::Int);
						mv.kind      = sk;
						mv.bit_width = decl.bit_width;
						if (sk == SmtSortKind::Bool)
							mv.bool_val = (val != 0);
						else if (sk == SmtSortKind::BitVec)
							mv.bv_val = static_cast<SmtUInt128>(val);
						else
							mv.int_val = val;
						decoded.vars[orig] = std::move(mv);
					}
					std::string eval_err;
					if (EvaluateSmtQueryModel(query, decoded, eval_err))
					{
						res.verdict = SmtVerdict::Sat;
						res.model   = FormatDecodedSmtModel(query, decoded);
					}
					return res;
				}
				res.verdict = SmtVerdict::Unknown;
				return res;
			}

		private:
			std::string              m_executable;
			std::vector<std::string> m_extra_args;
		};
	}  // namespace

	std::unique_ptr<SmtBackend> CreateExternalSmtLibBackend(
		std::string              executable,
		std::vector<std::string> extra_args
	)
	{
		return std::make_unique<ExternalSmtLibBackend>(
			std::move(executable),
			std::move(extra_args)
		);
	}
}  // namespace Rhenium
