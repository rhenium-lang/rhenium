#include "SmtSolver.h"
#include "SmtWire.h"
#include "rhenium_smt.h"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		class RheniumSmtBackend final : public SmtBackend
		{
		public:
			std::string Version() const override { return "rhenium-selfhosted-smt-v1"; }

			SmtResult Check(const SmtQuery& query, std::uint64_t rlimit) override
			{
				SmtResult res;
				res.solver_version             = Version();
				const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, rlimit);
				res.vc_hash                    = canonical.hash;
				if (query.Goal() == kInvalidSmtExpr || rlimit == 0)
					return res;

				std::vector<std::uint8_t> wire_query;
				std::vector<SmtVarId>     canonical_vars;
				std::string               err;
				if (!EncodeSmtQueryWire(query, canonical.hash, wire_query, canonical_vars, err))
					return res;

				// Bounded progressive workspace & reply buffer sizing (max 16 MiB work, 8 MiB reply).
				std::size_t work_words  = 65536u;   // 256 KiB initial workspace
				std::size_t reply_bytes = 65536u;   // 64 KiB initial reply buffer
				constexpr std::size_t kMaxWorkWords  = 4u * 1024u * 1024u;
				constexpr std::size_t kMaxReplyBytes = 8u * 1024u * 1024u;

				DecodedSmtReply decoded;
				bool            got_reply = false;

				for (unsigned attempt = 0; attempt < 5u; ++attempt)
				{
					std::vector<std::uint32_t> work(work_words, 0u);
					std::vector<std::uint8_t>  reply(reply_bytes, 0u);

					const std::uint32_t status = rhn_smt_solve(
						wire_query.data(),
						wire_query.size(),
						work.data(),
						work.size(),
						reply.data(),
						reply.size(),
						rlimit
					);
					if (status != static_cast<std::uint32_t>(SmtWireTransportStatus::Ok))
						return res;

					err.clear();
					if (!DecodeSmtReplyWire(
							reply.data(),
							reply.size(),
							query,
							canonical_vars,
							canonical.hash,
							decoded,
							err
						))
						return res;

					if (decoded.verdict == SmtWireVerdict::Unknown
					    && decoded.reason == SmtWireReason::WorkspaceExhausted
					    && decoded.work_high_water_words > 0
					    && work_words < kMaxWorkWords)
					{
						work_words = std::min(work_words * 4u, kMaxWorkWords);
						continue;
					}
					if (decoded.verdict == SmtWireVerdict::Unknown
					    && decoded.reason == SmtWireReason::ReplyBufferExhausted
					    && reply_bytes < kMaxReplyBytes)
					{
						std::size_t next = reply_bytes * 4u;
						if (decoded.required_reply_bytes > next)
							next = decoded.required_reply_bytes;
						reply_bytes = std::min(next, kMaxReplyBytes);
						continue;
					}
					got_reply = true;
					break;
				}

				if (!got_reply)
					return res;

				res.rlimit_used = decoded.rlimit_used;

				if (decoded.verdict == SmtWireVerdict::Sat)
				{
					// NEVER trust a solver's SAT claim without independent evaluation!
					if (!decoded.has_model)
						return res;
					std::string eval_err;
					if (!EvaluateSmtQueryModel(query, decoded.model, eval_err))
						return res;
					res.verdict = SmtVerdict::Sat;
					res.model   = FormatDecodedSmtModel(query, decoded.model);
					return res;
				}

				if (decoded.verdict == SmtWireVerdict::Unsat)
				{
					// NEVER trust a solver's UNSAT claim without independent ProofKernel verification!
					std::string kerr;
					if (decoded.rup_proof.has_value())
					{
						// Reject initial empty clauses unless the original query literally has a
						// `BoolConst(false)` premise or `BoolConst(true)` goal!
						bool has_initial_empty = false;
						for (const KernelRupClause& c: decoded.rup_proof->initial_clauses)
							if (c.lits.empty())
							{
								has_initial_empty = true;
								break;
							}
						if (has_initial_empty)
						{
							bool query_trivially_unsat =
								(query.Goal() < query.Exprs().size()
								 && query.Exprs()[query.Goal()].kind == SmtExprKind::BoolConst
								 && query.Exprs()[query.Goal()].bool_val);
							if (!query_trivially_unsat)
							{
								for (SmtExprId pid: query.Premises())
									if (pid < query.Exprs().size()
									    && query.Exprs()[pid].kind == SmtExprKind::BoolConst
									    && !query.Exprs()[pid].bool_val)
									{
										query_trivially_unsat = true;
										break;
									}
							}
							if (!query_trivially_unsat)
								return res;
						}
						if (!VerifyRupCertificateBound(*decoded.rup_proof, canonical.hash, kerr))
							return res;
						res.verdict        = SmtVerdict::Unsat;
						res.rup_proof      = std::move(decoded.rup_proof);
						res.proof_verified = true;
						return res;
					}
					if (decoded.farkas_proof.has_value())
					{
						if (!VerifyFarkasCertificateBound(*decoded.farkas_proof, canonical.hash, kerr))
							return res;
						res.verdict        = SmtVerdict::Unsat;
						res.proof          = std::move(decoded.farkas_proof);
						res.proof_verified = true;
						return res;
					}
					// Proof-less UNSAT is rejected (fail closed!).
					return res;
				}

				return res;
			}
		};
	}  // namespace

	std::unique_ptr<SmtBackend> CreateRheniumSmtBackend()
	{
		return std::make_unique<RheniumSmtBackend>();
	}
}  // namespace Rhenium
