#include "SmtProofChecker.h"
#include "SmtSolver.h"
#include "SmtWire.h"
#include "rhenium_smt.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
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
				const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, rlimit, false);
				res.vc_hash                    = canonical.hash;
				if (query.Goal() == kInvalidSmtExpr || rlimit == 0)
					return res;

				std::vector<std::uint8_t> wire_query;
				std::vector<SmtVarId>     canonical_vars;
				std::string               err;
				if (!EncodeSmtQueryWire(query, canonical.hash, wire_query, canonical_vars, err))
					return res;

				// Compact stack-allocated work buffer + reusable thread-local 64 KiB reply buffer
				// (zero heap allocation and zero 64 KiB memset per query in the common path;
				// grows up to 8 MiB only on `ReplyBufferExhausted`, then shrinks back if > 256 KiB).
				std::array<std::uint32_t, 64>          work{};
				static thread_local std::vector<std::uint8_t> tls_reply;
				constexpr std::size_t                  kInitReplyBytes   = 65536u;
				constexpr std::size_t                  kRetainReplyBytes = 262144u;
				constexpr std::size_t                  kMaxReplyBytes    = 8u * 1024u * 1024u;
				if (tls_reply.size() < kInitReplyBytes)
					tls_reply.assign(kInitReplyBytes, 0u);
				std::size_t reply_bytes = kInitReplyBytes;

				struct ReplyShrinkGuard
				{
					std::vector<std::uint8_t>& buf;
					~ReplyShrinkGuard()
					{
						if (buf.size() > kRetainReplyBytes)
						{
							buf.resize(kInitReplyBytes);
							buf.shrink_to_fit();
						}
					}
				} shrink_guard{tls_reply};

				DecodedSmtReply           decoded;
				std::vector<std::uint8_t> raw_reply_slice;
				bool                      got_reply = false;

				for (unsigned attempt = 0; attempt < 6u; ++attempt)
				{
					if (tls_reply.size() < reply_bytes)
						tls_reply.resize(reply_bytes, 0u);
					std::memset(tls_reply.data(), 0, kWireHeaderBytes);
					std::uint8_t* const reply_ptr = tls_reply.data();

					const std::uint32_t status = rhn_smt_solve(
						wire_query.data(),
						wire_query.size(),
						work.data(),
						work.size(),
						reply_ptr,
						reply_bytes,
						rlimit
					);
					if (status != static_cast<std::uint32_t>(SmtWireTransportStatus::Ok))
						return res;

					err.clear();
					if (!DecodeSmtReplyWire(
							reply_ptr,
							reply_bytes,
							query,
							canonical_vars,
							canonical.hash,
							decoded,
							err
						))
						return res;

					// Fixed-capacity scratch inside `src/smt/*.rhn` does not scale with `work`;
					// only retry when `reply_bytes` was insufficient for the serialized model/proof.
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
					if (reply_bytes >= kWireHeaderBytes)
					{
						const std::uint32_t total =
							static_cast<std::uint32_t>(reply_ptr[8])
							| (static_cast<std::uint32_t>(reply_ptr[9]) << 8u)
							| (static_cast<std::uint32_t>(reply_ptr[10]) << 16u)
							| (static_cast<std::uint32_t>(reply_ptr[11]) << 24u);
						if (total >= kWireHeaderBytes && total <= reply_bytes)
							raw_reply_slice.assign(reply_ptr, reply_ptr + total);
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
					res.verdict             = SmtVerdict::Sat;
					res.model               = FormatDecodedSmtModel(query, decoded.model);
					res.verified_reply_wire = std::move(raw_reply_slice);
					return res;
				}

				if (decoded.verdict == SmtWireVerdict::Unsat)
				{
					// NEVER trust a solver's UNSAT claim without independent query-bound
					// ProofKernel verification against the ORIGINAL typed `SmtQuery`!
					std::string kerr;
					if (!VerifySmtProofAgainstQuery(
							query,
							canonical_vars,
							canonical.hash,
							decoded,
							kerr
						))
						return res;
					if (decoded.rup_proof.has_value())
					{
						res.verdict             = SmtVerdict::Unsat;
						res.rup_proof           = std::move(decoded.rup_proof);
						res.verified_reply_wire = std::move(raw_reply_slice);
						res.proof_verified      = true;
						return res;
					}
					if (decoded.farkas_proof.has_value())
					{
						RemapFarkasCertificateVarsToQuery(
							*decoded.farkas_proof,
							static_cast<std::uint32_t>(query.Vars().size()),
							canonical_vars,
							decoded.uf_wrapper ? &*decoded.uf_wrapper : nullptr
						);
						res.verdict             = SmtVerdict::Unsat;
						res.proof               = std::move(decoded.farkas_proof);
						res.verified_reply_wire = std::move(raw_reply_slice);
						res.proof_verified      = true;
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
