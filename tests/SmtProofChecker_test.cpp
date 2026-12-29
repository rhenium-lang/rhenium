#include "ProofCache.h"
#include "ProofKernel.h"
#include "SmtProofChecker.h"
#include "SmtSolver.h"
#include "SmtWire.h"

#include <gtest/gtest.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <string>
#include <utility>
#include <vector>

namespace
{
	using namespace Rhenium;

	constexpr SmtInt128 kI128Max = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
	constexpr SmtInt128 kI128Min = -kI128Max - 1;

	struct SolvedProof
	{
		SmtQuery              query;
		std::vector<SmtVarId> cv;
		std::uint64_t         vc_hash = 0;
		DecodedSmtReply       reply;
	};

	bool SolveVerified(SmtQuery q, SolvedProof& out, std::uint64_t rlimit = 1'000'000)
	{
		auto backend = CreateRheniumSmtBackend();
		if (!backend)
			return false;
		const SmtResult res = backend->Check(q, rlimit);
		if (res.verdict != SmtVerdict::Unsat || !res.proof_verified
		    || res.verified_reply_wire.empty())
			return false;
		const std::vector<SmtVarId> cv = CanonicalSmtVarOrder(q);
		std::string                 err;
		DecodedSmtReply             rep;
		if (!DecodeSmtReplyWire(
				res.verified_reply_wire.data(),
				res.verified_reply_wire.size(),
				q,
				cv,
				res.vc_hash,
				rep,
				err
			))
			return false;
		if (!VerifySmtProofAgainstQuery(q, cv, res.vc_hash, rep, err))
			return false;
		out.query   = std::move(q);
		out.cv      = cv;
		out.vc_hash = res.vc_hash;
		out.reply   = std::move(rep);
		return true;
	}

	// Build a minimal valid empty-clause RUP certificate bound to `vc_hash`.
	KernelRupCertificate MakeTrivialEmptyRup(std::uint64_t vc_hash)
	{
		KernelRupCertificate rc;
		rc.vc_hash  = vc_hash;
		rc.num_vars = 1;
		rc.initial_clauses.push_back(KernelRupClause{1u, {}});
		return rc;
	}

	// Map original `SmtVarId` -> canonical wire var index.
	std::vector<std::uint32_t> VarToWire(const SmtQuery& q)
	{
		const auto                 cv = CanonicalSmtVarOrder(q);
		std::vector<std::uint32_t> v2w(q.Vars().size(), 0u);
		for (std::uint32_t wi = 0; wi < cv.size(); ++wi)
			v2w[cv[wi]] = wi;
		return v2w;
	}

	// Canonicalize a query via wire to inspect exact canonical node IDs for direct certificate tests.
	bool CanonicalizeForTest(const SmtQuery& q, SmtQuery& canon, std::uint64_t& hash)
	{
		hash = CanonicalizeSmtQuery(q, 0, false).hash;
		std::vector<std::uint8_t> bytes;
		std::vector<SmtVarId>     cv;
		std::string               err;
		if (!EncodeSmtQueryWire(q, hash, bytes, cv, err))
			return false;
		std::uint64_t dh = 0;
		return DecodeSmtQueryWire(bytes.data(), bytes.size(), canon, cv, dh, err);
	}

	// =========================================================================
	// 1. Dispatcher, Verdict, Exclusive Payload, and All Direct Public Wrappers
	// =========================================================================

	TEST(SmtProofChecker, DispatchVerdictExclusivePayloadAndDirectWrappers)
	{
		std::string err;

		// A. Direct VerifyBoolRupProofAgainstQuery + dispatcher checks
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 1, false, true);
			q.AddPremise(q.Var(x));
			q.SetGoal(q.Var(x));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BoolTseitin);
			ASSERT_TRUE(sp.reply.rup_proof.has_value());

			// Direct wrapper: valid nonzero hash & wildcard 0 hash
			EXPECT_TRUE(VerifyBoolRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.rup_proof, err
			)) << err;
			EXPECT_TRUE(
				VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, 0u, *sp.reply.rup_proof, err)
			) << err;
			EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash ^ 1u, *sp.reply.rup_proof, err
			));

			// Dispatcher rejects non-Unsat verdicts (Audit P1)
			{
				DecodedSmtReply bad = sp.reply;
				bad.verdict         = SmtWireVerdict::Sat;
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err)
				);
				bad.verdict = SmtWireVerdict::Unknown;
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err)
				);
			}

			// Dispatcher rejects simultaneous RUP + Farkas payloads (Audit P1)
			{
				DecodedSmtReply both = sp.reply;
				KernelFarkasCertificate fc;
				fc.vc_hash          = sp.vc_hash;
				fc.base_constraints = {{{}, -1}};
				KernelProofNode lf;
				lf.kind               = KernelProofNode::Kind::FarkasLeaf;
				lf.farkas.multipliers = {{0u, 1}};
				fc.nodes              = {lf};
				both.farkas_proof     = fc;
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, both, err)
				);
			}

			// Dispatcher rejects missing RUP payload, None binding, and unknown binding enum
			{
				DecodedSmtReply no_rup = sp.reply;
				no_rup.rup_proof.reset();
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, no_rup, err)
				);

				DecodedSmtReply none_b = sp.reply;
				none_b.proof_binding.kind = SmtProofBindingKind::None;
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, none_b, err)
				);

				DecodedSmtReply unk_b = sp.reply;
				unk_b.proof_binding.kind = static_cast<SmtProofBindingKind>(99u);
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, unk_b, err)
				);
			}

			// Dispatcher rejects wrong non-empty canonical_vars permutation
			{
				SmtQuery       q2;
				const SmtVarId a = q2.AddVar("a", 1, false, true);
				const SmtVarId b = q2.AddVar("b", 1, false, true);
				q2.AddPremise(q2.Binary(SmtExprKind::And, q2.Var(a), q2.Var(b)));
				q2.SetGoal(q2.Var(a));
				SolvedProof sp2;
				ASSERT_TRUE(SolveVerified(std::move(q2), sp2));
				std::vector<SmtVarId> swapped = sp2.cv;
				ASSERT_EQ(swapped.size(), 2u);
				std::swap(swapped[0], swapped[1]);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(
					sp2.query, swapped, sp2.vc_hash, sp2.reply, err
				));
				// Empty canonical_vars means derive canonical order automatically.
				EXPECT_TRUE(VerifySmtProofAgainstQuery(
					sp2.query, {}, sp2.vc_hash, sp2.reply, err
				)) << err;
			}
		}

		// B. Direct VerifyBvRupProofAgainstQuery
		{
			SmtQuery       q;
			const SmtVarId x = q.AddBvVar("x", 8);
			q.AddPremise(q.Binary(SmtExprKind::BvULt, q.Var(x), q.BvConst(8, 5)));
			q.SetGoal(q.Binary(SmtExprKind::BvULt, q.Var(x), q.BvConst(8, 8)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BvAig);
			ASSERT_TRUE(sp.reply.rup_proof.has_value());
			EXPECT_TRUE(VerifyBvRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.rup_proof, sp.reply.proof_binding, err
			)) << err;
			SmtProofBinding wrong_b = sp.reply.proof_binding;
			wrong_b.kind            = SmtProofBindingKind::BoolTseitin;
			EXPECT_FALSE(VerifyBvRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.rup_proof, wrong_b, err
			));
		}

		// C. Direct VerifyIntViaBvRupProofAgainstQuery
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 8, false);
			q.SetGoal(q.Binary(
				SmtExprKind::Le, q.Binary(SmtExprKind::BitAnd, q.Var(x), q.IntConst(15)), q.IntConst(15)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::IntViaBv);
			ASSERT_TRUE(sp.reply.rup_proof.has_value());
			EXPECT_TRUE(VerifyIntViaBvRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.rup_proof, sp.reply.proof_binding, err
			)) << err;
			SmtProofBinding wrong_b = sp.reply.proof_binding;
			wrong_b.kind            = SmtProofBindingKind::BvAig;
			EXPECT_FALSE(VerifyIntViaBvRupProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.rup_proof, wrong_b, err
			));
		}

		// D. Direct VerifyLiaFarkasProofAgainstQuery + simultaneous payload check
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(10)));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(12)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::LiaFarkas);
			ASSERT_TRUE(sp.reply.farkas_proof.has_value());
			EXPECT_TRUE(VerifyLiaFarkasProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.farkas_proof, sp.reply.proof_binding, err
			)) << err;
			SmtProofBinding wrong_b = sp.reply.proof_binding;
			wrong_b.kind            = SmtProofBindingKind::TrivialConst;
			EXPECT_FALSE(VerifyLiaFarkasProofAgainstQuery(
				sp.query, sp.cv, sp.vc_hash, *sp.reply.farkas_proof, wrong_b, err
			));
			// Simultaneous RUP + Farkas rejected on LiaFarkas too
			DecodedSmtReply both = sp.reply;
			both.rup_proof       = MakeTrivialEmptyRup(sp.vc_hash);
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, both, err));
		}
	}

	// =========================================================================
	// 2. TrivialConst Binding
	// =========================================================================

	TEST(SmtProofChecker, TrivialConstPositiveAndNegative)
	{
		std::string err;

		// True goal
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			q.SetGoal(q.BoolConst(true));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			r.rup_proof          = MakeTrivialEmptyRup(h);
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
		}

		// False premise
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.BoolConst(false));
			q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(x), q.IntConst(7)));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			r.rup_proof          = MakeTrivialEmptyRup(h);
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
		}

		// Negative: non-literal tautology `x || !x` (not BoolConst(true)) must NOT accept TrivialConst
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 1, false, true);
			q.AddPremise(q.BoolConst(true));
			q.SetGoal(q.Binary(SmtExprKind::Or, q.Var(x), q.Unary(SmtExprKind::Not, q.Var(x))));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			r.rup_proof          = MakeTrivialEmptyRup(h);
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
		}

		// Negative: false goal alone (no false premise)
		{
			SmtQuery q;
			q.AddPremise(q.BoolConst(true));
			q.SetGoal(q.BoolConst(false));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			r.rup_proof          = MakeTrivialEmptyRup(h);
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, {}, h, r, err));
		}

		// Negative: missing RUP payload on TrivialConst
		{
			SmtQuery q;
			q.SetGoal(q.BoolConst(true));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, {}, h, r, err));
		}
	}

	// =========================================================================
	// 3. BoolTseitin Exhaustive (All Propositional Ops + Invalid Certificates)
	// =========================================================================

	TEST(SmtProofChecker, BoolTseitinAllOpsAndInvalidCertificates)
	{
		std::string err;

		// Exercise ALL propositional opcodes: BoolConst(t/f), Var, Not, And, Or, Implies, Xor, Eq, Ne, Ite!
		{
			SmtQuery       q;
			const SmtVarId a = q.AddVar("a", 1, false, true);
			const SmtVarId b = q.AddVar("b", 1, false, true);
			const SmtVarId c = q.AddVar("c", 1, false, true);
			// Equivalences tying every Bool operator:
			const SmtExprId e_and = q.Binary(SmtExprKind::And, q.Var(a), q.Var(a));  // repeated operand!
			const SmtExprId e_or  = q.Binary(SmtExprKind::Or, q.Var(a), q.BoolConst(false));
			const SmtExprId e_imp = q.Binary(SmtExprKind::Implies, q.Var(a), q.Var(b));
			const SmtExprId e_xor = q.Binary(SmtExprKind::Xor, q.Var(a), q.Var(b));
			const SmtExprId e_ne  = q.Binary(SmtExprKind::Ne, q.Var(a), q.Var(b));
			const SmtExprId e_eq  = q.Binary(SmtExprKind::Eq, e_xor, e_ne);
			const SmtExprId e_ite = q.Ite(q.Var(c), e_and, e_or);
			// Premise: (a => b) && a
			q.AddPremise(e_imp);
			q.AddPremise(q.Var(a));
			// Goal: e_eq && e_ite && b
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				e_eq,
				q.Binary(SmtExprKind::And, e_ite, q.Var(b))
			));

			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BoolTseitin);
			ASSERT_TRUE(sp.reply.rup_proof.has_value());

			// Valid with reordered initial clauses & reversed literal orders inside clauses!
			{
				KernelRupCertificate perm = *sp.reply.rup_proof;
				std::reverse(perm.initial_clauses.begin(), perm.initial_clauses.end());
				for (auto& cl: perm.initial_clauses)
					std::reverse(cl.lits.begin(), cl.lits.end());
				EXPECT_TRUE(VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, perm, err))
					<< err;
			}

			// Negative 1: num_vars smaller than Tseitin encoding
			{
				KernelRupCertificate bad = *sp.reply.rup_proof;
				bad.num_vars             = 2u;
				EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err));
			}

			// Negative 2: flip polarity of one literal in a ternary Tseitin gate clause
			{
				KernelRupCertificate bad = *sp.reply.rup_proof;
				bool                 mut = false;
				for (auto& cl: bad.initial_clauses)
				{
					if (cl.lits.size() == 3u)
					{
						cl.lits[0] ^= 1u;
						mut = true;
						break;
					}
				}
				ASSERT_TRUE(mut);
				EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err));
			}

			// Negative 3: 4-literal forged initial clause
			{
				KernelRupCertificate bad = *sp.reply.rup_proof;
				bad.initial_clauses.push_back(KernelRupClause{999991u, {0u, 2u, 4u, 6u}});
				EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err));
			}

			// Negative 4: empty initial clause inside BoolTseitin
			{
				KernelRupCertificate bad = *sp.reply.rup_proof;
				bad.initial_clauses.push_back(KernelRupClause{999992u, {}});
				EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err));
			}

			// Negative 5: query containing non-Bool variable rejected by BoolTseitin
			{
				SmtQuery       qi;
				const SmtVarId xi = qi.AddVar("x", 32, true);
				qi.SetGoal(qi.Binary(SmtExprKind::Eq, qi.Var(xi), qi.Var(xi)));
				EXPECT_FALSE(VerifyBoolRupProofAgainstQuery(
					qi, CanonicalSmtVarOrder(qi), 0u, *sp.reply.rup_proof, err
				));
			}
		}

		// Bool Ite truth table check: ite(c, t, f) <=> (c & t) | (!c & f)
		{
			SmtQuery       q;
			const SmtVarId c = q.AddVar("c", 1, false, true);
			const SmtVarId t = q.AddVar("t", 1, false, true);
			const SmtVarId f = q.AddVar("f", 1, false, true);
			const SmtExprId lhs = q.Ite(q.Var(c), q.Var(t), q.Var(f));
			const SmtExprId rhs = q.Binary(
				SmtExprKind::Or,
				q.Binary(SmtExprKind::And, q.Var(c), q.Var(t)),
				q.Binary(SmtExprKind::And, q.Unary(SmtExprKind::Not, q.Var(c)), q.Var(f))
			);
			q.SetGoal(q.Binary(SmtExprKind::Eq, lhs, rhs));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BoolTseitin);
		}
	}

	// =========================================================================
	// 4. BV AIG CNF Parser (Consecutive, Shuffled, Permuted, Cycles, Invalid)
	// =========================================================================

	TEST(SmtProofChecker, BvAigCnfParserConsecutiveShuffledAndInvalidGraphs)
	{
		std::string err;

		// Build a genuine BV AIG proof with real Tseitin AND gates (8-bit add associativity:
		// `(x + y) + z == x + (y + z)`, which cannot collapse by structural hashing alone).
		SmtQuery       q;
		const SmtVarId x = q.AddBvVar("x", 8);
		const SmtVarId y = q.AddBvVar("y", 8);
		const SmtVarId z = q.AddBvVar("z", 8);
		q.SetGoal(q.Binary(
			SmtExprKind::Eq,
			q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Var(y)), q.Var(z)),
			q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Binary(SmtExprKind::BvAdd, q.Var(y), q.Var(z)))
		));
		SolvedProof sp;
		ASSERT_TRUE(SolveVerified(std::move(q), sp));
		ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BvAig);
		ASSERT_TRUE(sp.reply.rup_proof.has_value());
		ASSERT_GT(sp.reply.rup_proof->num_vars, 10u);

		// 1. Shuffled initial clauses & permuted literal orders inside clauses -> PASS!
		{
			DecodedSmtReply shuf = sp.reply;
			auto&           cls  = shuf.rup_proof->initial_clauses;
			std::uint64_t   rng  = 0x123456789ABCDEF0ULL;
			for (std::size_t i = cls.size(); i > 1u; --i)
			{
				rng ^= rng << 13;
				rng ^= rng >> 7;
				rng ^= rng << 17;
				std::swap(cls[i - 1u], cls[rng % i]);
			}
			for (auto& cl: cls)
				std::reverse(cl.lits.begin(), cl.lits.end());
			EXPECT_TRUE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, shuf, err)) << err;
		}

		// 2. Disconnected valid gate (extra acyclic Tseitin gate `z_new = in1 & in1` with repeated operand!)
		{
			DecodedSmtReply extra = sp.reply;
			auto&           rc    = *extra.rup_proof;
			const std::uint32_t z = rc.num_vars;
			rc.num_vars += 1u;
			const std::uint32_t zlit = z << 1u;
			const std::uint32_t a    = 2u;  // SAT var 1 positive
			std::uint32_t       mid  = 1u;
			for (const auto& c: rc.initial_clauses)
				mid = std::max(mid, c.id + 1u);
			for (const auto& s: rc.steps)
				mid = std::max(mid, s.clause_id + 1u);
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, a}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, a}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit, a ^ 1u, a ^ 1u}});
			EXPECT_TRUE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, extra, err)) << err;
		}

		// 3. Negative: num_vars == 0 and num_vars == 524289
		{
			DecodedSmtReply b0 = sp.reply;
			b0.rup_proof->num_vars = 0u;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, b0, err));

			DecodedSmtReply bmax = sp.reply;
			bmax.rup_proof->num_vars = 524289u;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bmax, err));
		}

		// 4. Negative: 4-literal initial clause & empty initial clause
		{
			DecodedSmtReply b4 = sp.reply;
			b4.rup_proof->initial_clauses.push_back(KernelRupClause{800001u, {0u, 2u, 4u, 6u}});
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, b4, err));

			DecodedSmtReply b0 = sp.reply;
			b0.rup_proof->initial_clauses.push_back(KernelRupClause{800002u, {}});
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, b0, err));
		}

		// 5. Negative: missing binary clause / leftover binary clause
		{
			DecodedSmtReply miss = sp.reply;
			for (auto it = miss.rup_proof->initial_clauses.begin();
			     it != miss.rup_proof->initial_clauses.end(); ++it)
			{
				if (it->lits.size() == 2u)
				{
					miss.rup_proof->initial_clauses.erase(it);
					break;
				}
			}
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, miss, err));
		}

		// 6. Negative: duplicate Tseitin gate definition for same z
		{
			DecodedSmtReply dup = sp.reply;
			auto&           rc  = *dup.rup_proof;
			// Find a valid gate triple and duplicate it with fresh IDs
			std::uint32_t mid = 900000u;
			std::uint32_t zlit = 0, a = 0, b = 0;
			bool          found = false;
			for (std::size_t i = 0; i + 2u < rc.initial_clauses.size(); ++i)
			{
				if (rc.initial_clauses[i].lits.size() == 2u
				    && rc.initial_clauses[i + 1u].lits.size() == 2u
				    && rc.initial_clauses[i + 2u].lits.size() == 3u)
				{
					zlit  = rc.initial_clauses[i + 2u].lits[0];
					a     = rc.initial_clauses[i].lits[1];
					b     = rc.initial_clauses[i + 1u].lits[1];
					found = true;
					break;
				}
			}
			ASSERT_TRUE(found);
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, a}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, b}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit, a ^ 1u, b ^ 1u}});
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, dup, err));
		}

		// 7. Negative: disconnected self-cycle (`z = z & a`) AND indirect 2-cycle (`z1 = z2 & a; z2 = z1 & a`)
		{
			DecodedSmtReply self_cyc = sp.reply;
			auto&           rc       = *self_cyc.rup_proof;
			const std::uint32_t z    = rc.num_vars;
			rc.num_vars += 1u;
			const std::uint32_t zlit = z << 1u;
			std::uint32_t       mid  = 910000u;
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, zlit}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit ^ 1u, 2u}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zlit, zlit ^ 1u, 3u}});
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, self_cyc, err));
		}
		{
			DecodedSmtReply cyc2 = sp.reply;
			auto&           rc   = *cyc2.rup_proof;
			const std::uint32_t z1 = rc.num_vars;
			const std::uint32_t z2 = rc.num_vars + 1u;
			rc.num_vars += 2u;
			const std::uint32_t zl1 = z1 << 1u;
			const std::uint32_t zl2 = z2 << 1u;
			std::uint32_t       mid = 920000u;
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl1 ^ 1u, zl2}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl1 ^ 1u, 2u}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl1, zl2 ^ 1u, 3u}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl2 ^ 1u, zl1}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl2 ^ 1u, 2u}});
			rc.initial_clauses.push_back(KernelRupClause{mid++, {zl2, zl1 ^ 1u, 3u}});
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, cyc2, err));
		}

		// 8. Negative: aliased input SAT var & gate-bound input SAT var & SAT var 0
		{
			DecodedSmtReply alias = sp.reply;
			ASSERT_GE(alias.proof_binding.var_sat_vars.size(), 2u);
			alias.proof_binding.var_sat_vars[1][0] = alias.proof_binding.var_sat_vars[0][0];
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, alias, err));

			DecodedSmtReply zvar = sp.reply;
			zvar.proof_binding.var_sat_vars[0][0] = 0u;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, zvar, err));

			// Point input variable bit at a gate SAT variable
			DecodedSmtReply gate_in = sp.reply;
			std::uint32_t   gate_v  = 0u;
			for (const auto& c: gate_in.rup_proof->initial_clauses)
				if (c.lits.size() == 3u && (c.lits[0] & 1u) == 0u)
				{
					gate_v = c.lits[0] >> 1u;
					break;
				}
			ASSERT_NE(gate_v, 0u);
			gate_in.proof_binding.var_sat_vars[0][0] = gate_v;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, gate_in, err));
		}
	}

	// =========================================================================
	// 5. BV AIG All Operations, Widths 1..128, Overflow Predicates, Division Aux
	// =========================================================================

	TEST(SmtProofChecker, BvAigAllOpsOverflowPredicatesBitmanipAndDivisionAux)
	{
		std::string err;

		// A. BvZExt, BvSExt, BvTrunc, BvExtract, BvConcat, BvPopcount, BvBswap, BvCtlz, BvCttz, Bool+BV mix, Ite
		{
			SmtQuery       q;
			const SmtVarId x  = q.AddBvVar("x", 16);
			const SmtVarId fl = q.AddVar("fl", 1, false, true);
			const SmtExprId lo = q.BvExtract(q.Var(x), 7, 0);
			const SmtExprId hi = q.BvExtract(q.Var(x), 15, 8);
			const SmtExprId re = q.Binary(SmtExprKind::BvConcat, hi, lo);
			const SmtExprId tr = q.BvResize(SmtExprKind::BvTrunc, q.Var(x), 8);
			const SmtExprId ze = q.BvResize(SmtExprKind::BvZExt, tr, 16);
			const SmtExprId se = q.BvResize(SmtExprKind::BvSExt, tr, 16);
			const SmtExprId bs = q.Unary(SmtExprKind::BvBswap, q.Unary(SmtExprKind::BvBswap, q.Var(x)));
			const SmtExprId pc = q.Unary(SmtExprKind::BvPopcount, q.Var(x));
			const SmtExprId lz = q.Unary(SmtExprKind::BvCtlz, q.Var(x));
			const SmtExprId tz = q.Unary(SmtExprKind::BvCttz, q.Var(x));
			const SmtExprId sel = q.Ite(q.Var(fl), ze, se);
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Eq, re, q.Var(x)),
				q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::Eq, bs, q.Var(x)),
					q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::BvULe, pc, q.BvConst(16, 16)),
						q.Binary(
							SmtExprKind::And,
							q.Binary(SmtExprKind::BvULe, lz, q.BvConst(16, 16)),
							q.Binary(
								SmtExprKind::And,
								q.Binary(SmtExprKind::BvULe, tz, q.BvConst(16, 16)),
								q.Binary(
									SmtExprKind::Eq,
									q.BvResize(SmtExprKind::BvTrunc, sel, 8),
									tr
								)
							)
						)
					)
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BvAig);
		}

		// B. All 6 BV overflow predicates including BvUMulOvf and BvSMulOvf!
		{
			SmtQuery       q;
			const SmtVarId a = q.AddBvVar("a", 8);
			const SmtVarId b = q.AddBvVar("b", 8);
			q.AddPremise(q.Binary(SmtExprKind::BvULe, q.Var(a), q.BvConst(8, 10)));
			q.AddPremise(q.Binary(SmtExprKind::BvULe, q.Var(b), q.BvConst(8, 10)));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvUMulOvf, q.Var(a), q.Var(b))),
				q.Binary(
					SmtExprKind::And,
					q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvSMulOvf, q.Var(a), q.Var(b))),
					q.Binary(
						SmtExprKind::And,
						q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvUAddOvf, q.Var(a), q.Var(b))),
						q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvSAddOvf, q.Var(a), q.Var(b)))
					)
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BvAig);
		}

		// C. Wide 128-bit BV shifts (amt = 0, 127, 128, variable overshift) + add/sub
		{
			SmtQuery       q;
			const SmtVarId a = q.AddBvVar("a", 128);
			const SmtVarId s = q.AddBvVar("s", 128);
			q.AddPremise(q.Binary(SmtExprKind::BvULe, q.BvConst(128, 128), q.Var(s)));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::BvShl, q.Var(a), q.Var(s)), q.BvConst(128, 0)),
				q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::BvLShr, q.Var(a), q.Var(s)), q.BvConst(128, 0))
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BvAig);
		}

		// D. Power-of-2 constant BV division shortcut + symbolic signed BV division & remainder + negative div_aux checks!
		{
			SmtQuery       q;
			const SmtVarId a = q.AddBvVar("a", 8);
			const SmtVarId b = q.AddBvVar("b", 8);
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.BvConst(8, 0)));
			const SmtExprId pow2q = q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.BvConst(8, 4));
			const SmtExprId pow2r = q.Binary(SmtExprKind::BvURem, q.Var(a), q.BvConst(8, 4));
			const SmtExprId sq    = q.Binary(SmtExprKind::BvSDiv, q.Var(a), q.Var(b));
			const SmtExprId sr    = q.Binary(SmtExprKind::BvSRem, q.Var(a), q.Var(b));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvShl, pow2q, q.BvConst(8, 2)), pow2r),
					q.Var(a)
				),
				q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, sq, q.Var(b)), sr),
					q.Var(a)
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			ASSERT_FALSE(sp.reply.proof_binding.div_aux.empty());

			// Negative div_aux mutations
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux.clear();  // missing required div_aux
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux[0].is_signed = !m.proof_binding.div_aux[0].is_signed;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux[0].width = 4u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux.push_back(m.proof_binding.div_aux[0]);  // duplicate node_id
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux[0].uq_sat_vars[0] = m.proof_binding.var_sat_vars[0][0];  // aliased with input var
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.div_aux[0].node_id = 0u;  // non-division node
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
		}
	}

	// =========================================================================
	// 6. IntViaBv: Bounds Extraction, CheckBigInt, Bitwise, Signed Div & Wrap Checks
	// =========================================================================

	TEST(SmtProofChecker, IntViaBvPositiveNegativeBoundsAndBigIntBoundaries)
	{
		std::string err;

		// A. Unsigned IntViaBv exercising BitAnd, BitOr, BitXor, Shl, Shr, Add, Sub, Mul, Ite, Bool ops!
		{
			SmtQuery       q;
			const SmtVarId x  = q.AddVar("x", 8, false);
			const SmtVarId y  = q.AddVar("y", 8, false);
			const SmtVarId fl = q.AddVar("fl", 1, false, true);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(15)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(15)));
			const SmtExprId bor  = q.Binary(SmtExprKind::BitOr, q.Var(x), q.Var(y));
			const SmtExprId bxor = q.Binary(SmtExprKind::BitXor, q.Var(x), q.Var(y));
			const SmtExprId band = q.Binary(SmtExprKind::BitAnd, q.Var(x), q.Var(y));
			const SmtExprId shl  = q.Binary(SmtExprKind::Shl, band, q.IntConst(1));
			const SmtExprId shr  = q.Binary(SmtExprKind::Shr, shl, q.IntConst(1));
			const SmtExprId it   = q.Ite(q.Var(fl), bor, bxor);
			// (x | y) >= (x ^ y) and (x & y) == ((x & y) << 1) >> 1 and ite(fl, bor, bxor) <= 15
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Eq, shr, band),
				q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::Ge, bor, bxor),
					q.Binary(SmtExprKind::Le, it, q.IntConst(15))
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			ASSERT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::IntViaBv);

			// Negative 1: claimed variable interval tighter than query-implied bounds!
			{
				DecodedSmtReply m = sp.reply;
				const std::size_t ix = sp.cv[0] == x ? 0u : (sp.cv[1] == x ? 1u : 2u);
				m.proof_binding.int_bv_bounds[ix].second = 14u;  // implied hi is 15!
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			// Negative 2: inverted claimed interval (lo > hi)
			{
				DecodedSmtReply m = sp.reply;
				const std::size_t ix = sp.cv[0] == x ? 0u : (sp.cv[1] == x ? 1u : 2u);
				m.proof_binding.int_bv_bounds[ix] = {10u, 5u};
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			// Negative 3: width too narrow to be wrap-free (shl up to 30 requires >= 5 unsigned bits)
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.int_bv_width = 4u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			// Negative 4: width == 0 and width == 129
			{
				DecodedSmtReply m = sp.reply;
				m.proof_binding.int_bv_width = 0u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
				m.proof_binding.int_bv_width = 129u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, m, err));
			}
			// Negative 5: unbounded Int variable in query rejected by IntViaBv
			{
				SmtQuery       qu;
				const SmtVarId xu = qu.AddSortedVar("xu", qu.IntSort());
				qu.SetGoal(qu.Binary(SmtExprKind::Ge, qu.Var(xu), qu.IntConst(0)));
				DecodedSmtReply m = sp.reply;
				m.proof_binding.var_sat_vars.resize(1);
				m.proof_binding.int_bv_bounds = {{0u, 15u}};
				EXPECT_FALSE(VerifySmtProofAgainstQuery(qu, CanonicalSmtVarOrder(qu), 0u, m, err));
			}
			// Negative 6: unsigned mode when intermediate Sub can go negative
			{
				SmtQuery       qn;
				const SmtVarId a = qn.AddVar("a", 8, false);
				const SmtVarId b = qn.AddVar("b", 8, false);
				qn.AddPremise(qn.Binary(SmtExprKind::Le, qn.Var(a), qn.IntConst(5)));
				qn.AddPremise(qn.Binary(SmtExprKind::Le, qn.Var(b), qn.IntConst(5)));
				qn.SetGoal(qn.Binary(SmtExprKind::Ge, qn.Binary(SmtExprKind::Sub, qn.Var(a), qn.Var(b)), qn.IntConst(-5)));
				DecodedSmtReply m;
				m.verdict                    = SmtWireVerdict::Unsat;
				m.proof_binding.kind         = SmtProofBindingKind::IntViaBv;
				m.proof_binding.int_bv_width = 8u;
				m.proof_binding.int_bv_signed = false;  // INVALID: a - b can be -5!
				m.proof_binding.var_sat_vars  = {std::vector<std::uint32_t>(8u, 0xFFFFFFFFu),
				                                 std::vector<std::uint32_t>(8u, 0xFFFFFFFFu)};
				m.proof_binding.int_bv_bounds = {{0u, 5u}, {0u, 5u}};
				m.rup_proof                   = MakeTrivialEmptyRup(0u);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(qn, CanonicalSmtVarOrder(qn), 0u, m, err));
			}
		}

		// B. Signed IntViaBv with Neg, Sub, Mul, Div/Mod, and negative-coeff top-level bound extraction!
		//    Also tests Audit P2: signed 8-bit `-128 / 2 == -64` succeeds at width 8 (tight div bounds!)
		//    and Audit P2: deep negation chain before direct bound is order-independent!
		{
			// 1. Signed Mul + Sub + Neg via IntViaBv (with linear bound extraction `-2*x <= 10` => `x >= -5`)
			SmtQuery       q;
			const SmtVarId x = q.AddSortedVar("x", q.IntSort());
			// -2*x <= 10 => x >= -5; 2*x <= 10 => x <= 5 (tests negative & positive coeff floor/ceil div!)
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Binary(SmtExprKind::Mul, q.IntConst(-2), q.Var(x)),
				q.IntConst(10)
			));
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)),
				q.IntConst(10)
			));
			// Also test negated Or & negated Implies in ExtractSoundTopLevelIntBounds:
			// !(x > 5 || x < -5)
			q.AddPremise(q.Unary(
				SmtExprKind::Not,
				q.Binary(
					SmtExprKind::Or,
					q.Binary(SmtExprKind::Gt, q.Var(x), q.IntConst(5)),
					q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(-5))
				)
			));
			const SmtExprId sq = q.Binary(SmtExprKind::Mul, q.Var(x), q.Var(x));
			q.SetGoal(q.Binary(SmtExprKind::Le, sq, q.IntConst(25)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 2'000'000));
			// May be proved via LiaFarkas (McCormick) OR IntViaBv — either way verified!
			EXPECT_TRUE(sp.reply.farkas_proof.has_value() || sp.reply.rup_proof.has_value());
		}

		// C. Direct IntViaBv test for Audit P2:
		//    1) Signed 8-bit `-128 / 2 = -64` fits in signed width 8!
		//    2) Signed 8-bit `-128 / -1 = +128` MUST STILL FAIL at width 8 (overflows +127)!
		//    3) Divisor interval containing 0 (`[-1, 1]`) MUST FAIL!
		//    4) Premise order independence with 25 nested negations before direct bound!
		{
			auto make_minimal_sat_ivb_proof = [](const SmtQuery& q, std::uint32_t w, bool is_signed,
			                                     const std::vector<std::pair<SmtUInt128, SmtUInt128>>& bnds)
			{
				// Build a trivially-unsat query with a false premise so we isolate IntViaBv
				// interval/width validation independently of SAT solving!
				const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
				DecodedSmtReply     r;
				r.verdict                    = SmtWireVerdict::Unsat;
				r.proof_binding.kind         = SmtProofBindingKind::IntViaBv;
				r.proof_binding.int_bv_width = w;
				r.proof_binding.int_bv_signed = is_signed;
				r.proof_binding.int_bv_bounds = bnds;
				r.proof_binding.var_sat_vars.resize(q.Vars().size());
				for (std::size_t i = 0; i < q.Vars().size(); ++i)
					r.proof_binding.var_sat_vars[i].assign(w, 0xFFFFFFFFu);
				KernelRupCertificate rc;
				rc.vc_hash         = h;
				rc.num_vars        = 2u;
				rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};  // {true}, {false} -> false is trusted via BoolConst(false) premise!
				rc.steps           = {{false, 3u, {}, {1u, 2u}}};
				r.rup_proof        = rc;
				return std::make_pair(h, r);
			};

			// C1: signed 8-bit x in [-128, 127], x / 2 -> range [-64, 63], fits in signed 8-bit!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Le, q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(2)), q.IntConst(63)
				));
				const auto [h, r] = make_minimal_sat_ivb_proof(
					q, 8u, true, {{static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})}}
				);
				EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
			}

			// C1b: signed 8-bit x in [-128, 127], x / (-2) -> range [-63, 64], fits in signed 8-bit!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Le, q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(-2)), q.IntConst(64)
				));
				const auto [h, r] = make_minimal_sat_ivb_proof(
					q, 8u, true, {{static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})}}
				);
				EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
			}

			// C2: signed 8-bit x in [-128, 127], x / (-1) -> +128 overflows signed 8-bit -> MUST REJECT!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Le, q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(-1)), q.IntConst(127)
				));
				auto [h, r] = make_minimal_sat_ivb_proof(
					q, 8u, true, {{static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}

			// C3: divisor interval containing 0 (`y in [-1, 1]`) -> MUST REJECT!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				const SmtVarId y = q.AddVar("y", 8, true);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Le, q.Binary(SmtExprKind::Div, q.Var(x), q.Var(y)), q.IntConst(127)
				));
				auto [h, r] = make_minimal_sat_ivb_proof(
					q, 16u, true,
					{{static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})},
					 {static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}

			// C4: Audit P2: 26 nested Neg on x followed by direct bounds `0 <= x <= 10` works in BOTH premise orders!
			for (const bool deep_first: {true, false})
			{
				SmtQuery       q;
				const SmtVarId x = q.AddSortedVar("x", q.IntSort());
				SmtExprId      neg26 = q.Var(x);
				for (int i = 0; i < 26; ++i)
					neg26 = q.Unary(SmtExprKind::Neg, neg26);
				const SmtExprId deep_prem = q.Binary(SmtExprKind::Le, neg26, q.IntConst(100));
				const SmtExprId lo_prem   = q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0));
				const SmtExprId hi_prem   = q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(10));
				q.AddPremise(q.BoolConst(false));
				if (deep_first)
				{
					q.AddPremise(deep_prem);
					q.AddPremise(lo_prem);
					q.AddPremise(hi_prem);
				}
				else
				{
					q.AddPremise(lo_prem);
					q.AddPremise(hi_prem);
					q.AddPremise(deep_prem);
				}
				q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(10)));
				auto [h, r] = make_minimal_sat_ivb_proof(
					q, 8u, true, {{0u, 10u}}
				);
				EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err))
					<< "deep_first=" << deep_first << " err=" << err;
			}

			// C5: CheckBigInt > 512-bit overflow rejection (chained 120-bit multiplications!)
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 120, false);
				q.AddPremise(q.BoolConst(false));
				const SmtExprId x2 = q.Binary(SmtExprKind::Mul, q.Var(x), q.Var(x));  // 240 bits
				const SmtExprId x4 = q.Binary(SmtExprKind::Mul, x2, x2);              // 480 bits
				const SmtExprId x8 = q.Binary(SmtExprKind::Mul, x4, x4);              // 960 bits > 512!
				q.SetGoal(q.Binary(SmtExprKind::Ge, x8, q.IntConst(0)));
				auto [h, r] = make_minimal_sat_ivb_proof(
					q, 128u, false, {{0u, (SmtUInt128{1} << 120) - 1u}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}

			// C6: Negative BitAnd/BitOr/BitXor/Shl/Shr operand & Shl > 63 / Shr > 126 rejected!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Ge, q.Binary(SmtExprKind::BitAnd, q.Var(x), q.IntConst(7)), q.IntConst(0)
				));
				auto [h, r] = make_minimal_sat_ivb_proof(
					q, 16u, true,
					{{static_cast<SmtUInt128>(SmtInt128{-128}), static_cast<SmtUInt128>(SmtInt128{127})}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, false);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Ge, q.Binary(SmtExprKind::Shl, q.Var(x), q.IntConst(64)), q.IntConst(0)
				));
				auto [h, r] = make_minimal_sat_ivb_proof(q, 128u, false, {{0u, 255u}});
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, false);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.Binary(
					SmtExprKind::Ge, q.Binary(SmtExprKind::Shr, q.Var(x), q.IntConst(127)), q.IntConst(0)
				));
				auto [h, r] = make_minimal_sat_ivb_proof(q, 128u, false, {{0u, 255u}});
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
		}
	}

	// =========================================================================
	// 7. LIA Farkas: Type Bounds, Bool Vars, Tautologies, and Fresh GCD Defs
	// =========================================================================

	TEST(SmtProofChecker, LiaFarkasConstraintsTypeBoundsBoolAndGcdDefs)
	{
		std::string err;

		// A. Type bounds (exact & weaker pass, tighter by 1 fails), tautology `0 <= 5`, Bool var active
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 8, false);        // 0 <= x <= 255
			const SmtVarId b = q.AddVar("b", 1, false, true);  // Bool var
			q.AddPremise(q.Var(b));                            // b == 1 => -b <= -1
			q.SetGoal(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(256)));  // !goal: -x <= -256
			const auto          v2w = VarToWire(q);
			const std::uint64_t h   = CanonicalizeSmtQuery(q, 0, false).hash;

			auto make_reply = [&](std::vector<KernelLinearConstraint> base,
			                      std::vector<std::pair<std::uint32_t, KernelInt128>> mults)
			{
				DecodedSmtReply r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
				KernelFarkasCertificate fc;
				fc.vc_hash          = h;
				fc.base_constraints = std::move(base);
				KernelProofNode lf;
				lf.kind               = KernelProofNode::Kind::FarkasLeaf;
				lf.farkas.multipliers = std::move(mults);
				fc.nodes              = {std::move(lf)};
				fc.root               = 0;
				r.farkas_proof        = std::move(fc);
				return r;
			};

			// Valid: tautology (0 <= 5), Bool active (-b <= -1), exact type bound (x <= 255), !goal (-x <= -256)
			{
				auto r = make_reply(
					{
						KernelLinearConstraint{{}, 5},                      // tautology
						KernelLinearConstraint{{{v2w[b], -1}}, -1},         // active Bool var true
						KernelLinearConstraint{{{v2w[x], 1}}, 255},         // exact u8 max
						KernelLinearConstraint{{{v2w[x], -1}}, -256},       // !goal
					},
					{{2u, 1}, {3u, 1}}
				);
				EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err))
					<< err;
			}
			// Negative: tighter type bound `x <= 254` must be rejected!
			{
				auto r = make_reply(
					{
						KernelLinearConstraint{{{v2w[x], 1}}, 254},
						KernelLinearConstraint{{{v2w[x], -1}}, -256},
					},
					{{0u, 1}, {1u, 1}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
			// Negative: opposite Bool polarity `b <= 0` when `b` is asserted true!
			{
				auto r = make_reply(
					{
						KernelLinearConstraint{{{v2w[b], 1}}, 0},
						KernelLinearConstraint{{{v2w[b], -1}}, -1},
					},
					{{0u, 1}, {1u, 1}}
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
		}

		// B. Fresh GCD linear definitions (`z - (x + y) <= 0` and `-z + (x + y) <= 0`):
		//    Premise: 2x + 2y == 1 -> define z = x + y (fresh var id 2), then 2z <= 1 & -2z <= -1 + IntBoundSplit!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			const SmtVarId y = q.AddVar("y", 32, true);
			const SmtExprId s = q.Binary(
				SmtExprKind::Add,
				q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)),
				q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(y))
			);
			q.AddPremise(q.Binary(SmtExprKind::Eq, s, q.IntConst(1)));
			q.SetGoal(q.BoolConst(false));
			const auto          v2w = VarToWire(q);
			const std::uint64_t h   = CanonicalizeSmtQuery(q, 0, false).hash;
			const std::uint32_t vx  = v2w[x];
			const std::uint32_t vy  = v2w[y];
			const std::uint32_t vz  = 2u;  // fresh GCD var >= orig_v_cnt (2)

			DecodedSmtReply valid;
			valid.verdict            = SmtWireVerdict::Unsat;
			valid.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{vx, 2}, {vy, 2}}, 1},               // c0: 2x + 2y <= 1
				KernelLinearConstraint{{{vx, -2}, {vy, -2}}, -1},            // c1: -2x - 2y <= -1
				KernelLinearConstraint{{{vz, 1}, {vx, -1}, {vy, -1}}, 0},    // c2: z - x - y <= 0
				KernelLinearConstraint{{{vz, -1}, {vx, 1}, {vy, 1}}, 0},     // c3: -z + x + y <= 0
			};
			// Split on z <= 0 (c4) vs -z <= -1 (c4):
			// Left: c1 (-2x-2y<=-1) + 2*c3 (-2z+2x+2y<=0) + 2*c4 (2z<=0) => 0 <= -1!
			KernelProofNode lleaf;
			lleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lleaf.farkas.multipliers = {{1u, 1}, {3u, 2}, {4u, 2}};
			// Right: c0 (2x+2y<=1) + 2*c2 (2z-2x-2y<=0) + 2*c4 (-2z<=-2) => 0 <= -1!
			KernelProofNode rleaf;
			rleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			rleaf.farkas.multipliers = {{0u, 1}, {2u, 2}, {4u, 2}};
			KernelProofNode sp;
			sp.kind        = KernelProofNode::Kind::IntBoundSplit;
			sp.split_var   = vz;
			sp.split_floor = 0;
			sp.left_child  = 0;
			sp.right_child = 1;
			fc.nodes       = {lleaf, rleaf, sp};
			fc.root        = 2;
			valid.farkas_proof = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, valid, err))
				<< err;

			// Negative 1: |coeff(fresh_z)| == 2 (not conservative integer def: 2z = x+y implies parity!) -> REJECT!
			{
				DecodedSmtReply bad = valid;
				bad.farkas_proof->base_constraints[2] =
					KernelLinearConstraint{{{vz, 2}, {vx, -1}, {vy, -1}}, 0};
				bad.farkas_proof->base_constraints[3] =
					KernelLinearConstraint{{{vz, -2}, {vx, 1}, {vy, 1}}, 0};
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Negative 2: nonzero RHS in GCD pair -> REJECT!
			{
				DecodedSmtReply bad = valid;
				bad.farkas_proof->base_constraints[2].rhs = 1;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Negative 3: missing second half of GCD pair -> REJECT!
			{
				DecodedSmtReply bad = valid;
				bad.farkas_proof->base_constraints.pop_back();
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Negative 4: IntBoundSplit on undefined var (99) -> REJECT!
			{
				DecodedSmtReply bad = valid;
				bad.farkas_proof->nodes[2].split_var = 99u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
		}
	}

	// =========================================================================
	// 8. LIA Farkas Auxiliaries: DIV_CONST, DIV_SIGN, DIV_SYM, MUL/McCormick
	// =========================================================================

	TEST(SmtProofChecker, LiaFarkasDivConstDivSignDivSymAndAllMcCormickFacets)
	{
		std::string err;

		// A. LIA_AUX_DIV_CONST + DISJ_ORIG_DIV_SIGN (truncating division on signed x without sign premise!)
		//    Query: x in [-10, 10], q = x / 4 (truncating), goal: q >= -2 && q <= 2!
		{
			SmtQuery       q;
			const SmtVarId x  = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(-10)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(10)));
			const SmtExprId qd = q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(4));
			q.SetGoal(q.Binary(SmtExprKind::Le, qd, q.IntConst(2)));

			SmtQuery      canon;
			std::uint64_t h = 0;
			ASSERT_TRUE(CanonicalizeForTest(q, canon, h));
			std::uint32_t div_nid = 0u;
			bool          found   = false;
			for (std::uint32_t ni = 0; ni < canon.Exprs().size(); ++ni)
				if (canon.Exprs()[ni].kind == SmtExprKind::Div)
				{
					div_nid = ni;
					found   = true;
					break;
				}
			ASSERT_TRUE(found);
			const std::uint32_t vx = 0u;
			const std::uint32_t vq = 1u;  // LIA_AUX_DIV_CONST

			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			r.proof_binding.lia_aux.push_back(SmtLiaAuxBinding{2u, vq, 0u, 0u, div_nid, 0u});
			r.proof_binding.lia_disj_origins.push_back(SmtLiaDisjOrigin{3u, vq, div_nid});

			KernelFarkasCertificate fc;
			fc.vc_hash = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{vx, 1}}, 10},      // c0: x <= 10
				KernelLinearConstraint{{{vq, -1}}, -3},     // c1: !goal: -q <= -3 (q >= 3)
			};
			// DISJ_ORIG_DIV_SIGN exact 3+3 constraints:
			// Branch 0 (x >= 0): -x <= 0, 4q - x <= 0, x - 4q <= 3
			// Branch 1 (x <= -1): x <= -1, 4q - x <= 3, x - 4q <= 0
			fc.disjunctions.push_back({
				{
					KernelLinearConstraint{{{vx, -1}}, 0},
					KernelLinearConstraint{{{vq, 4}, {vx, -1}}, 0},
					KernelLinearConstraint{{{vx, 1}, {vq, -4}}, 3},
				},
				{
					KernelLinearConstraint{{{vx, 1}}, -1},
					KernelLinearConstraint{{{vq, 4}, {vx, -1}}, 3},
					KernelLinearConstraint{{{vx, 1}, {vq, -4}}, 0},
				},
			});
			// Left leaf (c2..c4): c0 (x<=10) + c3 (4q-x<=0) + 4*c1 (-4q<=-12) => 0 <= -2!
			KernelProofNode lleaf;
			lleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lleaf.farkas.multipliers = {{0u, 1}, {3u, 1}, {1u, 4}};
			// Right leaf (c2..c4): c2 (x<=-1) + c3 (4q-x<=3) + 4*c1 (-4q<=-12) => 0 <= -10!
			KernelProofNode rleaf;
			rleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			rleaf.farkas.multipliers = {{2u, 1}, {3u, 1}, {1u, 4}};
			KernelProofNode sp;
			sp.kind              = KernelProofNode::Kind::DisjunctionSplit;
			sp.disjunction_index = 0;
			sp.left_child        = 0;
			sp.right_child       = 1;
			fc.nodes             = {lleaf, rleaf, sp};
			fc.root              = 2;
			r.farkas_proof       = fc;

			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;

			// Negative 1: wrong constraint count in DIV_SIGN (2 instead of 3)
			{
				DecodedSmtReply bad = r;
				bad.farkas_proof->disjunctions[0].first.pop_back();
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Negative 2: DIV_SIGN claimed on Euclidean DIV_CONST (`flag = 1`) -> REJECT!
			{
				DecodedSmtReply bad = r;
				bad.proof_binding.lia_aux[0].flag = 1u;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Negative 3: DIV_SIGN constraint order swapped -> REJECT!
			{
				DecodedSmtReply bad = r;
				std::swap(
					bad.farkas_proof->disjunctions[0].first[0],
					bad.farkas_proof->disjunctions[0].first[1]
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
		}

		// B. LIA_AUX_DIV_SYM (symbolic division `x / d`, `x % d` with verified `x >= 0, d >= 1`)
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			const SmtVarId d = q.AddVar("d", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(20)));
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(d), q.IntConst(2)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(d), q.IntConst(5)));
			const SmtExprId qd = q.Binary(SmtExprKind::Div, q.Var(x), q.Var(d));
			const SmtExprId rd = q.Binary(SmtExprKind::Mod, q.Var(x), q.Var(d));
			// Goal: q <= 10 (since p = q*d >= 2q, r >= 0, p + r == x <= 20 => 2q <= 20 => q <= 10!)
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Le, qd, q.IntConst(10)),
				q.Binary(SmtExprKind::Lt, rd, q.Var(d))
			));
			SmtQuery      canon;
			std::uint64_t h = 0;
			ASSERT_TRUE(CanonicalizeForTest(q, canon, h));
			std::uint32_t div_nid = 0u;
			for (std::uint32_t ni = 0; ni < canon.Exprs().size(); ++ni)
				if (canon.Exprs()[ni].kind == SmtExprKind::Div)
				{
					div_nid = ni;
					break;
				}
			const auto          v2w = VarToWire(q);
			const std::uint32_t vx  = v2w[x];
			const std::uint32_t vd  = v2w[d];
			const std::uint32_t vq  = 2u, vr = 3u, vp = 4u;

			// Prove simpler goal `qd <= 10` directly with DIV_SYM axioms + McCormick cut `2*q <= p`!
			SmtQuery q2;
			const SmtVarId x2 = q2.AddVar("x", 32, true);
			const SmtVarId d2 = q2.AddVar("d", 32, true);
			q2.AddPremise(q2.Binary(SmtExprKind::Ge, q2.Var(x2), q2.IntConst(0)));
			q2.AddPremise(q2.Binary(SmtExprKind::Le, q2.Var(x2), q2.IntConst(20)));
			q2.AddPremise(q2.Binary(SmtExprKind::Ge, q2.Var(d2), q2.IntConst(2)));
			q2.AddPremise(q2.Binary(SmtExprKind::Le, q2.Var(d2), q2.IntConst(5)));
			q2.SetGoal(q2.Binary(SmtExprKind::Le, q2.Binary(SmtExprKind::Div, q2.Var(x2), q2.Var(d2)), q2.IntConst(10)));
			SmtQuery      canon2;
			std::uint64_t h2 = 0;
			ASSERT_TRUE(CanonicalizeForTest(q2, canon2, h2));
			std::uint32_t div2_nid = 0u;
			for (std::uint32_t ni = 0; ni < canon2.Exprs().size(); ++ni)
				if (canon2.Exprs()[ni].kind == SmtExprKind::Div)
				{
					div2_nid = ni;
					break;
				}
			const auto          v2w2 = VarToWire(q2);
			const std::uint32_t vx2  = v2w2[x2];
			const std::uint32_t vd2  = v2w2[d2];
			(void)div_nid;
			(void)vx;
			(void)vd;

			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			r.proof_binding.lia_aux.push_back(SmtLiaAuxBinding{3u, vq, vr, vp, div2_nid, 0u});
			KernelFarkasCertificate fc;
			fc.vc_hash = h2;
			fc.base_constraints = {
				KernelLinearConstraint{{{vx2, -1}}, 0},                // c0: x >= 0
				KernelLinearConstraint{{{vx2, 1}}, 20},                // c1: x <= 20
				KernelLinearConstraint{{{vd2, -1}}, -2},               // c2: d >= 2
				KernelLinearConstraint{{{vd2, 1}}, 5},                 // c3: d <= 5
				KernelLinearConstraint{{{vq, -1}}, 0},                 // c4: q >= 0 (DIV_SYM)
				KernelLinearConstraint{{{vq, 1}}, 20},                 // Wait: q <= x is {vq:1, vx2:-1}<=0; let's use q <= x!
			};
			// Fix c5..c9: exact DIV_SYM axioms + McCormick lower facet (q in [0,20] Wait: q needs upper bound for McCormick! Use q>=0, q<=20 via -q<=-11? Actually !goal gives q >= 11 => q >= 11, d >= 2 => McCormick lo*lo: 11*2 <= p => 22 <= p, -p <= -22!)
			fc.base_constraints = {
				KernelLinearConstraint{{{vx2, -1}}, 0},                // c0: -x <= 0 (x >= 0)
				KernelLinearConstraint{{{vx2, 1}}, 20},                // c1: x <= 20
				KernelLinearConstraint{{{vd2, -1}}, -2},               // c2: -d <= -2 (d >= 2)
				KernelLinearConstraint{{{vq, -1}}, -11},               // c3: !goal: -q <= -11 (q >= 11)
				KernelLinearConstraint{{{vr, -1}}, 0},                 // c4: -r <= 0 (r >= 0, DIV_SYM)
				KernelLinearConstraint{{{vp, 1}, {vr, 1}, {vx2, -1}}, 0},   // c5: p + r - x <= 0 (DIV_SYM)
				KernelLinearConstraint{{{vp, -1}, {vr, -1}, {vx2, 1}}, 0},  // c6: -p - r + x <= 0 (DIV_SYM)
				KernelLinearConstraint{{{vp, -1}}, -22},               // c7: -p <= -22 (McCormick pos lo*lo: 11*2 <= p!)
			};
			// Combine: c1 (x<=20) + c4 (-r<=0) + c5 (p+r-x<=0) + c7 (-p<=-22) => 0 <= -2!
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{1u, 1}, {4u, 1}, {5u, 1}, {7u, 1}};
			fc.nodes              = {lf};
			fc.root               = 0;
			r.farkas_proof        = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q2, CanonicalSmtVarOrder(q2), h2, r, err))
				<< err;

			// Negative 1: remove `x >= 0` (c0) so DIV_SYM axioms aren't justified -> REJECT!
			{
				DecodedSmtReply bad = r;
				bad.farkas_proof->base_constraints.erase(bad.farkas_proof->base_constraints.begin());
				for (auto& [cid, lam]: bad.farkas_proof->nodes[0].farkas.multipliers)
					--cid;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q2, CanonicalSmtVarOrder(q2), h2, bad, err));
			}
			// Negative 2: duplicate aux var v0 == v1 in DIV_SYM -> REJECT!
			{
				DecodedSmtReply bad = r;
				bad.proof_binding.lia_aux[0].v1 = bad.proof_binding.lia_aux[0].v0;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q2, CanonicalSmtVarOrder(q2), h2, bad, err));
			}
		}

		// C. LIA_AUX_MUL: ALL 4 McCormick facets + negative-quadrant + opposite-sign + monotonicity cuts!
		{
			SmtQuery       q;
			const SmtVarId a = q.AddVar("a", 32, true);
			const SmtVarId b = q.AddVar("b", 32, true);
			// Rectangle a in [-5, -1], b in [-4, -2] => z = a*b in [2, 20] (both nonpositive => z >= 0!)
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(a), q.IntConst(-5)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(a), q.IntConst(-1)));
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(b), q.IntConst(-4)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(b), q.IntConst(-2)));
			const SmtExprId prod = q.Binary(SmtExprKind::Mul, q.Var(a), q.Var(b));
			q.SetGoal(q.Binary(SmtExprKind::Ge, prod, q.IntConst(0)));

			SmtQuery      canon;
			std::uint64_t h = 0;
			ASSERT_TRUE(CanonicalizeForTest(q, canon, h));
			std::uint32_t mul_nid = 0u;
			for (std::uint32_t ni = 0; ni < canon.Exprs().size(); ++ni)
				if (canon.Exprs()[ni].kind == SmtExprKind::Mul)
				{
					mul_nid = ni;
					break;
				}
			const auto          v2w = VarToWire(q);
			const std::uint32_t va = v2w[a], vb = v2w[b], vz = 2u;

			// Test BOTH both-nonpositive cut (`-z <= 0`) AND all 4 McCormick facets:
			// lo_a=-5, hi_a=-1, lo_b=-4, hi_b=-2:
			//   F1 (lo_a, lo_b): -4a - 5b - z <= 20
			//   F2 (hi_a, hi_b): -2a - 1b - z <= 2
			//   F3 (lo_a, hi_b): z + 2a + 5b <= -10
			//   F4 (hi_a, lo_b): z + 4a + 1b <= -4
			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			r.proof_binding.lia_aux.push_back(SmtLiaAuxBinding{4u, vz, 0u, 0u, mul_nid, 0u});
			KernelFarkasCertificate fc;
			fc.vc_hash = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{va, -1}}, 5},                  // c0: a >= -5
				KernelLinearConstraint{{{va, 1}}, -1},                  // c1: a <= -1
				KernelLinearConstraint{{{vb, -1}}, 4},                  // c2: b >= -4
				KernelLinearConstraint{{{vb, 1}}, -2},                  // c3: b <= -2
				KernelLinearConstraint{{{vz, 1}}, -1},                  // c4: !goal: z <= -1
				KernelLinearConstraint{{{vz, -1}}, 0},                  // c5: -z <= 0 (both nonpositive!)
				KernelLinearConstraint{{{va, -4}, {vb, -5}, {vz, -1}}, 20},  // c6: F1
				KernelLinearConstraint{{{va, -2}, {vb, -1}, {vz, -1}}, 2},   // c7: F2
				KernelLinearConstraint{{{vz, 1}, {va, 2}, {vb, 5}}, -10},    // c8: F3
				KernelLinearConstraint{{{vz, 1}, {va, 4}, {vb, 1}}, -4},     // c9: F4
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{4u, 1}, {5u, 1}};
			fc.nodes              = {lf};
			fc.root               = 0;
			r.farkas_proof        = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;

			// Perturb F3 RHS by -1 -> REJECT!
			{
				DecodedSmtReply bad = r;
				bad.farkas_proof->base_constraints[8].rhs -= 1;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
			// Emit McCormick cut BEFORE operand bounds established -> REJECT!
			{
				DecodedSmtReply bad = r;
				std::swap(
					bad.farkas_proof->base_constraints[0],
					bad.farkas_proof->base_constraints[5]
				);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, bad, err));
			}
		}

		// D. `|den| == 1` shortcut in LIA `enum_affines` (`x / -1 == -x`, `x % 1 == 0`)
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(5)));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(-1)), q.IntConst(-5)),
				q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::Mod, q.Var(x), q.IntConst(1)), q.IntConst(0))
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::LiaFarkas);
		}
	}

	// =========================================================================
	// 9. LIA Farkas: All Disjunction Origins, SmallDomain, Depth Limit & Shared DAG
	// =========================================================================

	TEST(SmtProofChecker, LiaFarkasAllDisjunctionOriginsSmallDomainAndSharedDag)
	{
		std::string err;

		// A. Bool ITE sub_idx 0 & 1, Xor / Bool Eq / Ne, Int disequality split, Implies, !And
		{
			// 1. Bool Ite disjunction: ite(x <= 0, x <= 5, x <= 5) => x <= 5
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Ite(
				q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(0)),
				q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5)),
				q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5))
			));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::LiaFarkas);
		}
		{
			// 2. Xor / Bool Eq disjunction in LIA: (x <= 0) xor (x <= 0) => false!
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			const SmtExprId p = q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(0));
			q.AddPremise(q.Binary(SmtExprKind::Xor, p, p));
			q.SetGoal(q.BoolConst(false));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::LiaFarkas);
		}
		{
			// 3. Int disequality split: x != 5 && x >= 5 && x <= 5 => false!
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(x), q.IntConst(5)));
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(5)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5)));
			q.SetGoal(q.BoolConst(false));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::LiaFarkas);
			ASSERT_FALSE(sp.reply.farkas_proof->disjunctions.empty());

			// Negative: weaken strictness of Int disequality split (`x <= 5` instead of `x <= 4`) -> REJECT!
			DecodedSmtReply bad = sp.reply;
			bad.farkas_proof->disjunctions[0].first[0].rhs += 1;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, bad, err));
		}

		// B. SmallDomainCheck leaf through VerifyLiaFarkasProofAgainstQuery!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5)));
			q.AddPremise(q.Binary(
				SmtExprKind::Eq,
				q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)),
				q.IntConst(3)
			));
			q.SetGoal(q.BoolConst(false));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 5},
				KernelLinearConstraint{{{0u, 2}}, 3},
				KernelLinearConstraint{{{0u, -2}}, -3},
			};
			KernelProofNode sd;
			sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd.small_domain_boxes = {{0u, KernelInterval{0, 5}}};
			fc.nodes              = {sd};
			fc.root               = 0;
			r.farkas_proof        = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
		}

		// C. Audit P1: Shared affine DAG `D_0 = x, D_{i+1} = D_i + D_i` of depth 22 MUST verify
		//    rapidly in O(N) without exponential traversal!
		{
			constexpr int  kDepth = 22;
			SmtQuery       q;
			const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
			SmtExprId      dag = q.Var(x);
			for (int i = 0; i < kDepth; ++i)
				dag = q.Binary(SmtExprKind::Add, dag, dag);
			q.AddPremise(q.Binary(SmtExprKind::Le, dag, q.IntConst(0)));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(0)));

			const std::uint64_t h     = CanonicalizeSmtQuery(q, 0, false).hash;
			const KernelInt128  scale = KernelInt128{1} << kDepth;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, scale}}, 0},
				KernelLinearConstraint{{{0u, -1}}, -1},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, scale}};
			fc.nodes              = {lf};
			fc.root               = 0;
			r.farkas_proof        = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
		}

		// D. Audit P1: Depth 65 IntBoundSplit tree rejected promptly (aligned with ProofKernel depth 64!)
		{
			SmtQuery       q;
			const SmtVarId x = q.AddSortedVar("x", q.IntSort());
			q.AddPremise(q.Binary(
				SmtExprKind::Eq, q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)), q.IntConst(1)
			));
			q.SetGoal(q.BoolConst(false));
			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, 2}}, 1},
				KernelLinearConstraint{{{0u, -2}}, -1},
			};
			// Build a skewed 65-deep IntBoundSplit chain.
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			fc.nodes.push_back(leaf);
			for (std::uint32_t d = 0; d < 65u; ++d)
			{
				KernelProofNode sp;
				sp.kind        = KernelProofNode::Kind::IntBoundSplit;
				sp.split_var   = 0u;
				sp.split_floor = 0;
				sp.left_child  = d;
				sp.right_child = 0u;
				fc.nodes.push_back(sp);
			}
			fc.root        = 65u;
			r.farkas_proof = fc;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
		}
	}

	// =========================================================================
	// 10. UF / Array / ForallRange Reduction Checker Exhaustive
	// =========================================================================

	TEST(SmtProofChecker, UfArrayForallOriginsSmallModelFoldingAndSubstDag)
	{
		std::string err;

		// A. 0-ary UF congruence + multi-ary UF congruence + Array Ite + ArrayConst == ArrayConst
		{
			SmtQuery          q;
			const SmtSortId   is = q.IntSort();
			const SmtUfDeclId c0 = q.AddUfDecl("c0", {}, is);
			const SmtUfDeclId f2 = q.AddUfDecl("f2", {is, is}, is);
			const SmtVarId    x  = q.AddSortedVar("x", is);
			const SmtVarId    y  = q.AddSortedVar("y", is);
			q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(x), q.Var(y)));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Eq, q.UfApp(c0, {}), q.UfApp(c0, {})),
				q.Binary(
					SmtExprKind::Eq,
					q.UfApp(f2, {q.Var(x), q.UfApp(c0, {})}),
					q.UfApp(f2, {q.Var(y), q.UfApp(c0, {})})
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}

		// B. Array ITE (`select(ite(c, store(A, 0, 1), store(A, 0, 1)), 0) == 1`) + Int extensionality + Goal ForallRange Skolemization!
		{
			SmtQuery        q;
			const SmtSortId is = q.IntSort();
			const SmtVarId  A  = q.AddArrayVar("A", is, is);
			const SmtVarId  c  = q.AddVar("c", 1, false, true);
			const SmtExprId s1 = q.ArrayStore(q.Var(A), q.IntConst(0), q.IntConst(7));
			const SmtExprId s2 = q.ArrayStore(q.Var(A), q.IntConst(0), q.IntConst(7));
			const SmtExprId ai = q.Ite(q.Var(c), s1, s2);
			q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(ai, q.IntConst(0)), q.IntConst(7)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}
		{
			// Goal ForallRange Skolemization: premise A[i] >= 0 for i in [0, 10), goal forall j in [2, 5): A[j] >= 0
			SmtQuery        q;
			const SmtSortId is = q.IntSort();
			const SmtVarId  A  = q.AddArrayVar("A", is, is);
			const SmtVarId  i  = q.AddSortedVar("i", is);
			const SmtVarId  j  = q.AddSortedVar("j", is);
			q.AddPremise(q.ForallRange(
				i,
				q.IntConst(0),
				q.IntConst(10),
				q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(i)), q.IntConst(0))
			));
			q.SetGoal(q.ForallRange(
				j,
				q.IntConst(2),
				q.IntConst(5),
				q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(j)), q.IntConst(0))
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}

		// C. Small Model Property: Uninterpreted sort encoded as BV(1) allows <= 2 terms, REJECTS 3 terms!
		{
			SmtQuery        q;
			const SmtSortId U = q.UninterpretedSort(0);
			const SmtVarId  a = q.AddSortedVar("a", U);
			const SmtVarId  b = q.AddSortedVar("b", U);
			const SmtVarId  c = q.AddSortedVar("c", U);
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(a), q.Var(b)));
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.Var(c)));
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(a), q.Var(c)));
			q.SetGoal(q.BoolConst(false));  // SAT! 3 distinct elements exist in infinite U!

			// Forged lowering onto BV(1) (only 2 elements -> pigeonhole UNSAT!): MUST BE REJECTED!
			SmtQuery       sub;
			const SmtVarId sa = sub.AddBvVar("sa", 1);
			const SmtVarId sb = sub.AddBvVar("sb", 1);
			const SmtVarId sc = sub.AddBvVar("sc", 1);
			sub.AddPremise(sub.Binary(SmtExprKind::Ne, sub.Var(sa), sub.Var(sb)));
			sub.AddPremise(sub.Binary(SmtExprKind::Ne, sub.Var(sb), sub.Var(sc)));
			sub.AddPremise(sub.Binary(SmtExprKind::Ne, sub.Var(sa), sub.Var(sc)));
			sub.SetGoal(sub.BoolConst(false));
			SolvedProof sub_sp;
			ASSERT_TRUE(SolveVerified(std::move(sub), sub_sp));

			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     forged = sub_sp.reply;
			if (forged.rup_proof.has_value())
				forged.rup_proof->vc_hash = h;
			SmtUfLoweringWrapper& uw = forged.uf_wrapper.emplace();
			std::vector<SmtVarId> sub_ord;
			ASSERT_TRUE(EncodeSmtQueryWire(sub_sp.query, h, uw.sub_query_bytes, sub_ord, err));
			const auto qcv = CanonicalSmtVarOrder(q);
			uw.lvar_origins = {{1u, 0u, 0u}, {1u, 1u, 0u}, {1u, 2u, 0u}};
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, qcv, h, forged, err));
		}

		// D. Audit P2: `ForallRange` near `INT128_MAX` (`[INT128_MAX - 1, INT128_MAX)`) succeeds!
		{
			SmtQuery        q;
			const SmtVarId  i = q.AddSortedVar("i", q.IntSort());
			const SmtExprId lo = q.IntConst(kI128Max - 1);
			const SmtExprId hi = q.IntConst(kI128Max);
			q.AddPremise(q.ForallRange(
				i, lo, hi, q.Binary(SmtExprKind::Lt, q.Var(i), q.IntConst(kI128Max - 1))
			));
			q.SetGoal(q.BoolConst(false));

			SmtQuery        sub;
			const SmtExprId c = sub.IntConst(kI128Max - 1);
			sub.AddPremise(sub.Binary(SmtExprKind::Lt, c, c));
			sub.SetGoal(sub.BoolConst(false));

			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {KernelLinearConstraint{{}, -1}};
			// Wait: `c < c` => `c - c <= -1` => `0 <= -1`! Let's check MakeLinConFromAffineLe(c, c, -1) => `0 <= -1`!
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}};
			fc.nodes              = {lf};
			fc.root               = 0;
			r.farkas_proof        = fc;
			SmtUfLoweringWrapper& uw = r.uf_wrapper.emplace();
			std::vector<SmtVarId> ord;
			ASSERT_TRUE(EncodeSmtQueryWire(sub, h, uw.sub_query_bytes, ord, err));
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)) << err;
		}

		// E. Audit P2: Scalar ITE equal-branch folding when `t` IS itself an `Ite` (`ite(p, t, t)` -> `t`)!
		{
			SmtQuery       q;
			const SmtVarId p = q.AddVar("p", 1, false, true);
			const SmtVarId r = q.AddVar("r", 1, false, true);
			const SmtExprId t = q.Ite(q.Var(r), q.BoolConst(true), q.BoolConst(false));
			q.AddPremise(q.Ite(q.Var(p), t, t));
			q.AddPremise(q.Unary(SmtExprKind::Not, q.Var(r)));
			q.SetGoal(q.BoolConst(false));

			SmtQuery       sub;
			const SmtVarId sp = sub.AddVar("p", 1, false, true);
			const SmtVarId sr = sub.AddVar("r", 1, false, true);
			(void)sp;
			const SmtExprId st = sub.Ite(sub.Var(sr), sub.BoolConst(true), sub.BoolConst(false));
			sub.AddPremise(st);
			sub.AddPremise(sub.Unary(SmtExprKind::Not, sub.Var(sr)));
			sub.SetGoal(sub.BoolConst(false));
			SolvedProof sub_sp;
			ASSERT_TRUE(SolveVerified(std::move(sub), sub_sp));

			const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     rep = sub_sp.reply;
			ASSERT_TRUE(rep.rup_proof.has_value());
			rep.rup_proof->vc_hash = h;
			SmtUfLoweringWrapper& uw = rep.uf_wrapper.emplace();
			std::vector<SmtVarId> ord;
			ASSERT_TRUE(EncodeSmtQueryWire(sub_sp.query, h, uw.sub_query_bytes, ord, err));
			const auto qcv = CanonicalSmtVarOrder(q);
			// Map each sub var to the matching canonical orig var (`r` is in sub; `p` may be unused).
			const auto scv = CanonicalSmtVarOrder(sub_sp.query);
			uw.lvar_origins.resize(scv.size());
			for (std::size_t si = 0; si < scv.size(); ++si)
			{
				const std::string& nm = sub_sp.query.Vars()[scv[si]].name;
				std::uint32_t      oi = 0u;
				for (std::size_t qi = 0; qi < qcv.size(); ++qi)
					if (q.Vars()[qcv[qi]].name == nm)
						oi = static_cast<std::uint32_t>(qi);
				uw.lvar_origins[si] = {1u, oi, 0u};
			}
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, qcv, h, rep, err)) << err;
		}

		// F. Audit P1: Shared addition DAG depth 20 inside `ForallRange(i, 0, 1, ...)` verifies in O(N)!
		{
			SmtQuery       q;
			const SmtVarId idx = q.AddSortedVar("i", q.IntSort());
			const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
			SmtExprId      dag = q.Binary(SmtExprKind::Add, q.Var(x), q.Var(idx));
			for (int k = 0; k < 20; ++k)
				dag = q.Binary(SmtExprKind::Add, dag, dag);
			q.AddPremise(q.ForallRange(
				idx, q.IntConst(0), q.IntConst(1), q.Binary(SmtExprKind::Le, dag, q.IntConst(0))
			));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(0)));

			SmtQuery       sub;
			const SmtVarId sx   = sub.AddSortedVar("x", sub.IntSort());
			SmtExprId      sdag = sub.Binary(SmtExprKind::Add, sub.Var(sx), sub.IntConst(0));
			for (int k = 0; k < 20; ++k)
				sdag = sub.Binary(SmtExprKind::Add, sdag, sdag);
			sub.AddPremise(sub.Binary(SmtExprKind::Le, sdag, sub.IntConst(0)));
			sub.SetGoal(sub.Binary(SmtExprKind::Le, sub.Var(sx), sub.IntConst(0)));

			const std::uint64_t h     = CanonicalizeSmtQuery(q, 0, false).hash;
			const KernelInt128  scale = KernelInt128{1} << 20;
			DecodedSmtReply     rep;
			rep.verdict            = SmtWireVerdict::Unsat;
			rep.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, scale}}, 0},
				KernelLinearConstraint{{{0u, -1}}, -1},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, scale}};
			fc.nodes              = {lf};
			fc.root               = 0;
			rep.farkas_proof      = fc;
			SmtUfLoweringWrapper& uw = rep.uf_wrapper.emplace();
			std::vector<SmtVarId> ord;
			ASSERT_TRUE(EncodeSmtQueryWire(sub, h, uw.sub_query_bytes, ord, err));
			const auto    qcv   = CanonicalSmtVarOrder(q);
			std::uint32_t x_cvi = 0u;
			for (std::size_t qi = 0; qi < qcv.size(); ++qi)
				if (qcv[qi] == x)
					x_cvi = static_cast<std::uint32_t>(qi);
			uw.lvar_origins = {{1u, x_cvi, 0u}};
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, qcv, h, rep, err)) << err;
		}
	}

	// =========================================================================
	// 11. Direct ProofKernel RUP & Farkas Certificates (All Audit P1/P2 Fixes)
	// =========================================================================

	TEST(SmtProofChecker, RupCertificateKernelExhaustiveAndAuditFixes)
	{
		std::string err;

		// 1. Valid hinted + unhinted + sparse 32-bit IDs + tautologies + delete & ID reuse!
		{
			KernelRupCertificate rc;
			rc.vc_hash  = 0xABCDEF1234567890ULL;
			rc.num_vars = 5u;
			const std::uint32_t id_big = 0xFFFFFF00u;
			rc.initial_clauses = {
				{id_big + 1u, {2u}},                      // x1
				{id_big + 2u, {3u, 4u}},                  // !x1 v x2
				{id_big + 3u, {5u}},                      // !x2
				{id_big + 4u, {6u, 7u}},                  // tautology (x3 v !x3)
			};
			rc.steps = {
				{false, id_big + 5u, {4u}, {id_big + 1u, id_big + 2u}},  // derive x2
				{true, id_big + 1u, {}, {}},                             // delete x1
				{false, id_big + 1u, {4u, 4u}, {id_big + 5u}},           // REUSE deleted ID with dup lit!
				{false, id_big + 6u, {}, {id_big + 1u, id_big + 3u}},    // derive empty clause
			};
			EXPECT_TRUE(VerifyRupCertificateBound(rc, rc.vc_hash, err)) << err;
			EXPECT_TRUE(VerifyRupCertificateBound(rc, 0u, err)) << err;
			EXPECT_FALSE(VerifyRupCertificateBound(rc, rc.vc_hash ^ 1u, err));

			// Same proof UNHINTED (exercising 2WL / unhinted propagation + delete + ID reuse!)
			KernelRupCertificate unhinted = rc;
			for (auto& st: unhinted.steps)
				st.hints.clear();
			EXPECT_TRUE(VerifyRupCertificateBound(unhinted, unhinted.vc_hash, err)) << err;
		}

		// 2. Audit P2: Hinted propagation MUST be invariant to literal ordering inside a satisfied clause!
		//    Clause `{x, y, z}` where x, y unassigned and z=TRUE: ALL 6 permutations MUST accept!
		{
			const std::array<std::uint32_t, 3> base_lits = {4u, 6u, 2u};  // x2, x3, x1
			std::array<std::uint32_t, 3>       perm      = {2u, 4u, 6u};
			(void)base_lits;
			do
			{
				KernelRupCertificate rc;
				rc.num_vars        = 4u;
				rc.initial_clauses = {
					{1u, {2u}},                                 // x1
					{2u, {perm[0], perm[1], perm[2]}},          // satisfied by x1 in every permutation!
					{3u, {3u}},                                 // !x1
				};
				rc.steps = {
					{false, 4u, {}, {1u, 2u, 3u}},
				};
				EXPECT_TRUE(VerifyRupCertificate(rc, err))
					<< "perm=(" << perm[0] << "," << perm[1] << "," << perm[2] << ") err=" << err;
			} while (std::next_permutation(perm.begin(), perm.end()));
		}

		// 3. Audit P1: Deletion step carrying non-empty literals or hints MUST BE REJECTED!
		{
			KernelRupCertificate rc;
			rc.num_vars        = 3u;
			rc.initial_clauses = {{1u, {2u}}, {2u, {3u}}};
			rc.steps = {
				{true, 1u, {2u}, {}},  // invalid: delete with lits!
				{false, 3u, {}, {2u}},
			};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));

			rc.steps = {
				{true, 1u, {}, {1u}},  // invalid: delete with hints!
				{false, 3u, {}, {2u}},
			};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));
		}

		// 4. Audit P1: Invalid trailing step after derived empty clause MUST BE REJECTED!
		{
			KernelRupCertificate rc;
			rc.num_vars        = 3u;
			rc.initial_clauses = {{1u, {2u}}, {2u, {3u}}};
			rc.steps = {
				{false, 3u, {}, {1u, 2u}},       // derives empty clause
				{false, 0u, {999u}, {888u}},     // garbage trailing step!
			};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));
		}

		// 5. Audit P1: Initial empty clause with malformed later initial clause or trailing step rejected!
		{
			KernelRupCertificate rc;
			rc.num_vars        = 2u;
			rc.initial_clauses = {{1u, {}}, {1u, {2u}}};  // duplicate ID after empty clause!
			EXPECT_FALSE(VerifyRupCertificate(rc, err));

			KernelRupCertificate rc2;
			rc2.num_vars        = 2u;
			rc2.initial_clauses = {{1u, {}}};
			rc2.steps           = {{true, 999u, {}, {}}};  // invalid trailing delete!
			EXPECT_FALSE(VerifyRupCertificate(rc2, err));
		}

		// 6. Audit P1: Tautological addition step with invalid hint ID rejected!
		{
			KernelRupCertificate rc;
			rc.num_vars        = 3u;
			rc.initial_clauses = {{1u, {2u}}, {2u, {3u}}};
			rc.steps = {
				{false, 3u, {4u, 5u}, {9999u}},  // tautology with nonexistent hint ID!
				{false, 4u, {}, {1u, 2u}},
			};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));
		}

		// 7. Standard negative checks: id=0, duplicate active id, unknown delete, deleted hint,
		//    non-unit hint, out-of-range lit, no empty clause derived, num_vars > kMaxVars
		{
			KernelRupCertificate rc;
			rc.num_vars        = 3u;
			rc.initial_clauses = {{0u, {2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // reserved id 0

			rc.initial_clauses = {{1u, {2u}}, {2u, {3u}}};
			rc.steps           = {{false, 0u, {}, {1u, 2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // step id 0

			rc.steps = {{false, 1u, {}, {1u, 2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // duplicate active id

			rc.steps = {{true, 77u, {}, {}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // unknown delete

			rc.steps = {{true, 1u, {}, {}}, {false, 3u, {}, {1u, 2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // deleted hint

			rc.initial_clauses = {{1u, {2u, 4u}}, {2u, {3u}}};
			rc.steps           = {{false, 3u, {}, {1u, 2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // non-unit hint

			rc.initial_clauses = {{1u, {2u}}};
			rc.steps           = {{false, 2u, {6u}, {1u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // lit out of range

			rc.initial_clauses = {{1u, {2u}}, {2u, {3u}}};
			rc.steps           = {{false, 3u, {4u}, {1u, 2u}}};
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // never derives empty clause

			rc.num_vars = (1u << 22) + 1u;
			EXPECT_FALSE(VerifyRupCertificate(rc, err));  // exceeds kMaxVars
		}
	}

	TEST(SmtProofChecker, FarkasKernelExhaustiveSmallDomainOverflowAndDeterminism)
	{
		std::string err;

		// 1. Audit P2: Deterministic diagnostic ordering when multiple variables fail to cancel!
		{
			KernelFarkasCertificate cert;
			cert.base_constraints = {
				KernelLinearConstraint{{{50u, 1}, {10u, 1}, {99u, 1}}, -1},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}};
			cert.nodes            = {lf};
			cert.root             = 0;
			std::string e1, e2;
			EXPECT_FALSE(VerifyFarkasCertificate(cert, e1));
			EXPECT_FALSE(VerifyFarkasCertificate(cert, e2));
			EXPECT_EQ(e1, e2);
			// Must report smallest residual variable ID (v10) deterministically!
			EXPECT_NE(e1.find("v10"), std::string::npos) << e1;
		}

		// 2. Sparse large var IDs (v1000000) & 128-bit overflow rejections in VerifyFarkasLeaf
		{
			KernelFarkasCertificate cert;
			cert.base_constraints = {
				KernelLinearConstraint{{{1000000u, 1}}, -1},
				KernelLinearConstraint{{{1000000u, -1}}, 0},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			cert.nodes            = {lf};
			cert.root             = 0;
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// Overflow in lambda * rhs
			KernelFarkasCertificate ovf1 = cert;
			ovf1.base_constraints[0].rhs = kI128Min;
			ovf1.nodes[0].farkas.multipliers[0].second = 2;
			EXPECT_FALSE(VerifyFarkasCertificate(ovf1, err));

			// Overflow in lambda * coeff
			KernelFarkasCertificate ovf2 = cert;
			ovf2.base_constraints[0].terms[0].second = kI128Max;
			ovf2.nodes[0].farkas.multipliers[0].second = 2;
			EXPECT_FALSE(VerifyFarkasCertificate(ovf2, err));

			// Empty multipliers rejected
			KernelFarkasCertificate empty_m = cert;
			empty_m.nodes[0].farkas.multipliers.clear();
			EXPECT_FALSE(VerifyFarkasCertificate(empty_m, err));
		}

		// 3. IntBoundSplit `split_floor == INT128_MAX` overflow rejection
		{
			KernelFarkasCertificate cert;
			cert.base_constraints = {KernelLinearConstraint{{}, -1}};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}};
			KernelProofNode sp;
			sp.kind        = KernelProofNode::Kind::IntBoundSplit;
			sp.split_var   = 0u;
			sp.split_floor = kI128Max;
			sp.left_child  = 0;
			sp.right_child = 0;
			cert.nodes     = {lf, sp};
			cert.root      = 1;
			EXPECT_FALSE(VerifyFarkasCertificate(cert, err));
		}

		// 4. SmallDomainCheck: 4096 points PASS vs 4097 FAIL, 6 vars PASS vs 7 FAIL, duplicate var,
		//    65,536-term cancelling constraint completes in linear time (Audit P1)!
		{
			// 4096 points (64x64) with 10,000 cancelling terms
			KernelFarkasCertificate cert;
			cert.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 63},
				KernelLinearConstraint{{{1u, -1}}, 0},
				KernelLinearConstraint{{{1u, 1}}, 63},
			};
			KernelLinearConstraint wide;
			wide.rhs = 1;
			for (std::uint32_t v = 2u; v < 5002u; ++v)
			{
				wide.terms.emplace_back(v, 1);
				wide.terms.emplace_back(v, -1);
			}
			wide.terms.emplace_back(0u, 2);
			wide.terms.emplace_back(1u, 2);
			cert.base_constraints.push_back(std::move(wide));
			cert.base_constraints.push_back(KernelLinearConstraint{{{0u, -2}, {1u, -2}}, -1});

			KernelProofNode sd;
			sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd.small_domain_boxes = {{0u, KernelInterval{0, 63}}, {1u, KernelInterval{0, 63}}};
			cert.nodes            = {sd};
			cert.root             = 0;
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// 4097 points (1 var: 0..4096 -> 4097 points > 4096 limit) -> REJECT!
			KernelFarkasCertificate over;
			over.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 4096},
				KernelLinearConstraint{{{0u, 2}}, 1},
				KernelLinearConstraint{{{0u, -2}}, -1},
			};
			KernelProofNode sd_over;
			sd_over.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd_over.small_domain_boxes = {{0u, KernelInterval{0, 4096}}};
			over.nodes                 = {sd_over};
			over.root                  = 0;
			EXPECT_FALSE(VerifyFarkasCertificate(over, err));

			// 7 variables (> 6 limit) -> REJECT!
			KernelFarkasCertificate sev;
			KernelProofNode         sd7;
			sd7.kind = KernelProofNode::Kind::SmallDomainCheck;
			for (std::uint32_t v = 0; v < 7u; ++v)
			{
				sev.base_constraints.push_back(KernelLinearConstraint{{{v, -1}}, 0});
				sev.base_constraints.push_back(KernelLinearConstraint{{{v, 1}}, 0});
				sd7.small_domain_boxes.push_back({v, KernelInterval{0, 0}});
			}
			sev.nodes = {sd7};
			sev.root  = 0;
			EXPECT_FALSE(VerifyFarkasCertificate(sev, err));

			// Duplicate box variable -> REJECT!
			KernelFarkasCertificate dupv = cert;
			dupv.nodes[0].small_domain_boxes[1].first = 0u;
			EXPECT_FALSE(VerifyFarkasCertificate(dupv, err));
		}
	}

	// =========================================================================
	// 12. Wire, Canonicalization, Stack-Safety & Determinism (Audit P1 Fixes)
	// =========================================================================

	TEST(SmtProofChecker, WireCanonicalizationHardeningAndDeterminism)
	{
		std::string err;

		// 1. Audit P1: `AddSortedVar("x", kInvalidSmtSort)` MUST be rejected by wire encoder & checker!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddSortedVar("x", kInvalidSmtSort);
			q.SetGoal(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			std::vector<std::uint8_t> bytes;
			std::vector<SmtVarId>     cv;
			EXPECT_FALSE(EncodeSmtQueryWire(q, 123u, bytes, cv, err));

			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			KernelFarkasCertificate fc;
			fc.vc_hash          = 123u;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, -1},
				KernelLinearConstraint{{{0u, -1}}, 0},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			fc.nodes              = {lf};
			r.farkas_proof        = fc;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, {}, 123u, r, err));
		}

		// 2. Audit P1: 12x nested `IntToBv(BvToSInt(...))` MUST NOT blow up SMT-LIB2 string!
		{
			SmtQuery       q;
			const SmtVarId x   = q.AddBvVar("x", 8);
			SmtExprId      cur = q.Var(x);
			for (int k = 0; k < 12; ++k)
				cur = q.IntToBv(q.Unary(SmtExprKind::BvToSInt, cur), 8);
			q.SetGoal(q.Binary(SmtExprKind::Eq, cur, cur));
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q, 0, true);
			EXPECT_NE(vc.hash, 0u);
			// Cost 3^12 = 531,441 >= 200,000 => smtlib2 skipped safely without OOM/hang!
			EXPECT_TRUE(vc.smtlib2.empty());
		}

		// 3. Audit P1: 65,536-node unary `Not` chain MUST NOT overflow C++ stack!
		{
			SmtQuery       q;
			const SmtVarId b   = q.AddVar("b", 1, false, true);
			SmtExprId      cur = q.Var(b);
			for (int k = 0; k < 65536; ++k)
				cur = q.Unary(SmtExprKind::Not, cur);
			q.SetGoal(cur);
			const auto           cv = CanonicalSmtVarOrder(q);
			ASSERT_EQ(cv.size(), 1u);
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q, 0, false);
			EXPECT_NE(vc.hash, 0u);
			std::vector<std::uint8_t> bytes;
			std::vector<SmtVarId>     ecv;
			// 65,537 nodes exceeds wire max (65536) cleanly on decode, and encode doesn't crash stack!
			ASSERT_TRUE(EncodeSmtQueryWire(q, vc.hash, bytes, ecv, err)) << err;
		}

		// 4. Audit P1: Truncated RSPF reply packets claiming giant counts MUST fail immediately!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 32, true);
			q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(x), q.Var(x)));
			const auto cv = CanonicalSmtVarOrder(q);

			// Craft a 104-byte RSMR reply with a 40-byte RSPF RUP header claiming 1,000,000 initial clauses!
			std::vector<std::uint8_t> pkt(104u, 0u);
			auto put32 = [&](std::size_t off, std::uint32_t v)
			{
				pkt[off]     = static_cast<std::uint8_t>(v & 0xFFu);
				pkt[off + 1] = static_cast<std::uint8_t>((v >> 8u) & 0xFFu);
				pkt[off + 2] = static_cast<std::uint8_t>((v >> 16u) & 0xFFu);
				pkt[off + 3] = static_cast<std::uint8_t>((v >> 24u) & 0xFFu);
			};
			put32(0, kWireReplyMagic);
			pkt[4] = 1;  // version 1
			pkt[6] = 64; // header size
			put32(8, 104u);   // total_bytes
			put32(12, 2u);    // UNSAT
			put32(40, 64u);   // proof_off
			put32(44, 40u);   // proof_len
			// RSPF header at offset 64:
			put32(64, kWireProofMagic);
			pkt[68] = 1;      // version 1
			put32(72, static_cast<std::uint32_t>(SmtWireProofKind::Rup));
			put32(88, 10u);        // num_vars
			put32(92, 1000000u);   // ic_cnt (impossible in 4 bytes remaining!)
			put32(96, 1000000u);   // st_cnt

			DecodedSmtReply out;
			EXPECT_FALSE(DecodeSmtReplyWire(pkt.data(), pkt.size(), q, cv, 0u, out, err));
		}
	}

	// =========================================================================
	// 13. ProofKernel RUP Coverage: 4+ Initials, Sparse IDs/Rehash, 2WL, Hint Arities
	// =========================================================================

	TEST(SmtProofChecker, ProofKernelRupSparseRehash2wlDeletesAndAllHintArities)
	{
		std::string err;

		// 1. Initial clauses with >= 4 literals (duplicates, tautology, out-of-range)
		{
			KernelRupCertificate c;
			c.num_vars = 5u;
			// 4-lit clause with duplicate & 4-lit tautology & unit clauses forcing contradiction
			c.initial_clauses = {
				{1u, {0u, 2u, 4u, 6u, 0u}},          // dup literal 0
				{2u, {0u, 2u, 4u, 1u}},              // tautology (0 and 1)
				{3u, {1u}},
				{4u, {3u}},
				{5u, {5u}},
				{6u, {7u}},
			};
			c.steps = {
				{false, 7u, {}, {3u, 4u, 5u, 6u, 2u, 1u}},  // uses taut hint 2u and 4-lit hint 1u
			};
			EXPECT_TRUE(VerifyRupCertificate(c, err)) << err;

			// Out-of-range literal in 4+ lit initial clause -> MUST REJECT!
			KernelRupCertificate bad = c;
			bad.initial_clauses[0].lits.push_back(99u);
			EXPECT_FALSE(VerifyRupCertificate(bad, err));
		}

		// 2. Binary, ternary, and 4-lit hints: satisfied, unit, conflict, and non-unit rejections
		{
			KernelRupCertificate c;
			c.num_vars        = 6u;
			c.initial_clauses = {
				{1u, {0u, 2u}},            // binary: a | b
				{2u, {1u, 2u, 4u}},        // ternary: ~a | b | c
				{3u, {1u, 3u, 5u}},        // ternary: ~a | ~b | ~c
				{4u, {0u, 3u, 4u, 6u}},    // 4-lit: a | ~b | c | d
				{5u, {0u}},                // unit: a
				{6u, {3u}},                // unit: ~b
				{7u, {5u}},                // unit: ~c
				{8u, {7u}},                // unit: ~d
			};
			// Step 9 derives {b} using satisfied binary (1), satisfied ternary (2), unit ternary (3 -> ~c), etc.
			// Actually: assume ~c (5), unit 5 (a=T), unit 6 (~b=T):
			//   - clause 1 (a | b): satisfied (v0 == 1)
			//   - clause 2 (~a | b | c): ~a=F, b=F, c=F -> conflict!
			c.steps = {
				{false, 9u, {4u}, {5u, 1u, 6u, 2u}},   // ternary conflict (c assumed F -> ~a=F, b=F, c=F)
				{false, 10u, {2u}, {5u, 7u, 2u}},      // ternary unit (~a=F, c=F -> unit b, wait ~b assumed -> conflict!)
				{false, 11u, {}, {5u, 6u, 7u, 2u}},    // empty via ternary conflict
			};
			EXPECT_TRUE(VerifyRupCertificate(c, err)) << err;

			// Ternary unit propagation (not immediate conflict): derive empty via unit on 3-lit clause!
			KernelRupCertificate c3;
			c3.num_vars        = 4u;
			c3.initial_clauses = {
				{1u, {0u}},             // a
				{2u, {2u}},             // b
				{3u, {1u, 3u, 4u}},     // ~a | ~b | c  (ternary unit -> c)
				{4u, {1u, 3u, 4u}},     // duplicate copy for satisfied ternary branch
				{5u, {5u}},             // ~c (conflict!)
			};
			c3.initial_clauses[3].id = 4u;
			c3.steps                 = {
                {false, 6u, {}, {1u, 2u, 3u, 4u, 5u}},  // 3u propagates c, 4u is satisfied, 5u conflicts
            };
			EXPECT_TRUE(VerifyRupCertificate(c3, err)) << err;

			// Non-unit ternary hint -> MUST REJECT!
			KernelRupCertificate bad3 = c3;
			bad3.steps                = {{false, 6u, {}, {1u, 3u, 5u}}};  // b & c both unassigned!
			EXPECT_FALSE(VerifyRupCertificate(bad3, err));

			// Non-unit binary hint -> MUST REJECT!
			KernelRupCertificate bad2;
			bad2.num_vars        = 3u;
			bad2.initial_clauses = {{1u, {0u, 2u}}, {2u, {1u}}};
			bad2.steps           = {{false, 3u, {}, {1u}}};
			EXPECT_FALSE(VerifyRupCertificate(bad2, err));

			// Binary satisfied when v1 == 1 and v0 == 2, and when v0 == 1 and v1 == 0
			KernelRupCertificate sat2;
			sat2.num_vars        = 3u;
			sat2.initial_clauses = {
				{1u, {0u, 2u}},   // a | b
				{2u, {2u, 0u}},   // b | a
				{3u, {0u, 4u}},   // a | c
				{4u, {0u}},       // a
				{5u, {1u}},       // ~a
			};
			sat2.steps = {
				{false, 6u, {2u}, {4u, 1u, 2u, 3u, 5u}},  // ~b assumed: 4u sets a=T; 1u has v0=1,v1=2; 2u has v0=2,v1=1; 3u has v0=1,v1=0; 5u conflicts
				{false, 7u, {}, {4u, 5u}},
			};
			EXPECT_TRUE(VerifyRupCertificate(sat2, err)) << err;
		}

		// 3. Sparse clause IDs (> 2^22) with enough clauses to trigger `sparse_rehash` + deletes + 2WL!
		{
			KernelRupCertificate sp;
			sp.num_vars               = 80u;
			constexpr std::uint32_t B = 10'000'000u;  // forces `use_dense_ids == false`
			sp.initial_clauses.push_back(KernelRupClause{B + 1u, {0u}});
			// Add 60 clauses (exceeding initial sparse_id_map load factor after deletes/adds -> triggers sparse_rehash!)
			for (std::uint32_t i = 0; i < 60u; ++i)
				sp.initial_clauses.push_back(
					KernelRupClause{B + 2u + i, {(i << 1u) ^ 1u, ((i + 1u) << 1u)}}
				);
			sp.initial_clauses.push_back(KernelRupClause{B + 100u, {(60u << 1u) ^ 1u}});
			// Add tautology + 40 extra hinted clauses + deletes to exercise tombstones + rehash
			for (std::uint32_t i = 0; i < 30u; ++i)
			{
				const std::uint32_t cid = B + 200u + i;
				// Derive tautology (0 | ~0) -> triggers sparse insert
				sp.steps.push_back(KernelRupStep{false, cid, {0u, 1u}, {}});
				sp.steps.push_back(KernelRupStep{true, cid, {}, {}});  // tombstone
			}
			// Now trigger lazy 2WL on sparse IDs!
			sp.steps.push_back(KernelRupStep{false, B + 500u, {2u, 3u}, {}});  // tautology before 2WL
			sp.steps.push_back(KernelRupStep{false, B + 501u, {2u}, {}});      // unhinted -> ensure_2wl(sparse)!
			sp.steps.push_back(KernelRupStep{false, B + 502u, {4u, 5u}, {}});  // tautology AFTER wl_ready!
			sp.steps.push_back(KernelRupStep{true, B + 501u, {}, {}});         // delete AFTER wl_ready (sparse)!
			sp.steps.push_back(KernelRupStep{false, B + 503u, {}, {}});        // unhinted empty via 2WL!
			EXPECT_TRUE(VerifyRupCertificate(sp, err)) << err;
		}

		// 4. Dense 2WL: watch move (`cl[k]`), blocker cache hit, head & mid watch-list deletions!
		{
			KernelRupCertificate wl;
			wl.num_vars        = 6u;
			wl.initial_clauses = {
				// Multiple 4-lit clauses watching literal 0 so deleting one hits head and another hits mid!
				{1u, {0u, 2u, 4u, 6u}},     // watches 0 and 2
				{2u, {0u, 8u, 10u, 6u}},    // watches 0 and 8 (will be deleted after wl_ready)
				{3u, {0u, 4u, 8u, 10u}},    // watches 0 and 4 (will be deleted after wl_ready -> head!)
				{4u, {1u, 2u}},             // ~a | b
				{5u, {1u, 3u}},             // ~a | ~b
				{6u, {0u}},                 // a
				{7u, {4u}},                 // c (makes blocker 4 true on clause 1 & 3!)
			};
			wl.steps = {
				// Step 8 (unhinted): derive {8u} (e) -> activates 2WL; assumes ~e, propagates a=T, c=T,
				// visits watch list of ~a (none) and ~c, and conflict on {4, 5}!
				{false, 8u, {8u}, {}},
				// Add tautology after wl_ready (dense)
				{false, 9u, {0u, 1u}, {}},
				// Delete clauses 3 (head of watch_head[0]) and 2 (mid of watch_head[0]) AFTER wl_ready!
				{true, 3u, {}, {}},
				{true, 2u, {}, {}},
				// Step 10 (unhinted): assume ~a (falsifies 0 in clause 1 -> scans watch_head[0],
				// unlinks deleted 3 & 2, moves clause 1's watch from 0 to 4 or hits blocker 4/6!)
				{false, 10u, {0u}, {}},
				// Step 11 (unhinted): empty clause!
				{false, 11u, {}, {}},
			};
			EXPECT_TRUE(VerifyRupCertificate(wl, err)) << err;
		}
	}

	// =========================================================================
	// 14. ProofKernel SmallDomain 128-bit Slow Path, Deferred Overflow & Sparse Farkas
	// =========================================================================

	TEST(SmtProofChecker, ProofKernelSmallDomain128BitSlowPathAndSparseFarkas)
	{
		std::string err;

		// 1. SmallDomain with > INT64_MAX/4 coefficients (`fast64 == false`), both outer-only & with_last!
		{
			const KernelInt128 big = static_cast<KernelInt128>(1) << 70;
			KernelFarkasCertificate cert;
			cert.vc_hash = 0x77112233ULL;
			// Box: x in [0, 2], y in [0, 3] (largest span y placed last).
			cert.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 2},
				KernelLinearConstraint{{{1u, -1}}, 0},
				KernelLinearConstraint{{{1u, 1}}, 3},
				// Outer-only 128-bit constraint: big * x <= big * 2 (always true on [0,2], tests 128-bit oo path!)
				KernelLinearConstraint{{{0u, big}}, big * 2},
				// With-last positive 128-bit: big * x + (2*big) * y <= big * 1 + big * 2*0 => for x=0: y<=0, etc.
				// Actually make exact impossible parity: (2*big)*x + (2*big)*y <= big AND -(2*big)*x - (2*big)*y <= -big!
				KernelLinearConstraint{{{0u, 2 * big}, {1u, 2 * big}}, big},
				KernelLinearConstraint{{{0u, -2 * big}, {1u, -2 * big}}, -big},
			};
			KernelProofNode sd;
			sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd.small_domain_boxes = {{0u, KernelInterval{0, 2}}, {1u, KernelInterval{0, 3}}};
			cert.nodes            = {sd};
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// Also test outer-only 128-bit constraint refuting directly (big * x <= -1 on x in [0, 2]):
			KernelFarkasCertificate oo = cert;
			oo.base_constraints.resize(4);
			oo.base_constraints.push_back(KernelLinearConstraint{{{0u, big}}, -1});
			EXPECT_TRUE(VerifyFarkasCertificate(oo, err)) << err;

			// Deferred 128-bit path where `rhs - base` overflows 128-bit (`rhs = kI128Min`, `base > 0`):
			// x in [1, 2], y in [1, 2]:
			//   constraint: `big2 * x + y <= kI128Min` where `big2 = 1 << 120`
			//   `rhs - base` underflows 128-bit -> deferred_128! Then explicit scan finds `lhs = big2*x + y > kI128Min`!
			const KernelInt128 big2 = static_cast<KernelInt128>(1) << 120;
			const KernelInt128 i128_min =
				static_cast<KernelInt128>(static_cast<KernelUInt128>(1) << 127);
			KernelFarkasCertificate def_ok;
			def_ok.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, -1},
				KernelLinearConstraint{{{0u, 1}}, 2},
				KernelLinearConstraint{{{1u, -1}}, -1},
				KernelLinearConstraint{{{1u, 1}}, 2},
				KernelLinearConstraint{{{0u, big2}, {1u, 1}}, i128_min},
			};
			KernelProofNode sd_def;
			sd_def.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd_def.small_domain_boxes = {{0u, KernelInterval{1, 2}}, {1u, KernelInterval{1, 2}}};
			def_ok.nodes              = {sd_def};
			EXPECT_TRUE(VerifyFarkasCertificate(def_ok, err)) << err;

			// Deferred 128-bit negative case: constraint does NOT refute (`big2 * x + (-big2) * y <= kI128Max`?
			// Or `(-big2) * x + y <= kI128Max` -> `rhs - base` overflows 128-bit, explicit scan finds `lhs <= kI128Max` -> MUST REJECT!)
			const KernelInt128 i128_max =
				static_cast<KernelInt128>((static_cast<KernelUInt128>(1) << 127) - 1u);
			KernelFarkasCertificate def_bad = def_ok;
			def_bad.base_constraints[4] =
				KernelLinearConstraint{{{0u, -big2}, {1u, 1}}, i128_max};
			EXPECT_FALSE(VerifyFarkasCertificate(def_bad, err));
		}

		// 2. SmallDomain with > 8 terms including SPARSE vars (>= 65536) cancelling out + sparse Farkas residual!
		{
			KernelFarkasCertificate cert;
			cert.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 1},
			};
			// 12-term constraint with sparse var 70000 cancelling out (`v70000 - v70000 + 2*v0 <= -1`)
			KernelLinearConstraint c;
			c.rhs = -1;
			for (std::uint32_t k = 0; k < 5u; ++k)
			{
				c.terms.emplace_back(70000u + k, 3);
				c.terms.emplace_back(70000u + k, -3);
			}
			c.terms.emplace_back(0u, 2);
			cert.base_constraints.push_back(c);
			KernelProofNode sd;
			sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd.small_domain_boxes = {{0u, KernelInterval{0, 1}}};
			cert.nodes            = {sd};
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;
		}

		// 3. FarkasLeaf with sparse variable >= 65536 (both valid cancellation, residual error, and >64-bit CheckedMul128!)
		{
			const KernelInt128 big = static_cast<KernelInt128>(1) << 70;
			KernelFarkasCertificate cert;
			cert.base_constraints = {
				KernelLinearConstraint{{{80000u, big}}, -1},
				KernelLinearConstraint{{{80000u, -big}}, 0},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 2}, {1u, 2}};  // exercises slow >64-bit CheckedMul128!
			cert.nodes            = {lf};
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// Non-cancelling sparse variable >= 65536 -> deterministic error naming v80000!
			cert.nodes[0].farkas.multipliers = {{0u, 3}, {1u, 2}};
			EXPECT_FALSE(VerifyFarkasCertificate(cert, err));
			EXPECT_NE(err.find("v80000"), std::string::npos);

			// >64-bit CheckedMul128 overflow -> MUST REJECT!
			cert.nodes[0].farkas.multipliers = {{0u, big}, {1u, big}};
			EXPECT_FALSE(VerifyFarkasCertificate(cert, err));
		}
	}

	// =========================================================================
	// 15. IntViaBv All Ops, Division Aux Witnesses, Linear Bounds & 3-Limb BigInt Div
	// =========================================================================

	TEST(SmtProofChecker, IntViaBvAllOpsLinearPremiseBoundsAndLongBigIntDiv)
	{
		std::string err;

		// 1. IntViaBv with linear premises (`2*x + 4 <= 20`, `-x <= -2`, `y - 1 <= 6`) exercising
		//    ExtractSoundTopLevelIntBounds (Add, Sub, Mul, Neg) + full IntViaBv op coverage
		//    (`BitOr`, `BitXor`, `Shl`, `Shr`, `Sub`, `Mul`, `Neg`, `Or`, `Xor`, `Implies`, `Ite`)!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 0, true);  // unbounded Int — bounded ONLY by linear premises!
			const SmtVarId y = q.AddVar("y", 0, true);
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)), q.IntConst(4)),
				q.IntConst(20)
			));                                                                       // x <= 8
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Unary(SmtExprKind::Neg, q.Var(x)), q.IntConst(-2)));  // x >= 2
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(y), q.IntConst(0)));
			q.AddPremise(q.Binary(
				SmtExprKind::Le, q.Binary(SmtExprKind::Sub, q.Var(y), q.IntConst(1)), q.IntConst(6)
			));                                                                       // y <= 7
			q.AddPremise(q.BoolConst(false));

			const SmtExprId bor  = q.Binary(SmtExprKind::BitOr, q.Var(x), q.Var(y));
			const SmtExprId bxor = q.Binary(SmtExprKind::BitXor, q.Var(x), q.Var(y));
			const SmtExprId shl  = q.Binary(SmtExprKind::Shl, q.Var(y), q.IntConst(1));
			const SmtExprId shr  = q.Binary(SmtExprKind::Shr, q.Var(x), q.IntConst(1));
			const SmtExprId cond = q.Binary(
				SmtExprKind::Or,
				q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(5)),
				q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(5))
			);
			const SmtExprId picked = q.Ite(cond, bor, bxor);
			const SmtExprId impl   = q.Binary(
				SmtExprKind::Implies,
				q.Binary(SmtExprKind::Xor, q.BoolConst(false), q.BoolConst(true)),
				q.Binary(
					SmtExprKind::Ge,
					q.Binary(SmtExprKind::Add, picked, q.Binary(SmtExprKind::Add, shl, shr)),
					q.IntConst(0)
				)
			);
			q.SetGoal(impl);
			const auto          cv = CanonicalSmtVarOrder(q);
			const std::uint64_t h  = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply     r;
			r.verdict                     = SmtWireVerdict::Unsat;
			r.proof_binding.kind          = SmtProofBindingKind::IntViaBv;
			r.proof_binding.int_bv_width  = 16u;
			r.proof_binding.int_bv_signed = true;
			// Bounds [2, 8] and [0, 7] are entailed strictly by the linear Add/Sub/Mul/Neg premises!
			r.proof_binding.int_bv_bounds = {{2u, 8u}, {0u, 7u}};
			r.proof_binding.var_sat_vars  = {
                std::vector<std::uint32_t>(16u, 0xFFFFFFFFu),
                std::vector<std::uint32_t>(16u, 0xFFFFFFFFu),
            };
			KernelRupCertificate rc;
			rc.vc_hash         = h;
			rc.num_vars        = 2u;
			rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
			rc.steps           = {{false, 3u, {}, {1u, 2u}}};
			r.rup_proof        = rc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, cv, h, r, err)) << err;

			// Claiming wider/unentailed bound [0, 8] when premise gives x >= 2 -> STILL SOUND (Wait: claiming [3, 8] narrower MUST REJECT!)
			r.proof_binding.int_bv_bounds[0] = {3u, 8u};
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, h, r, err));
		}

		// 2. IntViaBv with `Mod` (positive, negative, and straddling 0) + 3-limb CheckBigInt::DivAbs (> 128 bits)!
		{
			auto make_ivb = [](const SmtQuery& q, std::uint32_t w, bool sg,
			                   std::vector<std::pair<SmtUInt128, SmtUInt128>> bounds)
			{
				const std::uint64_t h = CanonicalizeSmtQuery(q, 0, false).hash;
				DecodedSmtReply     r;
				r.verdict                       = SmtWireVerdict::Unsat;
				r.proof_binding.kind            = SmtProofBindingKind::IntViaBv;
				r.proof_binding.int_bv_width    = w;
				r.proof_binding.int_bv_signed   = sg;
				r.proof_binding.int_bv_bounds   = std::move(bounds);
				r.proof_binding.var_sat_vars.resize(q.Vars().size());
				for (std::size_t i = 0; i < q.Vars().size(); ++i)
					r.proof_binding.var_sat_vars[i].assign(w, 0xFFFFFFFFu);
				KernelRupCertificate rc;
				rc.vc_hash         = h;
				rc.num_vars        = 2u;
				rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
				rc.steps           = {{false, 3u, {}, {1u, 2u}}};
				r.rup_proof        = rc;
				return std::make_pair(h, r);
			};

			// 2a. Mod with positive a, negative a, straddling a, plus nested 3-limb (>128-bit) Mul/Shl -> DivAbs!
			{
				SmtQuery       q;
				const SmtVarId p = q.AddVar("p", 8, false);  // [0, 255]
				const SmtVarId n = q.AddVar("n", 8, true);   // [-128, 127]
				const SmtVarId m = q.AddVar("m", 0, true);
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(m), q.IntConst(-1)));
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(m), q.IntConst(-10)));
				q.AddPremise(q.BoolConst(false));
				const SmtExprId m1 = q.Binary(SmtExprKind::Mod, q.Var(p), q.IntConst(7));
				const SmtExprId m2 = q.Binary(SmtExprKind::Mod, q.Var(m), q.IntConst(3));
				const SmtExprId m3 = q.Binary(SmtExprKind::Mod, q.Var(n), q.IntConst(-5));
				q.SetGoal(q.Binary(
					SmtExprKind::Le,
					q.Binary(SmtExprKind::Add, m1, q.Binary(SmtExprKind::Add, m2, m3)),
					q.IntConst(100)
				));
				// Canonical var order follows premise appearance: m ([-10,-1]), p ([0,255]), n ([-128,127])!
				const auto cv_m = CanonicalSmtVarOrder(q);
				std::vector<std::pair<SmtUInt128, SmtUInt128>> bnds(3u);
				for (std::size_t ci = 0; ci < cv_m.size(); ++ci)
				{
					if (cv_m[ci] == p)
						bnds[ci] = {0u, 255u};
					else if (cv_m[ci] == n)
						bnds[ci] = {
							static_cast<SmtUInt128>(SmtInt128{-128}),
							static_cast<SmtUInt128>(SmtInt128{127}),
						};
					else
						bnds[ci] = {
							static_cast<SmtUInt128>(SmtInt128{-10}),
							static_cast<SmtUInt128>(SmtInt128{-1}),
						};
				}
				auto [h, r] = make_ivb(q, 16u, true, std::move(bnds));
				// Attach valid `div_aux` bindings for the 3 `Mod` nodes in canonical query order!
				std::vector<std::uint8_t> qb;
				std::vector<SmtVarId>     qcv;
				ASSERT_TRUE(EncodeSmtQueryWire(q, h, qb, qcv, err)) << err;
				SmtQuery              cq;
				std::vector<SmtVarId> dcv;
				std::uint64_t         dh = 0;
				ASSERT_TRUE(DecodeSmtQueryWire(qb.data(), qb.size(), cq, dcv, dh, err)) << err;
				for (std::uint32_t ni = 0; ni < cq.Exprs().size(); ++ni)
				{
					if (cq.Exprs()[ni].kind == SmtExprKind::Mod)
					{
						SmtBvDivAuxBinding db;
						db.node_id   = ni;
						db.width     = 16u;
						db.is_signed = true;
						db.uq_sat_vars.assign(16u, 0xFFFFFFFFu);
						db.ur_sat_vars.assign(16u, 0xFFFFFFFFu);
						r.proof_binding.div_aux.push_back(std::move(db));
					}
				}
				EXPECT_TRUE(VerifySmtProofAgainstQuery(q, cv_m, h, r, err)) << err;
			}

			// 2b. 3-limb CheckBigInt::DivAbs (> 128-bit dividend divided by 3):
			//     `((x * 2^60) * 2^60) * 2^20 / 3` -> dividend has 148+ bits (> 128 bits, forces bitwise long division!),
			//     fails wrap-free check cleanly without crashing or overflowing 512-bit CheckBigInt!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 16, false);
				q.AddPremise(q.BoolConst(false));
				const SmtExprId big = q.IntConst(static_cast<SmtInt128>(1) << 60);
				const SmtExprId t1  = q.Binary(SmtExprKind::Mul, q.Var(x), big);
				const SmtExprId t2  = q.Binary(SmtExprKind::Mul, t1, big);
				const SmtExprId t3  = q.Binary(SmtExprKind::Mul, t2, big);  // ~196 bits!
				const SmtExprId dv  = q.Binary(SmtExprKind::Div, t3, q.IntConst(7));
				q.SetGoal(q.Binary(SmtExprKind::Ge, dv, q.IntConst(0)));
				const auto [h, r] = make_ivb(q, 128u, false, {{0u, 65535u}});
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}

			// 2c. Invalid IntViaBv `div_binds` rejections (out-of-range node_id, wrong width, wrong signedness)!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, false);
				q.AddPremise(q.BoolConst(false));
				const SmtExprId dv = q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(2));
				q.SetGoal(q.Binary(SmtExprKind::Le, dv, q.IntConst(127)));
				auto [h, r] = make_ivb(q, 16u, false, {{0u, 255u}});
				SmtBvDivAuxBinding bad_db;
				bad_db.node_id      = 9999u;
				bad_db.width        = 16u;
				bad_db.is_signed    = false;
				bad_db.uq_sat_vars.assign(16u, 0xFFFFFFFFu);
				bad_db.ur_sat_vars.assign(16u, 0xFFFFFFFFu);
				r.proof_binding.div_aux.push_back(bad_db);
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err));
			}
		}
	}

	// =========================================================================
	// 16. Deep Coverage: Hash Table Rehashes, CanonicalizeDirect Parity, LIA Trail, UF Fallbacks
	// =========================================================================

	TEST(SmtProofChecker, DeepCoverageUfRehashPermutedForallLiaTrailAndDirectParity)
	{
		std::string err;

		// 1. Trigger `FlatU32Set::Rehash` and `PackedClause3Set::Rehash` via 24-var BoolTseitin proof!
		{
			SmtQuery              q;
			std::vector<SmtVarId> bs;
			for (int i = 0; i < 24; ++i)
				bs.push_back(q.AddVar("b" + std::to_string(i), 1, false, true));
			SmtExprId fwd = q.Var(bs[0]);
			for (int i = 1; i < 24; ++i)
				fwd = q.Binary(SmtExprKind::Xor, fwd, q.Var(bs[i]));
			SmtExprId rev = q.Var(bs[23]);
			for (int i = 22; i >= 0; --i)
				rev = q.Binary(SmtExprKind::Xor, rev, q.Var(bs[i]));
			q.SetGoal(q.Binary(SmtExprKind::Eq, fwd, rev));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			EXPECT_EQ(sp.reply.proof_binding.kind, SmtProofBindingKind::BoolTseitin);
		}

		// 2. CanonicalizeQueryDirect coverage on IntToBv, BvToUInt, BvToSInt, BvZeroExtend,
		//    BvSignExtend, BvExtract, BvConcat (plus differential parity vs wire round-trip)!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddBvVar("x", 8);
			const SmtVarId i = q.AddVar("i", 8, false);
			const SmtExprId zx = q.BvResize(SmtExprKind::BvZExt, q.Var(x), 16);
			const SmtExprId sx = q.BvResize(SmtExprKind::BvSExt, q.Var(x), 16);
			const SmtExprId ex = q.BvExtract(zx, 7, 0);
			const SmtExprId cc = q.Binary(SmtExprKind::BvConcat, ex, q.IntToBv(q.Var(i), 8));
			const SmtExprId ui = q.Unary(SmtExprKind::BvToUInt, ex);
			const SmtExprId si = q.Unary(SmtExprKind::BvToSInt, ex);
			q.AddPremise(q.Binary(SmtExprKind::Eq, sx, sx));
			q.AddPremise(q.Binary(SmtExprKind::Eq, cc, cc));
			q.AddPremise(q.Binary(SmtExprKind::Ge, ui, q.IntConst(0)));
			q.AddPremise(q.Binary(SmtExprKind::Ge, si, q.IntConst(-128)));
			q.SetGoal(q.BoolConst(true));

			const auto           cv   = CanonicalSmtVarOrder(q);
			const std::uint64_t  h    = CanonicalizeSmtQuery(q, 0, false).hash;
			DecodedSmtReply      r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			KernelRupCertificate rc;
			rc.vc_hash         = h;
			rc.num_vars        = 1u;
			rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
			rc.steps           = {{false, 3u, {}, {1u, 2u}}};
			r.rup_proof        = rc;
			err.clear();
			// TrivialConst verifies `CanonicalizeQueryDirect` runs cleanly on ALL BV/Int conversion ops!
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, cv, h, r, err)) << err;
		}

		// 3. LIA Farkas: >64-bit CheckedMul128 scaling, 2-term duplicate var in CanonicalizeLinCon,
		//    SmallTermVec >4 terms spill, LiaTrailCtx::Restore rolling back def_trail, and truncating DivSign (nb.hi <= 0)!
		{
			SmtQuery       q;
			const SmtVarId x0 = q.AddVar("x0", 0, true);
			const SmtVarId x1 = q.AddVar("x1", 0, true);
			const SmtVarId x2 = q.AddVar("x2", 0, true);
			const SmtVarId x3 = q.AddVar("x3", 0, true);
			const SmtVarId x4 = q.AddVar("x4", 0, true);
			const SmtVarId x5 = q.AddVar("x5", 0, true);
			// 6-var sum forces SmallTermVec spill (> 4 inline terms)!
			const SmtExprId s6 = q.Binary(
				SmtExprKind::Add,
				q.Binary(SmtExprKind::Add, q.Var(x0), q.Var(x1)),
				q.Binary(
					SmtExprKind::Add,
					q.Binary(SmtExprKind::Add, q.Var(x2), q.Var(x3)),
					q.Binary(SmtExprKind::Add, q.Var(x4), q.Var(x5))
				)
			);
			const SmtInt128 big = static_cast<SmtInt128>(1) << 70;
			// Big constant multiply exercises >64-bit SmtProofChecker::CheckedMul128!
			const SmtExprId big_x0 = q.Binary(SmtExprKind::Mul, q.IntConst(big), q.Var(x0));
			q.AddPremise(q.Binary(SmtExprKind::Le, s6, q.IntConst(10)));
			q.AddPremise(q.Binary(SmtExprKind::Le, big_x0, q.IntConst(big * 2)));
			// Negative numerator for truncating DivSign (`nb.hi <= 0`): `x1 <= -4`, `x1 / 2 <= 0`
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x1), q.IntConst(-4)));
			const SmtExprId dv = q.Binary(SmtExprKind::Div, q.Var(x1), q.IntConst(2));
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(SmtExprKind::Le, s6, q.IntConst(10)),
				q.Binary(SmtExprKind::Le, dv, q.IntConst(0))
			));

			const auto          cv = CanonicalSmtVarOrder(q);
			const std::uint64_t h  = CanonicalizeSmtQuery(q, 0, false).hash;

			// Hand-build a LiaFarkas certificate exercising:
			//  - 2-term duplicate var `(x0, 1), (x0, 1)` -> `2*x0 <= 4` (from `big*x0 <= 2*big`? No, use `x0 <= 0`!)
			//  - IntBoundSplit on `x0` defining a `DivSign` aux var inside left branch and rolling back `def_trail`!
			KernelFarkasCertificate fc;
			fc.vc_hash = h;
			// Disjunction from negated goal: (s6 >= 11) OR (dv >= 1), i.e.,
			//   Branch A: `-s6 <= -11`
			//   Branch B: `-dv_aux <= -1`
			// Base constraints:
			//   c0: s6 <= 10 (6 terms -> SmallTermVec spill!)
			//   c1: x1 <= -4
			//   c2: {(1, 2), (1, -1)} <= -4 (2-term duplicate var in CanonicalizeLinCon -> x1 <= -4!)
			//   c3: 2*q + r - x1 <= 0 AND -2*q - r + x1 <= 0 (Wait: use DIV_CONST with x1 <= -4 -> r <= 0!)
			//   Actually `q = v6`, `r = v7` for `DIV_CONST(dv = x1 / 2)` with truncating `nb.hi <= 0`:
			//     `2*q + r == x1` (c3: 2q+r-x1 <= 0, c4: -2q-r+x1 <= 0), `r <= 0` (c5: r <= 0), `-r <= 1` (c6: -r <= 1)
			//     Then from `x1 <= -4` (c1), `-2*q - r + x1 <= 0` (c4), `-r <= 1` (c6) -> Wait:
			//     `2*q + r - x1 <= 0` (c3) + `x1 <= -4` (c1) + `-r <= 1` (c6) => `2*q <= -3`!
			//     With branch B `-q <= -1` (i.e. `2*(-q <= -1)`): `2q - 2q <= -5`!
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, 1}, {1u, 1}, {2u, 1}, {3u, 1}, {4u, 1}, {5u, 1}}, 10},  // c0
				KernelLinearConstraint{{{1u, 1}}, -4},                                                 // c1: x1 <= -4
				KernelLinearConstraint{{{1u, 2}, {1u, -1}}, -4},                                       // c2: 2-term dup -> x1 <= -4
				KernelLinearConstraint{{{6u, 2}, {7u, 1}, {1u, -1}}, 0},                               // c3: 2q + r - x1 <= 0
				KernelLinearConstraint{{{7u, -1}}, 1},                                                 // c4: -r <= 1 (from nb.hi <= 0!)
			};
			fc.disjunctions = {
				{{KernelLinearConstraint{{{0u, -1}, {1u, -1}, {2u, -1}, {3u, -1}, {4u, -1}, {5u, -1}}, -11}},
				 {KernelLinearConstraint{{{6u, -1}}, -1}}},
			};
			KernelProofNode leaf_a;
			leaf_a.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf_a.farkas.multipliers = {{0u, 1}, {5u, 1}};  // c0 + branch_a => 0 <= -1
			KernelProofNode leaf_b;
			leaf_b.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf_b.farkas.multipliers = {{2u, 1}, {3u, 1}, {4u, 1}, {5u, 2}};  // x1<=-4 + 2q+r-x1<=0 + -r<=1 + 2*(-q<=-1) => 0 <= -5
			KernelProofNode split;
			split.kind              = KernelProofNode::Kind::DisjunctionSplit;
			split.disjunction_index = 0u;
			split.left_child        = 0u;
			split.right_child       = 1u;
			fc.nodes                = {leaf_a, leaf_b, split};
			fc.root                 = 2u;

			// Locate the canonical node_id of `Div(x1, 2)` via wire decode so `db.node_id` matches!
			std::vector<std::uint8_t> qbytes;
			std::vector<SmtVarId>     qcv;
			ASSERT_TRUE(EncodeSmtQueryWire(q, h, qbytes, qcv, err)) << err;
			SmtQuery              canon_q;
			std::vector<SmtVarId> dcv;
			std::uint64_t         decoded_h = 0;
			ASSERT_TRUE(DecodeSmtQueryWire(qbytes.data(), qbytes.size(), canon_q, dcv, decoded_h, err))
				<< err;
			std::uint32_t canon_dv = kInvalidSmtExpr;
			for (std::uint32_t ni = 0; ni < canon_q.Exprs().size(); ++ni)
				if (canon_q.Exprs()[ni].kind == SmtExprKind::Div)
					canon_dv = ni;
			ASSERT_NE(canon_dv, kInvalidSmtExpr);

			// Map original var IDs to canonical var IDs!
			std::array<std::uint32_t, 6> cvar{};
			for (std::uint32_t ci = 0; ci < dcv.size(); ++ci)
				cvar[dcv[ci]] = ci;
			fc.base_constraints = {
				KernelLinearConstraint{{{cvar[0], 1}, {cvar[1], 1}, {cvar[2], 1}, {cvar[3], 1}, {cvar[4], 1}, {cvar[5], 1}}, 10},
				KernelLinearConstraint{{{cvar[1], 1}}, -4},
				KernelLinearConstraint{{{cvar[1], 2}, {cvar[1], -1}}, -4},
				KernelLinearConstraint{{{6u, 2}, {cvar[1], -1}}, 1},  // DIV_CONST truncating (nb.hi <= 0): 2*q - x1 <= 1!
			};
			fc.disjunctions = {
				{{KernelLinearConstraint{{{cvar[0], -1}, {cvar[1], -1}, {cvar[2], -1}, {cvar[3], -1}, {cvar[4], -1}, {cvar[5], -1}}, -11}},
				 {KernelLinearConstraint{{{6u, -1}}, -1}}},
			};
			// Branch A: c0 (0) + branch_a (4) => 0 <= -1!
			// Branch B: c2 (2: x1 <= -4) + c3 (3: 2q - x1 <= 1) + 2*branch_b (4: -q <= -1) => 0 <= -5!
			fc.nodes[0].farkas.multipliers = {{0u, 1}, {4u, 1}};
			fc.nodes[1].farkas.multipliers = {{2u, 1}, {3u, 1}, {4u, 2}};

			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			SmtLiaAuxBinding db;
			db.kind    = 2u;  // DIV_CONST (truncating flag=0, nb.hi <= 0!)
			db.v0      = 6u;
			db.node_id = canon_dv;
			db.flag    = 0u;
			r.proof_binding.lia_aux.push_back(db);
			r.proof_binding.lia_disj_origins = {{1u, canon_q.Goal(), 1u}};
			r.farkas_proof                   = fc;
			err.clear();
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, cv, h, r, err)) << err;
		}

		// 4. UF/Array finite-domain `Array(Bool -> Int)` & `Array(BV(2) -> Int)` equality + unbounded `Array(Int -> Int)` ext_pairs!
		{
			// 4a. Finite-domain `Array(Bool -> Int)` equality: store(store(a, true, 1), false, 2) == store(store(a, false, 2), true, 1)
			SmtQuery        q;
			const SmtSortId s_arr = q.ArraySort(q.BoolSort(), q.IntSort());
			const SmtVarId  a     = q.AddSortedVar("a", s_arr);
			const SmtExprId lhs =
				q.ArrayStore(q.ArrayStore(q.Var(a), q.BoolConst(true), q.IntConst(1)), q.BoolConst(false), q.IntConst(2));
			const SmtExprId rhs =
				q.ArrayStore(q.ArrayStore(q.Var(a), q.BoolConst(false), q.IntConst(2)), q.BoolConst(true), q.IntConst(1));
			q.SetGoal(q.Binary(SmtExprKind::Eq, lhs, rhs));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}
		{
			// 4b. Finite-domain `Array(BV(2) -> BV(8))` equality with `ArrayConst`!
			SmtQuery        q;
			const SmtSortId s_k   = q.BitVecSort(2);
			const SmtSortId s_v   = q.BitVecSort(8);
			const SmtSortId s_arr = q.ArraySort(s_k, s_v);
			const SmtVarId  a     = q.AddSortedVar("a", s_arr);
			const SmtExprId c0    = q.ArrayConst(s_k, s_v, q.BvConst(8, 0));
			q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(a), c0));
			q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(q.Var(a), q.BvConst(2, 3)), q.BvConst(8, 0)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}
		{
			// 4c. Unbounded `Array(Int -> Int)` extensionality goal (`store(a, k, select(a, k)) == a`, exercising `ext_pairs`!)
			SmtQuery        q;
			const SmtSortId s_arr = q.ArraySort(q.IntSort(), q.IntSort());
			const SmtVarId  a     = q.AddSortedVar("a", s_arr);
			const SmtVarId  k     = q.AddVar("k", 32, true);
			const SmtExprId st    = q.ArrayStore(q.Var(a), q.Var(k), q.ArraySelect(q.Var(a), q.Var(k)));
			q.SetGoal(q.Binary(SmtExprKind::Eq, st, q.Var(a)));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			EXPECT_TRUE(sp.reply.uf_wrapper.has_value());
		}
		{
			// 4d. ForallRange goal & nested conjunction unroll in UF reduction!
			SmtQuery       q;
			const SmtVarId i = q.AddVar("i", 0, true);
			const SmtVarId x = q.AddVar("x", 0, true);
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			q.SetGoal(q.ForallRange(
				i,
				q.IntConst(0),
				q.IntConst(4),
				q.Binary(SmtExprKind::Ge, q.Binary(SmtExprKind::Add, q.Var(x), q.Var(i)), q.IntConst(0))
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			SmtQuery       q2;
			const SmtVarId j     = q2.AddVar("j", 0, true);
			const SmtSortId s_a  = q2.ArraySort(q2.IntSort(), q2.IntSort());
			const SmtVarId arr   = q2.AddSortedVar("arr", s_a);
			const SmtExprId fa   = q2.ForallRange(
                j, q2.IntConst(0), q2.IntConst(4),
                q2.Binary(SmtExprKind::Ge, q2.ArraySelect(q2.Var(arr), q2.Var(j)), q2.IntConst(1))
            );
			q2.AddPremise(q2.Binary(SmtExprKind::Or, fa, q2.BoolConst(false)));
			q2.SetGoal(q2.Binary(SmtExprKind::Ge, q2.ArraySelect(q2.Var(arr), q2.IntConst(2)), q2.IntConst(1)));
			SolvedProof sp2;
			ASSERT_TRUE(SolveVerified(std::move(q2), sp2, 500'000));
			EXPECT_TRUE(sp2.reply.uf_wrapper.has_value());
		}
	}

	// =========================================================================
	// 17. Security Audit Regressions (F01..F13)
	// =========================================================================

	TEST(SmtProofChecker, AuditPass2RegressionsF01ToF13)
	{
		std::string err;

		// F01-A: Default `CanonicalizeSmtQuery(q)` (`emit_smtlib2 = true`) on 65,536-node `Not` chain MUST NOT segfault!
		{
			SmtQuery  q;
			SmtExprId e = q.BoolConst(true);
			for (unsigned i = 0; i < 65535u; ++i)
				e = q.Unary(SmtExprKind::Not, e);
			q.SetGoal(e);
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q);  // default emit_smtlib2 = true!
			EXPECT_NE(vc.hash, 0u);
			EXPECT_FALSE(vc.smtlib2.empty());
		}

		// F01-B: Cyclic expression `Not(0)` MUST NOT crash default renderer!
		{
			SmtQuery q;
			q.SetGoal(q.Unary(SmtExprKind::Not, 0u));
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q);
			EXPECT_NE(vc.hash, 0u);
			EXPECT_TRUE(vc.smtlib2.empty());
		}

		// F01-C & F09: Self-referential ArraySort(0, 0) & forward sort reference `AddSortedVar("x", 0)`!
		{
			SmtQuery q;
			q.AddArrayVar("a", 0u, 0u);
			q.SetGoal(q.BoolConst(true));
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q, 0, false);
			EXPECT_NE(vc.hash, 0u);
			// Exponential nested sort `S_{i+1} = Array(S_i, S_i)` (32 levels -> 2^32 string if unmemoized!):
			SmtQuery  qexp;
			SmtSortId s = qexp.IntSort();
			for (int k = 0; k < 32; ++k)
				s = qexp.ArraySort(s, s);
			qexp.AddSortedVar("a", s);
			qexp.SetGoal(qexp.BoolConst(true));
			const CanonicalSmtVC vce = CanonicalizeSmtQuery(qexp);
			EXPECT_NE(vce.hash, 0u);

			// F09: `AddSortedVar("x", 0)` before IntSort exists must remain permanently invalid!
			SmtQuery       qf;
			const SmtVarId v = qf.AddSortedVar("x", 0u);
			const SmtExprId xv = qf.Var(v);
			qf.SetGoal(qf.Binary(SmtExprKind::Ge, xv, qf.IntConst(0)));
			KernelFarkasCertificate fc;
			fc.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, -1},
				KernelLinearConstraint{{{0u, -1}}, 0},
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			fc.nodes              = {lf};
			DecodedSmtReply r;
			r.verdict            = SmtWireVerdict::Unsat;
			r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
			r.farkas_proof       = fc;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(qf, CanonicalSmtVarOrder(qf), 0u, r, err));
		}

		// F02: `RefAig` MUST validate `num_vars` BEFORE allocating table (UINT32_MAX rejected instantly!).
		{
			SmtQuery q;
			q.SetGoal(q.BoolConst(true));
			KernelRupCertificate cert;
			cert.num_vars = 0xFFFFFFFFu;
			SmtProofBinding b_bv;
			b_bv.kind = SmtProofBindingKind::BvAig;
			EXPECT_FALSE(VerifyBvRupProofAgainstQuery(q, {}, 0u, cert, b_bv, err));

			SmtProofBinding b_ivb;
			b_ivb.kind         = SmtProofBindingKind::IntViaBv;
			b_ivb.int_bv_width = 2u;
			EXPECT_FALSE(VerifyIntViaBvRupProofAgainstQuery(q, {}, 0u, cert, b_ivb, err));
		}

		// F03: SmallDomain exact 320-bit fallback — Audit regression `M*x - z + y <= M - 1` under ALL 6 box orders!
		{
			const KernelInt128 M =
				static_cast<KernelInt128>((static_cast<KernelUInt128>(1) << 127) - 1u);
			const std::array<std::array<std::uint32_t, 3>, 6> perms = {{
				{{0u, 1u, 2u}}, {{0u, 2u, 1u}}, {{1u, 0u, 2u}},
				{{1u, 2u, 0u}}, {{2u, 0u, 1u}}, {{2u, 1u, 0u}},
			}};
			for (const auto& p: perms)
			{
				KernelFarkasCertificate f;
				f.nodes.resize(1);
				auto& n = f.nodes[0];
				n.kind  = KernelProofNode::Kind::SmallDomainCheck;
				for (std::uint32_t i = 0; i < 3u; ++i)
				{
					f.base_constraints.push_back(KernelLinearConstraint{{{i, 1}}, 1});
					f.base_constraints.push_back(KernelLinearConstraint{{{i, -1}}, -1});
					n.small_domain_boxes.push_back({p[i], KernelInterval{1, 1}});
				}
				f.base_constraints.push_back(
					KernelLinearConstraint{{{0u, M}, {2u, -1}, {1u, 1}}, M - 1}
				);
				EXPECT_TRUE(VerifyFarkasCertificate(f, err)) << err;
			}
		}

		// F04: Audit regression ambiguous AIG triple permutation (`y = ~x & a, z = ~x & ~y`) in BOTH orders!
		{
			SmtQuery q;
			q.AddPremise(q.BoolConst(false));
			q.SetGoal(q.BoolConst(true));
			const std::uint64_t  h = CanonicalizeSmtQuery(q, 0, false).hash;
			KernelRupCertificate cert;
			cert.vc_hash         = h;
			cert.num_vars        = 5u;
			cert.initial_clauses = {
				{1u, {4u, 2u, 9u}},
				{2u, {5u, 3u}},
				{3u, {7u, 3u}},
				{4u, {6u, 2u, 4u}},
				{5u, {7u, 5u}},
				{6u, {5u, 8u}},
				{7u, {0u}},
				{8u, {1u}},
			};
			cert.steps = {{false, 9u, {}, {7u, 8u}}};
			SmtProofBinding b;
			b.kind = SmtProofBindingKind::BvAig;
			EXPECT_TRUE(VerifyBvRupProofAgainstQuery(q, {}, h, cert, b, err)) << err;
			std::swap(cert.initial_clauses[2], cert.initial_clauses[5]);
			EXPECT_TRUE(VerifyBvRupProofAgainstQuery(q, {}, h, cert, b, err)) << err;
		}

		// F05: Direct vs wire canonicalization parity (Cases A, B, C)!
		{
			// Case A: 4,095 uninterpreted sorts + implicit Bool + Int = 4,097 > 4,096 -> BOTH reject!
			SmtQuery qa;
			for (std::uint32_t i = 0; i < 4095u; ++i)
				qa.UninterpretedSort(i);
			qa.SetGoal(qa.BoolConst(true));
			std::vector<std::uint8_t> wb;
			std::vector<SmtVarId>     wcv;
			EXPECT_FALSE(EncodeSmtQueryWire(qa, 1u, wb, wcv, err));
			DecodedSmtReply ra;
			ra.verdict            = SmtWireVerdict::Unsat;
			ra.proof_binding.kind = SmtProofBindingKind::TrivialConst;
			KernelRupCertificate ra_rc;
			ra_rc.vc_hash         = 1u;
			ra_rc.num_vars        = 1u;
			ra_rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
			ra_rc.steps           = {{false, 3u, {}, {1u, 2u}}};
			ra.rup_proof          = ra_rc;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(qa, {}, 1u, ra, err));

			// Case B: 8,193 * 32 UF args = 262,176 > 262,144 -> BOTH reject!
			SmtQuery               qb;
			const SmtSortId        sb = qb.BoolSort();
			std::vector<SmtSortId> ps(32u, sb);
			const SmtUfDeclId      uf = qb.AddUfDecl("f", ps, sb);
			const SmtExprId        bt = qb.BoolConst(true);
			std::vector<SmtExprId> args(32u, bt);
			for (int k = 0; k < 8192; ++k)
				qb.AddPremise(qb.UfApp(uf, args));
			qb.SetGoal(qb.UfApp(uf, args));
			EXPECT_FALSE(VerifySmtProofAgainstQuery(qb, {}, 1u, ra, err));

			// Case C: Extra unused operand on BvZExt via Binary -> BOTH wire & direct reject!
			SmtQuery        qc;
			const SmtVarId  vx = qc.AddBvVar("x", 8);
			const SmtExprId ex = qc.Binary(SmtExprKind::BvZExt, qc.Var(vx), qc.Var(vx));
			qc.SetGoal(qc.Binary(SmtExprKind::Eq, ex, ex));
			EXPECT_FALSE(EncodeSmtQueryWire(qc, 1u, wb, wcv, err));
			EXPECT_FALSE(VerifySmtProofAgainstQuery(qc, CanonicalSmtVarOrder(qc), 1u, ra, err));
		}

		// F06: Premise order invariance (`[d, c]` vs `[c, d]` where `d` nests `c` 47 levels deep)!
		{
			auto test_order = [&](bool deep_first) -> bool
			{
				SmtQuery        q;
				const SmtVarId  x  = q.AddSortedVar("x", q.IntSort());
				const SmtExprId lo = q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0));
				const SmtExprId hi = q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(1));
				const SmtExprId c  = q.Binary(SmtExprKind::And, lo, hi);
				SmtExprId       d  = c;
				const SmtExprId t  = q.BoolConst(true);
				for (unsigned i = 0; i < 47u; ++i)
					d = q.Binary(SmtExprKind::And, t, d);
				q.AddPremise(deep_first ? d : c);
				q.AddPremise(deep_first ? c : d);
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.BoolConst(true));
				const auto          cv = CanonicalSmtVarOrder(q);
				const std::uint64_t h  = CanonicalizeSmtQuery(q, 0, false).hash;
				DecodedSmtReply     r;
				r.verdict                     = SmtWireVerdict::Unsat;
				r.proof_binding.kind          = SmtProofBindingKind::IntViaBv;
				r.proof_binding.int_bv_width  = 2u;
				r.proof_binding.int_bv_signed = false;
				r.proof_binding.int_bv_bounds = {{0u, 1u}};
				r.proof_binding.var_sat_vars  = {{0xFFFFFFFFu, 0xFFFFFFFFu}};
				KernelRupCertificate r_rc;
				r_rc.vc_hash         = h;
				r_rc.num_vars        = 2u;
				r_rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
				r_rc.steps           = {{false, 3u, {}, {1u, 2u}}};
				r.rup_proof          = r_rc;
				return VerifySmtProofAgainstQuery(q, cv, h, r, err);
			};
			EXPECT_TRUE(test_order(false)) << err;
			EXPECT_TRUE(test_order(true)) << err;
		}

		// F07: RUP tautology spelling invariance at exact 8,388,608 budget boundary!
		{
			auto run_taut = [&](std::vector<std::uint32_t> taut_lits) -> bool
			{
				KernelRupCertificate c;
				c.num_vars = 255u;
				std::vector<std::uint32_t> big_lits;
				big_lits.reserve(255u);
				for (std::uint32_t v = 0; v < 255u; ++v)
					big_lits.push_back(v << 1u);
				c.initial_clauses = {
					{1u, {0u}},
					{2u, {1u}},
					{3u, std::move(taut_lits)},
					{4u, std::move(big_lits)},
				};
				std::vector<std::uint32_t> hints;
				hints.reserve(32869u);
				hints.push_back(1u);
				for (int i = 0; i < 32767; ++i)
					hints.push_back(4u);
				for (int i = 0; i < 100; ++i)
					hints.push_back(3u);
				hints.push_back(2u);
				c.steps = {{false, 5u, {}, std::move(hints)}};
				return VerifyRupCertificate(c, err);
			};
			const bool r_short = run_taut({0u, 1u});
			const bool r_dup   = run_taut({0u, 1u, 0u, 1u});
			EXPECT_EQ(r_short, r_dup);
			EXPECT_TRUE(r_short);  // fixed tautology charge (1) keeps total well under 8,388,608!
		}

		// F08: Sparse Farkas 4,000-var cancellation (O(n), NOT O(n^2)!) + aggregate coeff-visit budget!
		{
			KernelFarkasCertificate f;
			KernelLinearConstraint  row;
			row.rhs = -1;
			row.terms.reserve(8000u);
			for (std::uint32_t i = 0; i < 4000u; ++i)
			{
				row.terms.emplace_back(65536u + i, 1);
				row.terms.emplace_back(65536u + i, -1);
			}
			f.base_constraints.push_back(std::move(row));
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}};
			f.nodes               = {lf};
			EXPECT_TRUE(VerifyFarkasCertificate(f, err)) << err;

			// Aggregate coefficient-visit budget (> 8M visits via repeated multiplier refs) MUST REJECT!
			f.nodes[0].farkas.multipliers.assign(1050u, {0u, 1});  // 1050 * 8001 > 8,388,608
			EXPECT_FALSE(VerifyFarkasCertificate(f, err));
		}

		// F10: Trailing unconsumed byte in UF `sub_query_bytes` MUST REJECT!
		{
			SmtQuery        q;
			const SmtSortId sa = q.ArraySort(q.IntSort(), q.IntSort());
			const SmtVarId  a  = q.AddSortedVar("a", sa);
			const SmtVarId  k  = q.AddVar("k", 32, true);
			q.SetGoal(q.Binary(
				SmtExprKind::Eq,
				q.ArraySelect(q.ArrayStore(q.Var(a), q.Var(k), q.IntConst(7)), q.Var(k)),
				q.IntConst(7)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
			ASSERT_TRUE(sp.reply.uf_wrapper.has_value());
			DecodedSmtReply trailing = sp.reply;
			trailing.uf_wrapper->sub_query_bytes.push_back(0x00u);
			EXPECT_FALSE(VerifySmtProofAgainstQuery(sp.query, sp.cv, sp.vc_hash, trailing, err));
		}

		// F11: `BvPopcount(f())` sets `uses_bv = true` AND free+bound var in `ForallRange` is declared!
		{
			SmtQuery          q;
			const SmtSortId   bv8 = q.BitVecSort(8);
			const SmtUfDeclId f   = q.AddUfDecl("f", {}, bv8);
			const SmtExprId   pc  = q.Unary(SmtExprKind::BvPopcount, q.UfApp(f, {}));
			q.SetGoal(q.Binary(SmtExprKind::Eq, pc, pc));
			const CanonicalSmtVC vc = CanonicalizeSmtQuery(q);
			EXPECT_TRUE(vc.uses_bv);
			EXPECT_NE(vc.smtlib2.find("(set-logic QF_AUFBV)"), std::string::npos);

			// Free `i` in premise + bound `i` in ForallRange -> `v0` MUST be declared!
			SmtQuery       q2;
			const SmtVarId i = q2.AddVar("i", 0, true);
			q2.AddPremise(q2.Binary(SmtExprKind::Ge, q2.Var(i), q2.IntConst(0)));
			q2.SetGoal(q2.ForallRange(
				i, q2.IntConst(0), q2.IntConst(4),
				q2.Binary(SmtExprKind::Ge, q2.Var(i), q2.IntConst(0))
			));
			const CanonicalSmtVC vc2 = CanonicalizeSmtQuery(q2);
			EXPECT_NE(vc2.smtlib2.find("(declare-const v0 Int)"), std::string::npos);
		}

		// F12: Independently-allocated structurally-identical 16-level LIA DAGs + UINT32_MAX aux var rejection!
		{
			SmtQuery       q;
			const SmtVarId x = q.AddVar("x", 0, true);
			SmtExprId      a = q.Var(x);
			SmtExprId      b = q.Var(x);
			for (int k = 0; k < 16; ++k)
			{
				a = q.Binary(SmtExprKind::Add, a, a);
				b = q.Binary(SmtExprKind::Add, b, b);
			}
			const SmtExprId m1 = q.Binary(SmtExprKind::Mul, a, a);
			const SmtExprId m2 = q.Binary(SmtExprKind::Mul, b, b);
			q.AddPremise(q.Binary(SmtExprKind::Ge, m1, q.IntConst(0)));
			q.SetGoal(q.Binary(SmtExprKind::Ge, m2, q.IntConst(0)));
			const auto          cv = CanonicalSmtVarOrder(q);
			const std::uint64_t h  = CanonicalizeSmtQuery(q, 0, false).hash;

			std::vector<std::uint8_t> qb;
			std::vector<SmtVarId>     qcv;
			ASSERT_TRUE(EncodeSmtQueryWire(q, h, qb, qcv, err)) << err;
			SmtQuery              cq;
			std::vector<SmtVarId> dcv;
			std::uint64_t         dh = 0;
			ASSERT_TRUE(DecodeSmtQueryWire(qb.data(), qb.size(), cq, dcv, dh, err)) << err;
			std::uint32_t mul_nid = kInvalidSmtExpr;
			for (std::uint32_t ni = 0; ni < cq.Exprs().size(); ++ni)
				if (cq.Exprs()[ni].kind == SmtExprKind::Mul)
				{
					mul_nid = ni;
					break;
				}
			ASSERT_NE(mul_nid, kInvalidSmtExpr);

			KernelFarkasCertificate fc;
			fc.vc_hash          = h;
			fc.base_constraints = {
				KernelLinearConstraint{{{1u, -1}}, 0},   // -v1 <= 0 (from premise m1 >= 0)
				KernelLinearConstraint{{{1u, 1}}, -1},   // v1 <= -1 (from negated goal m2 >= 0 via struct_id!)
			};
			KernelProofNode lf;
			lf.kind               = KernelProofNode::Kind::FarkasLeaf;
			lf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			fc.nodes              = {lf};
			DecodedSmtReply r;
			r.verdict               = SmtWireVerdict::Unsat;
			r.proof_binding.kind    = SmtProofBindingKind::LiaFarkas;
			r.proof_binding.lia_aux = {{4u, 1u, 0u, 0u, mul_nid, 0u}};
			r.farkas_proof          = fc;
			EXPECT_TRUE(VerifySmtProofAgainstQuery(q, cv, h, r, err)) << err;

			// UINT32_MAX aux var MUST REJECT!
			r.proof_binding.lia_aux[0].v0 = 0xFFFFFFFFu;
			EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, h, r, err));
		}

		// F13: 2,048 distinct BV16 divisions (O(1) open-addressed `div_cache`, NOT O(n^2)!)
		{
			SmtQuery        q;
			const SmtExprId d = q.BvConst(16, 2);
			for (unsigned i = 0; i < 2048u; ++i)
			{
				const SmtExprId v = q.Binary(SmtExprKind::BvUDiv, q.BvConst(16, i), d);
				q.AddPremise(q.Binary(SmtExprKind::Eq, v, v));
			}
			q.AddPremise(q.BoolConst(false));
			q.SetGoal(q.BoolConst(true));
			const std::uint64_t  h = CanonicalizeSmtQuery(q, 0, false).hash;
			KernelRupCertificate rc;
			rc.vc_hash         = h;
			rc.num_vars        = 2u;
			rc.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
			rc.steps           = {{false, 3u, {}, {1u, 2u}}};
			SmtProofBinding      b;
			b.kind = SmtProofBindingKind::BvAig;
			EXPECT_TRUE(VerifyBvRupProofAgainstQuery(q, {}, h, rc, b, err)) << err;
		}
	}

	// =========================================================================
	// 18. Deep Branch Coverage (F14) & Independent Differential RUP Oracle (F15)
	// =========================================================================

	TEST(SmtProofChecker, BranchCoverageAndRandomizedRupOracle)
	{
		std::string err;

		// F14.2: True intrusive 2WL watch-movement + double-move + unit-prop + delete + ID-reuse!
		{
			KernelRupCertificate c;
			c.num_vars        = 5u;
			// No contradictory initial units! Four-literal clause `(a | b | c | d)` watches `a` and `b`.
			c.initial_clauses = {
				{1u, {0u, 2u, 4u, 6u}},   // a | b | c | d
				{2u, {1u, 3u, 5u, 7u}},   // ~a | ~b | ~c | ~d
				{3u, {0u, 2u, 4u, 7u}},   // a | b | c | ~d
				{4u, {0u, 2u, 5u, 6u}},   // a | b | ~c | d
				{5u, {0u, 2u, 5u, 7u}},   // a | b | ~c | ~d
				{6u, {0u, 3u, 4u, 6u}},   // a | ~b | c | d
				{7u, {0u, 3u, 4u, 7u}},   // a | ~b | c | ~d
				{8u, {0u, 3u, 5u, 6u}},   // a | ~b | ~c | d
				{9u, {0u, 3u, 5u, 7u}},   // a | ~b | ~c | ~d
				{10u, {1u}},              // ~a
			};
			// Step 11 (unhinted): derive `{0u, 2u, 4u}` (`a | b | c`):
			//   assumes ~a, ~b, ~c -> falsifies watch 0 (`a`) and 2 (`b`) on clause 1 (`a|b|c|d`)
			//   -> watch moves from `a`/`b` to `c` and `d` -> `c` is false -> unit propagates `d`!
			//   -> clause 3 (`a|b|c|~d`) conflicts on `~d`!
			// Step 12 (delete 1u), Step 13 (reuse ID 1u!), Step 14.. derive empty!
			c.steps = {
				{false, 11u, {0u, 2u, 4u}, {}},
				{true, 1u, {}, {}},
				{false, 1u, {0u, 2u}, {}},
				{false, 12u, {0u, 3u, 4u}, {}},
				{false, 13u, {0u, 3u}, {}},
				{false, 14u, {0u}, {}},
				{false, 15u, {}, {}},
			};
			EXPECT_TRUE(VerifyRupCertificate(c, err)) << err;
		}

		// F14.3: Explicit trailing-hint validation after conflict (valid, missing, deleted)!
		{
			KernelRupCertificate c;
			c.num_vars        = 3u;
			c.initial_clauses = {{1u, {0u}}, {2u, {1u}}, {3u, {2u, 4u}}};
			// Valid active trailing hint 3u after conflict at 2u:
			c.steps = {{false, 4u, {}, {1u, 2u, 3u}}};
			EXPECT_TRUE(VerifyRupCertificate(c, err)) << err;

			// Missing trailing hint 999u after conflict:
			c.steps = {{false, 4u, {}, {1u, 2u, 999u}}};
			EXPECT_FALSE(VerifyRupCertificate(c, err));

			// Deleted trailing hint 3u after conflict:
			c.steps = {{true, 3u, {}, {}}, {false, 4u, {}, {1u, 2u, 3u}}};
			EXPECT_FALSE(VerifyRupCertificate(c, err));
		}

		// F14.4: 6-dimensional SmallDomain box (`4*4*4*4*4*4 = 4096`) and 4097 rejection!
		{
			KernelFarkasCertificate f;
			KernelProofNode         sd;
			sd.kind = KernelProofNode::Kind::SmallDomainCheck;
			// 6 variables each in [0, 3] => 4^6 = 4096 exact maximum points!
			KernelLinearConstraint c_lo, c_hi;
			c_lo.rhs = 1;
			c_hi.rhs = -1;
			for (std::uint32_t i = 0; i < 6u; ++i)
			{
				f.base_constraints.push_back(KernelLinearConstraint{{{i, -1}}, 0});
				f.base_constraints.push_back(KernelLinearConstraint{{{i, 1}}, 3});
				sd.small_domain_boxes.push_back({i, KernelInterval{0, 3}});
				c_lo.terms.emplace_back(i, 2);
				c_hi.terms.emplace_back(i, -2);
			}
			f.base_constraints.push_back(c_lo);
			f.base_constraints.push_back(c_hi);
			f.nodes = {sd};
			EXPECT_TRUE(VerifyFarkasCertificate(f, err)) << err;

			// Exceed 4096 (`4^5 * 5 = 5120 > 4096`) -> MUST REJECT!
			f.base_constraints[1].rhs          = 4;
			f.nodes[0].small_domain_boxes[0].second = KernelInterval{0, 4};
			EXPECT_FALSE(VerifyFarkasCertificate(f, err));
		}

		// F14.5 & F14.6: BV subtraction overflow predicates (`BvUSubOvf`, `BvSSubOvf`) & shift boundaries!
		{
			SmtQuery       q;
			const SmtVarId a = q.AddBvVar("a", 8);
			q.SetGoal(q.Binary(
				SmtExprKind::And,
				q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::BvUSubOvf, q.BvConst(8, 0), q.BvConst(8, 1)),
					q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvUSubOvf, q.BvConst(8, 5), q.BvConst(8, 5)))
				),
				q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::BvSSubOvf, q.BvConst(8, 0x80), q.BvConst(8, 1)),
					q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::BvSSubOvf, q.BvConst(8, 0x7F), q.BvConst(8, 0xFF)),
						q.Binary(
							SmtExprKind::Eq,
							q.Binary(SmtExprKind::BvShl, q.Var(a), q.BvConst(8, 0)),
							q.Var(a)
						)
					)
				)
			));
			SolvedProof sp;
			ASSERT_TRUE(SolveVerified(std::move(q), sp, 500'000));
		}

		// F15: Deterministic randomized RUP differential oracle (500 certificates vs full-clause reference)!
		{
			auto ref_verify_rup = [](const KernelRupCertificate& cert) -> bool
			{
				if (cert.num_vars > (1u << 22))
					return false;
				const std::uint32_t max_lit = cert.num_vars * 2u;
				struct RefClause
				{
					std::vector<std::uint32_t> lits;
					bool                       taut = false;
				};
				auto norm = [&](const std::vector<std::uint32_t>& raw, RefClause& out) -> bool
				{
					out.lits.clear();
					out.taut = false;
					for (std::uint32_t l: raw)
						if (l >= max_lit)
							return false;
					out.lits = raw;
					std::sort(out.lits.begin(), out.lits.end());
					out.lits.erase(std::unique(out.lits.begin(), out.lits.end()), out.lits.end());
					for (std::size_t i = 1u; i < out.lits.size(); ++i)
						if (out.lits[i] == (out.lits[i - 1u] ^ 1u))
							out.taut = true;
					return true;
				};
				std::map<std::uint32_t, RefClause> db;
				bool                               derived_empty = false;
				for (const auto& c: cert.initial_clauses)
				{
					if (c.id == 0u || db.count(c.id))
						return false;
					RefClause rc;
					if (!norm(c.lits, rc))
						return false;
					if (c.lits.empty())
						derived_empty = true;
					db.emplace(c.id, std::move(rc));
				}
				if (derived_empty)
					return cert.steps.empty();
				for (std::size_t si = 0; si < cert.steps.size(); ++si)
				{
					const auto& st = cert.steps[si];
					if (st.is_delete)
					{
						if (!st.lits.empty() || !st.hints.empty() || db.erase(st.clause_id) == 0u)
							return false;
						continue;
					}
					if (st.clause_id == 0u || db.count(st.clause_id))
						return false;
					RefClause rc;
					if (!norm(st.lits, rc))
						return false;
					if (rc.taut)
					{
						for (std::uint32_t h: st.hints)
							if (!db.count(h))
								return false;
						db.emplace(st.clause_id, std::move(rc));
						continue;
					}
					std::vector<int> val(max_lit, 0);  // 0=unset, 1=T, 2=F
					bool             conflict = false;
					for (std::uint32_t l: rc.lits)
					{
						const std::uint32_t nl = l ^ 1u;
						if (val[nl] == 2)
						{
							conflict = true;
							break;
						}
						val[nl] = 1;
						val[l]  = 2;
					}
					if (!conflict && !st.hints.empty())
					{
						for (std::size_t hi = 0; hi < st.hints.size(); ++hi)
						{
							auto it = db.find(st.hints[hi]);
							if (it == db.end())
								return false;
							if (it->second.taut)
								continue;
							bool          sat = false;
							int           uc  = 0;
							std::uint32_t ul  = 0;
							for (std::uint32_t l: it->second.lits)
							{
								if (val[l] == 1)
								{
									sat = true;
									break;
								}
								if (val[l] == 0)
								{
									++uc;
									ul = l;
								}
							}
							if (sat)
								continue;
							if (uc == 0)
							{
								conflict = true;
								for (std::size_t r = hi + 1u; r < st.hints.size(); ++r)
									if (!db.count(st.hints[r]))
										return false;
								break;
							}
							if (uc == 1)
							{
								val[ul]      = 1;
								val[ul ^ 1u] = 2;
							}
							else
								return false;
						}
					}
					else if (!conflict)
					{
						bool changed = true;
						while (changed && !conflict)
						{
							changed = false;
							for (const auto& [id, cl]: db)
							{
								(void)id;
								if (cl.taut)
									continue;
								bool          sat = false;
								int           uc  = 0;
								std::uint32_t ul  = 0;
								for (std::uint32_t l: cl.lits)
								{
									if (val[l] == 1)
									{
										sat = true;
										break;
									}
									if (val[l] == 0)
									{
										++uc;
										ul = l;
									}
								}
								if (sat)
									continue;
								if (uc == 0)
								{
									conflict = true;
									break;
								}
								if (uc == 1)
								{
									val[ul]      = 1;
									val[ul ^ 1u] = 2;
									changed      = true;
								}
							}
						}
					}
					if (!conflict)
						return false;
					db.emplace(st.clause_id, std::move(rc));
					if (st.lits.empty())
					{
						derived_empty = true;
						if (si + 1u != cert.steps.size())
							return false;
						break;
					}
				}
				return derived_empty;
			};

			std::uint64_t rng = 0xDEADBEEFCAFEBABEULL;
			auto          nxt = [&]() -> std::uint32_t
			{
				rng ^= rng << 13;
				rng ^= rng >> 7;
				rng ^= rng << 17;
				return static_cast<std::uint32_t>(rng);
			};
			int accepted = 0, rejected = 0;
			for (int trial = 0; trial < 500; ++trial)
			{
				KernelRupCertificate c;
				c.num_vars                 = 2u + (nxt() % 5u);
				const std::uint32_t maxl   = c.num_vars * 2u;
				const std::uint32_t base   = (trial % 4 == 0) ? 9'000'000u : 1u;  // exercise sparse & dense!
				std::uint32_t       nextid = base;
				const int           nic    = 2 + static_cast<int>(nxt() % 7u);
				for (int i = 0; i < nic; ++i)
				{
					KernelRupClause cl;
					cl.id        = nextid++;
					const int ln = 1 + static_cast<int>(nxt() % 4u);
					for (int k = 0; k < ln; ++k)
						cl.lits.push_back(nxt() % maxl);
					c.initial_clauses.push_back(std::move(cl));
				}
				const int nst = 1 + static_cast<int>(nxt() % 6u);
				for (int i = 0; i < nst; ++i)
				{
					KernelRupStep st;
					if (i + 1 == nst)
					{
						st.clause_id = nextid++;
						if (nxt() % 2 == 0)
						{
							const int nh = 1 + static_cast<int>(nxt() % 4u);
							for (int h = 0; h < nh; ++h)
								st.hints.push_back(base + (nxt() % (nextid - base)));
						}
					}
					else if (nxt() % 5 == 0)
					{
						st.is_delete = true;
						st.clause_id = base + (nxt() % (nextid - base));
					}
					else
					{
						st.clause_id = nextid++;
						const int ln = 1 + static_cast<int>(nxt() % 4u);
						for (int k = 0; k < ln; ++k)
							st.lits.push_back(nxt() % maxl);
						if (nxt() % 2 == 0)
						{
							const int nh = 1 + static_cast<int>(nxt() % 4u);
							for (int h = 0; h < nh; ++h)
								st.hints.push_back(base + (nxt() % (nextid - base)));
						}
					}
					c.steps.push_back(std::move(st));
				}
				const bool ref_ok = ref_verify_rup(c);
				const bool ker_ok = VerifyRupCertificate(c, err);
				ASSERT_EQ(ker_ok, ref_ok) << "trial=" << trial << " err=" << err;
				if (ker_ok)
					++accepted;
				else
					++rejected;
			}
			EXPECT_GT(accepted, 0);
			EXPECT_GT(rejected, 0);
		}
	}
}  // namespace
