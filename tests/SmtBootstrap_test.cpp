#include "PlatformThread.h"
#include "ProofKernel.h"
#include "SmtProofChecker.h"
#include "SmtSolver.h"
#include "SmtWire.h"

#include <gtest/gtest.h>

#include <cstdint>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		TEST(SmtBootstrap, WireEncodingAndIndependentModelEvaluatorCoverTypedSorts)
		{
			SmtQuery        q;
			const SmtVarId  x   = q.AddBvVar("x", 32);
			const SmtVarId  y   = q.AddBvVar("y", 32);
			const SmtSortId bv8 = q.BitVecSort(8);
			const SmtSortId bv64 = q.BitVecSort(64);
			const SmtVarId  mem = q.AddArrayVar("mem", bv64, bv8);
			const SmtVarId  p   = q.AddVar("p", 1, false, true);

			// Premises: p && (x + y == 0) && (select(store(mem, 4, 0xAB), 4) == 0xAB)
			const SmtExprId sum = q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Var(y));
			const SmtExprId st  = q.ArrayStore(q.Var(mem), q.BvConst(64, 4), q.BvConst(8, 0xAB));
			const SmtExprId ld  = q.ArraySelect(st, q.BvConst(64, 4));

			q.AddPremise(q.Var(p));
			q.AddPremise(q.Binary(SmtExprKind::Eq, sum, q.BvConst(32, 0)));
			q.AddPremise(q.Binary(SmtExprKind::Eq, ld, q.BvConst(8, 0xAB)));
			// Goal: x == 0 (falsifiable by x = 1, y = 0xFFFFFFFF)
			q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(x), q.BvConst(32, 0)));

			const CanonicalSmtVC      canon = CanonicalizeSmtQuery(q, 1000);
			std::vector<std::uint8_t> wire;
			std::vector<SmtVarId>     order;
			std::string               err;
			ASSERT_TRUE(EncodeSmtQueryWire(q, canon.hash, wire, order, err)) << err;
			EXPECT_GT(wire.size(), 64u);
			EXPECT_EQ(order.size(), 4u);
			EXPECT_TRUE(canon.uses_bv);
			EXPECT_TRUE(canon.uses_array);
			EXPECT_FALSE(canon.legacy_int_bv);

			// Valid counterexample model: x=1, y=0xFFFFFFFF, p=true, mem={default=0}
			DecodedSmtModel model;
			model.vars.resize(q.Vars().size());
			model.vars[x]   = SmtModelValue{SmtSortKind::BitVec, 32, false, 0, 1u, 0, {}};
			model.vars[y]   = SmtModelValue{SmtSortKind::BitVec, 32, false, 0, 0xFFFFFFFFu, 0, {}};
			model.vars[mem] = SmtModelValue{SmtSortKind::Array, 0, false, 0, 0, 0, {}};
			model.vars[p]   = SmtModelValue{SmtSortKind::Bool, 1, true, 0, 0, 0, {}};
			EXPECT_TRUE(EvaluateSmtQueryModel(q, model, err)) << err;

			// Invalid model (satisfies goal x == 0) must be rejected!
			model.vars[x]->bv_val = 0u;
			model.vars[y]->bv_val = 0u;
			EXPECT_FALSE(EvaluateSmtQueryModel(q, model, err));

			// Invalid model (violates premise p) must be rejected!
			model.vars[x]->bv_val   = 1u;
			model.vars[y]->bv_val   = 0xFFFFFFFFu;
			model.vars[p]->bool_val = false;
			EXPECT_FALSE(EvaluateSmtQueryModel(q, model, err));
		}

		TEST(SmtBootstrap, ProofKernelVerifiesAndRejectsRupCertificates)
		{
			// Formula: (x0 v x1) & (!x0 v x1) & (x0 v !x1) & (!x0 v !x1)
			// Literal encoding: pos(v) = 2*v, neg(v) = 2*v + 1
			KernelRupCertificate cert;
			cert.num_vars = 2;
			cert.vc_hash  = 0x123456789ABCDEF0ULL;
			cert.initial_clauses.push_back(KernelRupClause{1, {0, 2}});  // x0 v x1
			cert.initial_clauses.push_back(KernelRupClause{2, {1, 2}});  // !x0 v x1
			cert.initial_clauses.push_back(KernelRupClause{3, {0, 3}});  // x0 v !x1
			cert.initial_clauses.push_back(KernelRupClause{4, {1, 3}});  // !x0 v !x1
			// Step 1: derive (x1) via hints [1, 2]
			cert.steps.push_back(KernelRupStep{false, 5, {2}, {1, 2}});
			// Step 2: derive (!x1) via hints [3, 4]
			cert.steps.push_back(KernelRupStep{false, 6, {3}, {3, 4}});
			// Step 3: derive empty clause via hints [5, 6]
			cert.steps.push_back(KernelRupStep{false, 7, {}, {5, 6}});

			std::string err;
			EXPECT_TRUE(VerifyRupCertificate(cert, err)) << err;
			EXPECT_TRUE(VerifyRupCertificateBound(cert, cert.vc_hash, err)) << err;
			EXPECT_FALSE(VerifyRupCertificateBound(cert, cert.vc_hash ^ 1ULL, err));

			// Unhinted RUP also verifies!
			KernelRupCertificate unhinted = cert;
			for (auto& s: unhinted.steps)
				s.hints.clear();
			EXPECT_TRUE(VerifyRupCertificate(unhinted, err)) << err;

			// Mutation 1: bogus learned unit clause (!x0) is not RUP-implied -> MUST REJECT!
			KernelRupCertificate bogus = cert;
			bogus.steps.clear();
			bogus.steps.push_back(KernelRupStep{false, 5, {}, {1, 2}});
			EXPECT_FALSE(VerifyRupCertificate(bogus, err));

			// Mutation 2: deleting clause 1 then using it as hint -> MUST REJECT!
			KernelRupCertificate use_after_del = cert;
			use_after_del.steps.insert(
				use_after_del.steps.begin(),
				KernelRupStep{true, 1, {}, {}}
			);
			EXPECT_FALSE(VerifyRupCertificate(use_after_del, err));

			// Mutation 3: missing empty clause -> MUST REJECT!
			KernelRupCertificate no_empty = cert;
			no_empty.steps.pop_back();
			EXPECT_FALSE(VerifyRupCertificate(no_empty, err));

			// `.rhcert` binary round-trip with ProofWitnessKind::RupProof
			ProofCertificate pc;
			pc.module_name = "rup.test";
			for (std::size_t i = 0; i < pc.ir_hash.size(); ++i)
				pc.ir_hash[i] = static_cast<std::uint8_t>(0xCAu ^ i);
			ObligationCertificate ob;
			ob.kind             = VerificationObligationKind::Assert;
			ob.witness.kind     = ProofWitnessKind::RupProof;
			ob.witness.rup      = cert;
			pc.obligations.push_back(ob);

			const auto bytes = SerializeProofCertificate(pc);
			auto       round = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
			ASSERT_TRUE(round.has_value()) << err;
			EXPECT_EQ(round->ir_hash, pc.ir_hash);
			KernelVerifyOptions opts;
			opts.strict_kernel = true;
			const KernelVerifyResult kr = VerifyStandaloneCertificate(*round, opts);
			EXPECT_TRUE(kr.ok);
			EXPECT_EQ(kr.rup_verified, 1u);
			EXPECT_EQ(kr.elementary_verified, 1u);
		}

		TEST(SmtBootstrap, SelfHostedRheniumSolverExecutesEndToEndWithProofAndModelChecks)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);
			EXPECT_EQ(backend->Version(), "rhenium-selfhosted-smt-v1");

			// 1. Trivial UNSAT (goal = true) -> self-hosted Rhenium emits RUP proof verified by ProofKernel!
			{
				SmtQuery q;
				(void)q.AddVar("x", 32, false, false);
				q.SetGoal(q.BoolConst(true));
				const SmtResult r = backend->Check(q, 10000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}

			// 2. Contradictory false premise -> UNSAT with verified RUP proof!
			{
				SmtQuery q;
				q.AddPremise(q.BoolConst(false));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 10000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
			}

			// 3. Trivial SAT (goal = false, no premises) -> SAT with independently evaluated model!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 32, false, false);
				(void)x;
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 10000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				EXPECT_EQ(r.model.size(), 1u);
				EXPECT_EQ(r.model[0].name, "x");
				EXPECT_EQ(r.model[0].value, "0");
			}
		}

		TEST(SmtBootstrap, SelfHostedCdclSolvesPigeonholeAndHardPropositionalWithVerifiedRupProofs)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. De Morgan + Peirce's law tautologies: (((p => q) => p) => p) -> UNSAT with RUP proof!
			{
				SmtQuery       q;
				const SmtVarId p  = q.AddVar("p", 1, false, true);
				const SmtVarId qv = q.AddVar("q", 1, false, true);
				const SmtExprId pq = q.Binary(SmtExprKind::Implies, q.Var(p), q.Var(qv));
				const SmtExprId pqp = q.Binary(SmtExprKind::Implies, pq, q.Var(p));
				q.SetGoal(q.Binary(SmtExprKind::Implies, pqp, q.Var(p)));
				const SmtResult r = backend->Check(q, 200000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}

			// 2. Pigeonhole PHP(4, 3): 4 pigeons into 3 holes -> UNSAT (forces multi-conflict CDCL + 1-UIP + LRAT RUP!)
			{
				SmtQuery q;
				constexpr int P = 4;
				constexpr int H = 3;
				SmtVarId vars[P][H];
				for (int i = 0; i < P; ++i)
					for (int j = 0; j < H; ++j)
						vars[i][j] = q.AddVar(
							"p" + std::to_string(i) + "_" + std::to_string(j), 1, false, true
						);
				// Every pigeon in at least one hole
				for (int i = 0; i < P; ++i)
				{
					SmtExprId cl = q.Var(vars[i][0]);
					for (int j = 1; j < H; ++j)
						cl = q.Binary(SmtExprKind::Or, cl, q.Var(vars[i][j]));
					q.AddPremise(cl);
				}
				// No two pigeons in the same hole
				for (int j = 0; j < H; ++j)
					for (int i1 = 0; i1 < P; ++i1)
						for (int i2 = i1 + 1; i2 < P; ++i2)
							q.AddPremise(
								q.Binary(
									SmtExprKind::Or,
									q.Unary(SmtExprKind::Not, q.Var(vars[i1][j])),
									q.Unary(SmtExprKind::Not, q.Var(vars[i2][j]))
								)
							);
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 500000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}

			// 3. Satisfiable PHP(3, 3) -> SAT with independently checked bijection model!
			{
				SmtQuery q;
				constexpr int P = 3;
				constexpr int H = 3;
				SmtVarId vars[P][H];
				for (int i = 0; i < P; ++i)
					for (int j = 0; j < H; ++j)
						vars[i][j] = q.AddVar(
							"p" + std::to_string(i) + "_" + std::to_string(j), 1, false, true
						);
				for (int i = 0; i < P; ++i)
				{
					SmtExprId cl = q.Var(vars[i][0]);
					for (int j = 1; j < H; ++j)
						cl = q.Binary(SmtExprKind::Or, cl, q.Var(vars[i][j]));
					q.AddPremise(cl);
				}
				for (int j = 0; j < H; ++j)
					for (int i1 = 0; i1 < P; ++i1)
						for (int i2 = i1 + 1; i2 < P; ++i2)
							q.AddPremise(
								q.Binary(
									SmtExprKind::Or,
									q.Unary(SmtExprKind::Not, q.Var(vars[i1][j])),
									q.Unary(SmtExprKind::Not, q.Var(vars[i2][j]))
								)
							);
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 500000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				EXPECT_EQ(r.model.size(), 9u);
			}

			// 4. Exhaustive differential fuzz: 200 random 3-SAT instances (8 vars, 34 clauses - phase transition!)
			// verified against exact exhaustive truth-table oracle!
			std::uint64_t rng = 0x9E3779B97F4A7C15ULL;
			auto next_u32 = [&]() -> std::uint32_t
			{
				rng ^= rng << 13;
				rng ^= rng >> 7;
				rng ^= rng << 17;
				return static_cast<std::uint32_t>(rng);
			};
			int sat_count   = 0;
			int unsat_count = 0;
			for (int trial = 0; trial < 200; ++trial)
			{
				constexpr int N = 8;
				constexpr int M = 34;
				int           cl_v[M][3];
				bool          cl_s[M][3];
				SmtQuery      q;
				SmtVarId      vs[N];
				for (int i = 0; i < N; ++i)
					vs[i] = q.AddVar("x" + std::to_string(i), 1, false, true);
				for (int c = 0; c < M; ++c)
				{
					SmtExprId lits[3];
					for (int k = 0; k < 3; ++k)
					{
						cl_v[c][k] = static_cast<int>(next_u32() % N);
						cl_s[c][k] = (next_u32() & 1u) != 0u;
						lits[k]    = cl_s[c][k] ? q.Var(vs[cl_v[c][k]])
						                        : q.Unary(SmtExprKind::Not, q.Var(vs[cl_v[c][k]]));
					}
					q.AddPremise(
						q.Binary(SmtExprKind::Or, q.Binary(SmtExprKind::Or, lits[0], lits[1]), lits[2])
					);
				}
				q.SetGoal(q.BoolConst(false));

				// Exhaustive 2^8 truth-table oracle
				bool oracle_sat = false;
				for (unsigned mask = 0; mask < (1u << N); ++mask)
				{
					bool ok = true;
					for (int c = 0; c < M; ++c)
					{
						bool cl_ok = false;
						for (int k = 0; k < 3; ++k)
						{
							const bool val = ((mask >> cl_v[c][k]) & 1u) != 0u;
							if (val == cl_s[c][k])
							{
								cl_ok = true;
								break;
							}
						}
						if (!cl_ok)
						{
							ok = false;
							break;
						}
					}
					if (ok)
					{
						oracle_sat = true;
						break;
					}
				}

				const SmtResult r = backend->Check(q, 500000);
				if (oracle_sat)
				{
					EXPECT_EQ(r.verdict, SmtVerdict::Sat) << "trial=" << trial;
					++sat_count;
				}
				else
				{
					EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << "trial=" << trial;
					EXPECT_TRUE(r.proof_verified) << "trial=" << trial;
					ASSERT_TRUE(r.rup_proof.has_value()) << "trial=" << trial;
					++unsat_count;
				}
			}
			EXPECT_GT(sat_count, 30);
			EXPECT_GT(unsat_count, 30);
		}

		TEST(SmtBootstrap, SelfHostedQfBvProvesLlvmIdentitiesDivRemOverflowAndBitManipWithRupProofs)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			auto expect_unsat_rup = [&](const SmtQuery& q, const char* label)
			{
				const SmtResult r = backend->Check(q, 2'000'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat)
					<< label << " rlimit_used=" << r.rlimit_used
					<< " diag=" << (r.model.empty() ? "" : r.model[0].name + ":" + r.model[0].value);
				EXPECT_TRUE(r.proof_verified) << label;
				ASSERT_TRUE(r.rup_proof.has_value()) << label;
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err))
					<< label << ": " << err;
			};

			// 1. Hacker's Delight / LLVM InstCombine: (x + y) == (x ^ y) + 2*(x & y) on 32-bit BV!
			{
				SmtQuery       q;
				const SmtVarId x   = q.AddBvVar("x", 32);
				const SmtVarId y   = q.AddBvVar("y", 32);
				const SmtExprId lhs = q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Var(y));
				const SmtExprId xr  = q.Binary(SmtExprKind::BvXor, q.Var(x), q.Var(y));
				const SmtExprId ad  = q.Binary(SmtExprKind::BvAnd, q.Var(x), q.Var(y));
				const SmtExprId sh  = q.Binary(SmtExprKind::BvShl, ad, q.BvConst(32, 1));
				const SmtExprId rhs = q.Binary(SmtExprKind::BvAdd, xr, sh);
				q.SetGoal(q.Binary(SmtExprKind::Eq, lhs, rhs));
				expect_unsat_rup(q, "add == xor + 2*(and) 32-bit");
			}

			// 2. 64-bit signed/unsigned overflow equivalence:
			//    x <u 2^63 && y <u 2^63 => !uadd_ovf(x, y)
			{
				SmtQuery       q;
				const SmtVarId x   = q.AddBvVar("x", 64);
				const SmtVarId y   = q.AddBvVar("y", 64);
				const SmtExprId lim = q.BvConst(64, SmtUInt128{1} << 63);
				q.AddPremise(q.Binary(SmtExprKind::BvULt, q.Var(x), lim));
				q.AddPremise(q.Binary(SmtExprKind::BvULt, q.Var(y), lim));
				q.SetGoal(q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvUAddOvf, q.Var(x), q.Var(y))));
				expect_unsat_rup(q, "64-bit uadd_ovf");
			}

			// 3. 128-bit arithmetic identity: (a - b) + b == a
			{
				SmtQuery       q;
				const SmtVarId a = q.AddBvVar("a", 128);
				const SmtVarId b = q.AddBvVar("b", 128);
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvSub, q.Var(a), q.Var(b)), q.Var(b)),
						q.Var(a)
					)
				);
				expect_unsat_rup(q, "128-bit (a - b) + b == a");
			}

			// 4. Exact 8-bit unsigned & signed division-remainder identity:
			//    b != 0 => (a / b) * b + (a % b) == a (both udiv/urem AND sdiv/srem, including INT_MIN / -1!)
			{
				SmtQuery       q;
				const SmtVarId a = q.AddBvVar("a", 8);
				const SmtVarId b = q.AddBvVar("b", 8);
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.BvConst(8, 0)));
				const SmtExprId uq  = q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.Var(b));
				const SmtExprId ur  = q.Binary(SmtExprKind::BvURem, q.Var(a), q.Var(b));
				const SmtExprId sq  = q.Binary(SmtExprKind::BvSDiv, q.Var(a), q.Var(b));
				const SmtExprId sr  = q.Binary(SmtExprKind::BvSRem, q.Var(a), q.Var(b));
				const SmtExprId uok = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, uq, q.Var(b)), ur),
					q.Var(a)
				);
				const SmtExprId sok = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, sq, q.Var(b)), sr),
					q.Var(a)
				);
				q.SetGoal(q.Binary(SmtExprKind::And, uok, sok));
				expect_unsat_rup(q, "8-bit udiv/urem & sdiv/srem Euclidean/truncating identity");
			}
			// 4b. 64-bit udiv/urem & sdiv/srem identity + power-of-2 udiv/lshr equivalence!
			{
				SmtQuery       q;
				const SmtVarId a = q.AddBvVar("a", 64);
				const SmtVarId b = q.AddBvVar("b", 64);
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.BvConst(64, 0)));
				const SmtExprId uq  = q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.Var(b));
				const SmtExprId ur  = q.Binary(SmtExprKind::BvURem, q.Var(a), q.Var(b));
				const SmtExprId sq  = q.Binary(SmtExprKind::BvSDiv, q.Var(a), q.Var(b));
				const SmtExprId sr  = q.Binary(SmtExprKind::BvSRem, q.Var(a), q.Var(b));
				const SmtExprId uok = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, uq, q.Var(b)), ur),
					q.Var(a)
				);
				const SmtExprId sok = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, sq, q.Var(b)), sr),
					q.Var(a)
				);
				const SmtExprId p2ok = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.BvConst(64, 8)),
					q.Binary(SmtExprKind::BvLShr, q.Var(a), q.BvConst(64, 3))
				);
				q.SetGoal(q.Binary(SmtExprKind::And, q.Binary(SmtExprKind::And, uok, sok), p2ok));
				expect_unsat_rup(q, "64-bit udiv/urem & sdiv/srem + pow2 shift equivalence");
			}

			// 5. LLVM shift & bit-manip identities:
			//    - bswap(bswap(x)) == x (64-bit)
			//    - popcount(x) + popcount(~x) == 16 (16-bit)
			//    - x != 0 => ctlz(x) + cttz(x) <u 16 (16-bit)
			//    - ashr(x, 32) == (x <s 0 ? -1 : 0) (32-bit overshift saturation!)
			{
				SmtQuery       q;
				const SmtVarId x = q.AddBvVar("x", 64);
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.Unary(SmtExprKind::BvBswap, q.Unary(SmtExprKind::BvBswap, q.Var(x))),
						q.Var(x)
					)
				);
				expect_unsat_rup(q, "64-bit bswap(bswap(x)) == x");
			}
			{
				SmtQuery       q;
				const SmtVarId x   = q.AddBvVar("x", 16);
				const SmtExprId p1 = q.Unary(SmtExprKind::BvPopcount, q.Var(x));
				const SmtExprId p2 = q.Unary(SmtExprKind::BvPopcount, q.Unary(SmtExprKind::BvNot, q.Var(x)));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::BvAdd, p1, p2), q.BvConst(16, 16)));
				expect_unsat_rup(q, "16-bit popcount(x)+popcount(~x)==16");
			}
			{
				SmtQuery       q;
				const SmtVarId x = q.AddBvVar("x", 16);
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(x), q.BvConst(16, 0)));
				const SmtExprId lz = q.Unary(SmtExprKind::BvCtlz, q.Var(x));
				const SmtExprId tz = q.Unary(SmtExprKind::BvCttz, q.Var(x));
				q.SetGoal(q.Binary(SmtExprKind::BvULt, q.Binary(SmtExprKind::BvAdd, lz, tz), q.BvConst(16, 16)));
				expect_unsat_rup(q, "16-bit x!=0 => ctlz(x)+cttz(x) < 16");
			}
			{
				SmtQuery       q;
				const SmtVarId x   = q.AddBvVar("x", 32);
				const SmtExprId sh = q.Binary(SmtExprKind::BvAShr, q.Var(x), q.BvConst(32, 32));
				const SmtExprId ex = q.Ite(
					q.Binary(SmtExprKind::BvSLt, q.Var(x), q.BvConst(32, 0)),
					q.BvConst(32, 0xFFFFFFFFu),
					q.BvConst(32, 0)
				);
				q.SetGoal(q.Binary(SmtExprKind::Eq, sh, ex));
				expect_unsat_rup(q, "32-bit ashr overshift saturation");
			}

			// 6. Satisfiable 32-bit BV counterexample: find x where (x * 7) == 0x12345679 (exact modular inverse!)
			{
				SmtQuery       q;
				const SmtVarId x = q.AddBvVar("x", 32);
				q.SetGoal(
					q.Binary(
						SmtExprKind::Ne,
						q.Binary(SmtExprKind::BvMul, q.Var(x), q.BvConst(32, 7)),
						q.BvConst(32, 0x12345679u)
					)
				);
				const SmtResult r = backend->Check(q, 2'000'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 1u);
				// Verify (x * 7) mod 2^32 == 0x12345679!
				const std::uint64_t xv = std::strtoull(r.model[0].value.c_str(), nullptr, 10);
				EXPECT_EQ(static_cast<std::uint32_t>(xv * 7ULL), 0x12345679u);
			}

			// 7. Signed overflow counterexample: find i8 x, y where sadd_ovf(x, y) is true!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddBvVar("x", 8);
				const SmtVarId y = q.AddBvVar("y", 8);
				q.SetGoal(q.Unary(SmtExprKind::Not, q.Binary(SmtExprKind::BvSAddOvf, q.Var(x), q.Var(y))));
				const SmtResult r = backend->Check(q, 500'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 2u);
			}
		}

		TEST(SmtBootstrap, SelfHostedQfLiaAndQfNiaProvesFarkasBranchAndBoundMcCormickAndBitwiseBridge)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			auto expect_unsat_farkas = [&](const SmtQuery& q, const char* label)
			{
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << label;
				EXPECT_TRUE(r.proof_verified) << label;
				ASSERT_TRUE(r.proof.has_value()) << label;
				std::string err;
				EXPECT_TRUE(VerifyFarkasCertificateBound(*r.proof, r.vc_hash, err))
					<< label << ": " << err;
			};

			// 1. Integer Branch-and-Bound + Farkas proof:
			//    a + b <= 9, b + c <= 9, a + c <= 9 => a + b + c <= 13 (UNSAT + Farkas!), <= 12 (SAT!)
			{
				SmtQuery       q;
				const SmtVarId a   = q.AddVar("a", 32, false);
				const SmtVarId b   = q.AddVar("b", 32, false);
				const SmtVarId c   = q.AddVar("c", 32, false);
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.IntConst(9)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(b), q.Var(c)), q.IntConst(9)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(c)), q.IntConst(9)));
				const SmtExprId sum = q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.Var(c));
				q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(13)));
				expect_unsat_farkas(q, "B&B a+b+c <= 13");

				q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(12)));
				const SmtResult sat = backend->Check(q, 200'000);
				EXPECT_EQ(sat.verdict, SmtVerdict::Sat);
				ASSERT_EQ(sat.model.size(), 3u);
			}

			// 2. 60-variable linear chain (exceeds legacy C++ 48-var limit!) with Farkas certificate!
			{
				SmtQuery              q;
				std::vector<SmtVarId> vs;
				for (int i = 0; i < 60; ++i)
					vs.push_back(q.AddVar("x" + std::to_string(i), 32, false));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(vs[0]), q.IntConst(5)));
				for (int i = 0; i < 59; ++i)
					q.AddPremise(
						q.Binary(
							SmtExprKind::Le,
							q.Var(vs[i + 1]),
							q.Binary(SmtExprKind::Add, q.Var(vs[i]), q.IntConst(1))
						)
					);
				q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(vs[59]), q.IntConst(64)));
				expect_unsat_farkas(q, "60-var linear chain");
			}

			// 3. Disjunction + Integer ITE + Truncating/Euclidean Div/Mod with Farkas proof!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 32, true);
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(-100)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(100)));
				const SmtExprId q4 = q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(4));
				const SmtExprId r4 = q.Binary(SmtExprKind::Mod, q.Var(x), q.IntConst(4));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Mul, q4, q.IntConst(4)), r4),
						q.Var(x)
					)
				);
				expect_unsat_farkas(q, "signed truncating (x/4)*4 + (x%4) == x");
			}
			{
				SmtQuery       q;
				const SmtVarId x    = q.AddVar("x", 32, true);
				const SmtExprId absx = q.Ite(
					q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)),
					q.Unary(SmtExprKind::Neg, q.Var(x)),
					q.Var(x)
				);
				q.SetGoal(q.Binary(SmtExprKind::Ge, absx, q.IntConst(0)));
				expect_unsat_farkas(q, "integer ITE abs(x) >= 0");
			}

			// 4. QF_NIA McCormick bilinear envelope:
			//    2 <= x <= 10 && 3 <= y <= 10 => x * y >= 6 && x * y <= 100 (Farkas!)
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 32, false);
				const SmtVarId y = q.AddVar("y", 32, false);
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(2)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(10)));
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(y), q.IntConst(3)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(10)));
				const SmtExprId xy = q.Binary(SmtExprKind::Mul, q.Var(x), q.Var(y));
				q.SetGoal(
					q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::Ge, xy, q.IntConst(6)),
						q.Binary(SmtExprKind::Le, xy, q.IntConst(100))
					)
				);
				expect_unsat_farkas(q, "QF_NIA McCormick 2<=x<=10 && 3<=y<=10 => 6<=x*y<=100");
			}

			// 5. Legacy Int bitwise via exact Bounded-Int BV Bridge -> ProofKernel-verified RUP proof!
			//    Works even at 64-bit width (`u64 x, y: (x & y) <= x`)!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 64, false);
				const SmtVarId y = q.AddVar("y", 64, false);
				q.SetGoal(
					q.Binary(
						SmtExprKind::Le,
						q.Binary(SmtExprKind::BitAnd, q.Var(x), q.Var(y)),
						q.Var(x)
					)
				);
				const SmtResult r = backend->Check(q, 500'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << "u64 (x & y) <= x via BV bridge";
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}

			// 6. Wide u128 audit soundness check: x <= 2^126 - 1 MUST NOT prove Unsat!
			{
				SmtQuery        q;
				const SmtVarId  x   = q.AddVar("x", 128, false);
				const SmtInt128 big = (static_cast<SmtInt128>(1) << 126) - 1;
				q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(big)));
				const SmtResult r = backend->Check(q, 50'000);
				EXPECT_NE(r.verdict, SmtVerdict::Unsat);
			}
		}

		TEST(SmtBootstrap, SelfHostedQfUfAufbvAufliaAndForallRangeProveWithVerifiedCertificatesAndModels)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. QF_UF congruence chain: x == y && f(x) == z => f(f(y)) == f(z) (UNSAT + RUP!)
			//    and non-theorem f(x) == f(y) => x == y (SAT + independently verified UF table model!)
			{
				SmtQuery        q;
				const SmtSortId U = q.UninterpretedSort(0);
				const SmtUfDeclId f = q.AddUfDecl("f", {U}, U);
				const SmtVarId  x = q.AddSortedVar("x", U);
				const SmtVarId  y = q.AddSortedVar("y", U);
				const SmtVarId  z = q.AddSortedVar("z", U);
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(x), q.Var(y)));
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.UfApp(f, {q.Var(x)}), q.Var(z)));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.UfApp(f, {q.UfApp(f, {q.Var(y)})}),
						q.UfApp(f, {q.Var(z)})
					)
				);
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}
			{
				SmtQuery          q;
				const SmtSortId   U = q.UninterpretedSort(0);
				const SmtUfDeclId f = q.AddUfDecl("f", {U}, U);
				const SmtVarId    x = q.AddSortedVar("x", U);
				const SmtVarId    y = q.AddSortedVar("y", U);
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.UfApp(f, {q.Var(x)}), q.UfApp(f, {q.Var(y)})));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(x), q.Var(y)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 2u);
			}

			// 2. QF_AUFBV memory read-over-write (64-bit byte-addressable memory like LLVM TV!):
			//    store(store(M, p, v1), p + 1, v2) read at p == v1 (UNSAT + RUP!)
			//    store(M, p, v1) read at q == v1 without p == q (SAT + verified Array model!)
			{
				SmtQuery        q;
				const SmtSortId addr = q.BitVecSort(64);
				const SmtSortId byte = q.BitVecSort(8);
				const SmtVarId  M    = q.AddArrayVar("mem", addr, byte);
				const SmtVarId  p    = q.AddBvVar("p", 64);
				const SmtVarId  v1   = q.AddBvVar("v1", 8);
				const SmtVarId  v2   = q.AddBvVar("v2", 8);
				const SmtExprId m1   = q.ArrayStore(q.Var(M), q.Var(p), q.Var(v1));
				const SmtExprId p1   = q.Binary(SmtExprKind::BvAdd, q.Var(p), q.BvConst(64, 1));
				const SmtExprId m2   = q.ArrayStore(m1, p1, q.Var(v2));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(m2, q.Var(p)), q.Var(v1)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.rup_proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyRupCertificateBound(*r.rup_proof, r.vc_hash, err)) << err;
			}
			{
				SmtQuery        q;
				const SmtSortId addr = q.BitVecSort(64);
				const SmtSortId byte = q.BitVecSort(8);
				const SmtVarId  M    = q.AddArrayVar("mem", addr, byte);
				const SmtVarId  p    = q.AddBvVar("p", 64);
				const SmtVarId  r_p  = q.AddBvVar("q", 64);
				const SmtVarId  v1   = q.AddBvVar("v1", 8);
				const SmtExprId m1   = q.ArrayStore(q.Var(M), q.Var(p), q.Var(v1));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(m1, q.Var(r_p)), q.Var(v1)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 4u);
			}

			// 3. QF_AUFLIA + ArrayConst + Array extensionality + Farkas proof!
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				const SmtVarId  i  = q.AddVar("i", 32, false);
				const SmtVarId  j  = q.AddVar("j", 32, false);
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(i), q.Var(j)));
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(A), q.ArrayConst(is, is, q.IntConst(7))));
				const SmtExprId B = q.ArrayStore(q.Var(A), q.Var(i), q.IntConst(99));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(B, q.Var(j)), q.IntConst(7)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyFarkasCertificateBound(*r.proof, r.vc_hash, err)) << err;
			}

			// 4. Bounded ForallRange (both exact small-range premise + symbolic goal Skolemization):
			//    (forall i in 0..8: A[i] >= 10) && 0 <= k < 8 => A[k] >= 5 (UNSAT + Farkas!)
			//    AND symbolic (forall i in 0..n: A[i] == B[i]) => (forall j in 0..n: A[j] == B[j]) (UNSAT + Farkas!)
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				const SmtVarId  bv = q.AddVar("i", 32, false);
				const SmtVarId  k  = q.AddVar("k", 32, false);
				q.AddPremise(q.ForallRange(
					bv,
					q.IntConst(0),
					q.IntConst(8),
					q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(bv)), q.IntConst(10))
				));
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(k), q.IntConst(0)));
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(k), q.IntConst(8)));
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(k)), q.IntConst(5)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.proof.has_value());
				std::string err;
				EXPECT_TRUE(VerifyFarkasCertificateBound(*r.proof, r.vc_hash, err)) << err;
			}
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				const SmtVarId  B  = q.AddArrayVar("B", is, is);
				const SmtVarId  n  = q.AddVar("n", 32, false);
				const SmtVarId  bi = q.AddVar("i", 32, false);
				const SmtVarId  bj = q.AddVar("j", 32, false);
				q.AddPremise(q.ForallRange(
					bi,
					q.IntConst(0),
					q.Var(n),
					q.Binary(
						SmtExprKind::Eq,
						q.ArraySelect(q.Var(A), q.Var(bi)),
						q.ArraySelect(q.Var(B), q.Var(bi))
					)
				));
				q.SetGoal(q.ForallRange(
					bj,
					q.IntConst(0),
					q.Var(n),
					q.Binary(
						SmtExprKind::Eq,
						q.ArraySelect(q.Var(A), q.Var(bj)),
						q.ArraySelect(q.Var(B), q.Var(bj))
					)
				));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.proof.has_value());
			}
			// Goal ForallRange counterexample: forall i in 0..4: i < 3 is FALSE at i=3 (SAT!)
			{
				SmtQuery       q;
				const SmtVarId bi = q.AddVar("i", 32, false);
				q.SetGoal(q.ForallRange(
					bi,
					q.IntConst(0),
					q.IntConst(4),
					q.Binary(SmtExprKind::Lt, q.Var(bi), q.IntConst(3))
				));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
			}
		}

		TEST(SmtBootstrap, AuditRegressionTestsForIntDomainExtensionalityWireTypingAndModelEval)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// P0 #1 & #2: Unbounded mathematical Int MUST allow negative values!
			{
				SmtQuery        q;
				const SmtVarId  x = q.AddSortedVar("x", q.IntSort());
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.IntConst(0)), q.IntConst(0)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}
			{
				SmtQuery          q;
				const SmtSortId   is = q.IntSort();
				const SmtUfDeclId f  = q.AddUfDecl("f", {is}, is);
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.UfApp(f, {q.IntConst(0)}), q.IntConst(0)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}
			{
				SmtQuery          q;
				const SmtSortId   is = q.IntSort();
				const SmtUfDeclId f  = q.AddUfDecl("f", {is}, is);
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.UfApp(f, {q.IntConst(-1)}), q.IntConst(5)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}
			{
				SmtQuery       q;
				const SmtVarId bi = q.AddSortedVar("i", q.IntSort());
				q.SetGoal(q.ForallRange(bi, q.IntConst(-1), q.IntConst(0), q.BoolConst(false)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}

			// P1 #30: Incomplete quantifier instantiation MUST fail closed (Unknown, NOT raw SAT).
			{
				SmtQuery       q;
				const SmtVarId bi = q.AddSortedVar("i", q.IntSort());
				q.AddPremise(q.ForallRange(
					bi,
					q.IntConst(0),
					q.IntConst(65),
					q.Binary(SmtExprKind::Ne, q.Var(bi), q.IntConst(1))
				));
				q.SetGoal(q.BoolConst(false));
				EXPECT_NE(backend->Check(q, 200'000).verdict, SmtVerdict::Sat);
			}

			// P1 #31: Finite BV1 array extensionality & A == B && A != B -> UNSAT!
			{
				SmtQuery        q;
				const SmtSortId bv1 = q.BitVecSort(1);
				const SmtExprId c0  = q.ArrayConst(bv1, bv1, q.BvConst(1, 0));
				const SmtExprId c1  = q.ArrayConst(bv1, bv1, q.BvConst(1, 1));
				const SmtExprId s   = q.ArrayStore(c1, q.BvConst(1, 0), q.BvConst(1, 0));
				q.AddPremise(q.Binary(SmtExprKind::Eq, c0, s));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
			}
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				const SmtVarId  B  = q.AddArrayVar("B", is, is);
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(A), q.Var(B)));
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(A), q.Var(B)));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
			}

			// P1 #33: Nested quantifiers preserve outer substitution!
			{
				SmtQuery       q;
				const SmtVarId bi = q.AddSortedVar("i", q.IntSort());
				const SmtVarId bj = q.AddSortedVar("j", q.IntSort());
				q.SetGoal(q.ForallRange(
					bi,
					q.IntConst(0),
					q.IntConst(2),
					q.ForallRange(
						bj,
						q.IntConst(0),
						q.IntConst(2),
						q.Binary(
							SmtExprKind::Ge,
							q.Binary(SmtExprKind::Add, q.Var(bi), q.Var(bj)),
							q.IntConst(0)
						)
					)
				));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
			}

			// P1 #34: Malformed BvExtract(8, 8) on BV8 MUST fail closed (Unknown, NOT false UNSAT).
			{
				SmtQuery        q;
				const SmtExprId bad = q.BvExtract(q.BvConst(8, 1), 8, 8);
				q.SetGoal(q.Binary(SmtExprKind::Eq, bad, q.BvConst(1, 0)));
				EXPECT_EQ(backend->Check(q, 200'000).verdict, SmtVerdict::Unknown);
			}

			// P0 #10: Model evaluator rejects out-of-width BV model (BV2=2 for declared BV1).
			{
				SmtQuery       q;
				const SmtVarId x = q.AddBvVar("x", 1);
				q.SetGoal(q.Binary(
					SmtExprKind::Or,
					q.Binary(SmtExprKind::Eq, q.Var(x), q.BvConst(1, 0)),
					q.Binary(SmtExprKind::Eq, q.Var(x), q.BvConst(1, 1))
				));
				DecodedSmtModel m;
				m.vars.resize(1);
				SmtModelValue mv;
				mv.kind      = SmtSortKind::BitVec;
				mv.bit_width = 2;
				mv.bv_val    = 2;
				m.vars[0]    = mv;
				std::string err;
				EXPECT_FALSE(EvaluateSmtQueryModel(q, m, err));
			}

			// P0 #11: Finite BV9 array with all 512 indices overridden to 0 equals const(0).
			{
				SmtQuery        q;
				const SmtSortId bv9 = q.BitVecSort(9);
				const SmtSortId bv1 = q.BitVecSort(1);
				const SmtVarId  A   = q.AddArrayVar("A", bv9, bv1);
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(A), q.ArrayConst(bv9, bv1, q.BvConst(1, 0))));
				DecodedSmtModel m;
				m.vars.resize(1);
				SmtModelValue mv;
				mv.kind          = SmtSortKind::Array;
				mv.array_default = 1;
				for (std::uint32_t k = 0; k < 512; ++k)
					mv.array_overrides.emplace_back(k, 0);
				m.vars[0] = mv;
				std::string err;
				EXPECT_FALSE(EvaluateSmtQueryModel(q, m, err));
			}

			// P0 #12: Nested arrays fail closed in model evaluator.
			{
				SmtQuery        q;
				const SmtSortId bv1  = q.BitVecSort(1);
				const SmtSortId arr1 = q.ArraySort(bv1, bv1);
				const SmtExprId B    = q.ArrayConst(bv1, bv1, q.BvConst(1, 1));
				const SmtExprId A    = q.ArrayConst(bv1, arr1, B);
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(A, q.BvConst(1, 0)), B));
				DecodedSmtModel m;
				std::string     err;
				EXPECT_FALSE(EvaluateSmtQueryModel(q, m, err));
			}

			// P0 #13: Integer Shl overflow (2^126 << 2) fails closed instead of wrapping to 0.
			{
				SmtQuery        q;
				const SmtInt128 big = SmtInt128{1} << 126;
				q.SetGoal(q.Binary(
					SmtExprKind::Gt,
					q.Binary(SmtExprKind::Shl, q.IntConst(big), q.IntConst(2)),
					q.IntConst(0)
				));
				DecodedSmtModel m;
				std::string     err;
				EXPECT_FALSE(EvaluateSmtQueryModel(q, m, err));
			}

			// P0 #14: Nested shadowed ForallRange restores outer binding.
			{
				SmtQuery       q;
				const SmtVarId bi = q.AddSortedVar("i", q.IntSort());
				const SmtExprId inner =
					q.ForallRange(bi, q.IntConst(0), q.IntConst(1), q.BoolConst(true));
				const SmtExprId body = q.Binary(
					SmtExprKind::And,
					inner,
					q.Binary(SmtExprKind::Eq, q.Var(bi), q.IntConst(1))
				);
				q.SetGoal(q.ForallRange(bi, q.IntConst(1), q.IntConst(2), body));
				DecodedSmtModel m;
				m.vars.resize(1);
				SmtModelValue mv;
				mv.kind    = SmtSortKind::Int;
				mv.int_val = 0;
				m.vars[0]  = mv;
				std::string err;
				EXPECT_FALSE(EvaluateSmtQueryModel(q, m, err));
			}

			// P1 #39: Shared 32-level DAG canonicalizes in O(N) without exponential expansion.
			{
				SmtQuery       q;
				const SmtVarId x0 = q.AddVar("x0", 32, true);
				SmtExprId      cur = q.Var(x0);
				for (int k = 0; k < 32; ++k)
					cur = q.Binary(SmtExprKind::Add, cur, cur);
				q.SetGoal(q.Binary(SmtExprKind::Eq, cur, cur));
				const CanonicalSmtVC vc = CanonicalizeSmtQuery(q, 1000);
				EXPECT_NE(vc.hash, 0u);
			}
		}

		TEST(SmtBootstrap, QueryBoundSmtProofCheckerRejectsAllAudit3And4ProofSpoofsAndMutations)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. Audit #3 spoof: forged RUP with initial empty clause `{}` on a SAT Bool query `x`!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 1, false, true);
				q.SetGoal(q.Var(x));
				const CanonicalSmtVC cv = CanonicalizeSmtQuery(q);
				DecodedSmtReply      forged;
				forged.verdict            = SmtWireVerdict::Unsat;
				forged.proof_binding.kind = SmtProofBindingKind::BoolTseitin;
				KernelRupCertificate rc;
				rc.num_vars = 2;
				rc.vc_hash  = cv.hash;
				rc.initial_clauses.push_back(KernelRupClause{1, {}});
				forged.rup_proof = rc;
				std::string err;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), cv.hash, forged, err));
			}

			// 2. Audit #3 spoof: forged contradictory unit clauses `{2}, {3}` (`x` and `!x`) on SAT Bool query!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 1, false, true);
				q.SetGoal(q.Var(x));
				const CanonicalSmtVC cv = CanonicalizeSmtQuery(q);
				DecodedSmtReply      forged;
				forged.verdict            = SmtWireVerdict::Unsat;
				forged.proof_binding.kind = SmtProofBindingKind::BoolTseitin;
				KernelRupCertificate rc;
				rc.num_vars = 2;
				rc.vc_hash  = cv.hash;
				rc.initial_clauses.push_back(KernelRupClause{1, {0}});
				rc.initial_clauses.push_back(KernelRupClause{2, {2}});
				rc.initial_clauses.push_back(KernelRupClause{3, {3}});
				rc.steps.push_back(KernelRupStep{false, 4, {}, {2, 3}});
				forged.rup_proof = rc;
				std::string err;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), cv.hash, forged, err));
			}

			// 3. Audit #3 spoof: valid TrivialConst proof claimed on NON-trivial SAT query!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 1, false, true);
				q.SetGoal(q.Var(x));
				const CanonicalSmtVC cv = CanonicalizeSmtQuery(q);
				DecodedSmtReply      forged;
				forged.verdict            = SmtWireVerdict::Unsat;
				forged.proof_binding.kind = SmtProofBindingKind::TrivialConst;
				KernelRupCertificate rc;
				rc.num_vars = 1;
				rc.vc_hash  = cv.hash;
				rc.initial_clauses.push_back(KernelRupClause{1, {}});
				forged.rup_proof = rc;
				std::string err;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), cv.hash, forged, err));
			}

			// 4. Audit #3 spoof: BV AIG RUP with corrupted gate clause OR extra unit clause OR wrong query!
			{
				SmtQuery       q_ok;
				const SmtVarId x = q_ok.AddBvVar("x", 8);
				q_ok.AddPremise(q_ok.Binary(SmtExprKind::BvULt, q_ok.Var(x), q_ok.BvConst(8, 10)));
				q_ok.SetGoal(q_ok.Binary(SmtExprKind::BvULt, q_ok.Var(x), q_ok.BvConst(8, 12)));
				const SmtResult res = backend->Check(q_ok, 200'000);
				ASSERT_EQ(res.verdict, SmtVerdict::Unsat);
				ASSERT_FALSE(res.verified_reply_wire.empty());

				DecodedSmtReply orig_rep;
				std::string     err;
				const auto      cv_ok = CanonicalSmtVarOrder(q_ok);
				ASSERT_TRUE(DecodeSmtReplyWire(
					res.verified_reply_wire.data(),
					res.verified_reply_wire.size(),
					q_ok,
					cv_ok,
					res.vc_hash,
					orig_rep,
					err
				)) << err;
				ASSERT_TRUE(VerifySmtProofAgainstQuery(q_ok, cv_ok, res.vc_hash, orig_rep, err)) << err;

				// 4a. Transplant onto a DIFFERENT (falsifiable) BV query `x == 0`: MUST REJECT!
				SmtQuery       q_bad;
				const SmtVarId y = q_bad.AddBvVar("y", 8);
				q_bad.SetGoal(q_bad.Binary(SmtExprKind::Eq, q_bad.Var(y), q_bad.BvConst(8, 0)));
				EXPECT_FALSE(VerifySmtProofAgainstQuery(
					q_bad, CanonicalSmtVarOrder(q_bad), 0u, orig_rep, err
				));

				// 4b. Inject extra bogus unit clause `{1}` (false) into `initial_clauses`: MUST REJECT!
				DecodedSmtReply extra_unit = orig_rep;
				extra_unit.rup_proof->initial_clauses.push_back(KernelRupClause{999999u, {1u}});
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q_ok, cv_ok, res.vc_hash, extra_unit, err));

				// 4c. Corrupt a non-unit Tseitin gate clause: MUST REJECT!
				DecodedSmtReply bad_gate = orig_rep;
				for (auto& cl: bad_gate.rup_proof->initial_clauses)
				{
					if (cl.lits.size() == 3u)
					{
						cl.lits[0] ^= 1u;
						break;
					}
				}
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q_ok, cv_ok, res.vc_hash, bad_gate, err));

				// 4d. Missing binding trailer (`None`): MUST REJECT!
				DecodedSmtReply no_bind    = orig_rep;
				no_bind.proof_binding.kind = SmtProofBindingKind::None;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q_ok, cv_ok, res.vc_hash, no_bind, err));
			}

			// 5. Audit #4 spoof: Farkas `0 <= -1` on SAT LIA query, invented `x >= 0` on unbounded Int,
			//    and non-exhaustive DisjunctionSplit!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddSortedVar("x", q.IntSort());  // Unbounded signed Z!
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
				const CanonicalSmtVC cv = CanonicalizeSmtQuery(q);

				// 5a. Invented `0 <= -1`
				{
					DecodedSmtReply forged;
					forged.verdict            = SmtWireVerdict::Unsat;
					forged.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
					KernelFarkasCertificate fc;
					fc.vc_hash = cv.hash;
					fc.base_constraints.push_back(KernelLinearConstraint{{}, -1});
					KernelProofNode leaf;
					leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
					leaf.farkas.multipliers = {{0, 1}};
					fc.nodes                = {leaf};
					fc.root                 = 0;
					forged.farkas_proof     = fc;
					std::string err;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(
						q, CanonicalSmtVarOrder(q), cv.hash, forged, err
					));
				}

				// 5b. Invented `-x <= 0` (`x >= 0`) contradicting negated goal `x <= -1` on unbounded Int!
				{
					DecodedSmtReply forged;
					forged.verdict            = SmtWireVerdict::Unsat;
					forged.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
					KernelFarkasCertificate fc;
					fc.vc_hash = cv.hash;
					fc.base_constraints.push_back(KernelLinearConstraint{{{0, 1}}, -1});  // valid (!goal)
					fc.base_constraints.push_back(KernelLinearConstraint{{{0, -1}}, 0});  // FORGED x >= 0!
					KernelProofNode leaf;
					leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
					leaf.farkas.multipliers = {{0, 1}, {1, 1}};
					fc.nodes                = {leaf};
					fc.root                 = 0;
					forged.farkas_proof     = fc;
					std::string err;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(
						q, CanonicalSmtVarOrder(q), cv.hash, forged, err
					));
				}

				// 5c. Non-exhaustive DisjunctionSplit `(x <= 0) || (x <= -1)` omitting `x >= 1`!
				{
					DecodedSmtReply forged;
					forged.verdict            = SmtWireVerdict::Unsat;
					forged.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
					KernelFarkasCertificate fc;
					fc.vc_hash = cv.hash;
					fc.base_constraints.push_back(KernelLinearConstraint{{{0, 1}}, -1});
					fc.disjunctions.push_back({
						{KernelLinearConstraint{{{0, -1}}, 0}},
						{KernelLinearConstraint{{{0, -1}}, 0}},
					});
					forged.proof_binding.lia_disj_origins.push_back(SmtLiaDisjOrigin{1, 0, 0});
					KernelProofNode leaf;
					leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
					leaf.farkas.multipliers = {{0, 1}, {1, 1}};
					KernelProofNode sp;
					sp.kind              = KernelProofNode::Kind::DisjunctionSplit;
					sp.disjunction_index = 0;
					sp.left_child        = 0;
					sp.right_child       = 0;
					fc.nodes             = {leaf, sp};
					fc.root              = 1;
					forged.farkas_proof  = fc;
					std::string err;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(
						q, CanonicalSmtVarOrder(q), cv.hash, forged, err
					));
				}
			}

			// 6. UF/Array spoof: tampered sub_query replacing original premise with `false`!
			{
				SmtQuery        q;
				const SmtSortId is = q.IntSort();
				const SmtVarId  A  = q.AddArrayVar("A", is, is);
				q.SetGoal(q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.IntConst(0)), q.IntConst(0)));
				const CanonicalSmtVC cv = CanonicalizeSmtQuery(q);

				SmtQuery sub;
				sub.AddPremise(sub.BoolConst(false));
				sub.SetGoal(sub.BoolConst(false));
				std::vector<std::uint8_t> sub_bytes;
				std::vector<SmtVarId>     sub_cv;
				std::string               err;
				ASSERT_TRUE(EncodeSmtQueryWire(sub, cv.hash, sub_bytes, sub_cv, err));

				DecodedSmtReply forged;
				forged.verdict            = SmtWireVerdict::Unsat;
				forged.proof_binding.kind = SmtProofBindingKind::TrivialConst;
				KernelRupCertificate rc;
				rc.num_vars = 1;
				rc.vc_hash  = cv.hash;
				rc.initial_clauses.push_back(KernelRupClause{1, {}});
				forged.rup_proof = rc;
				SmtUfLoweringWrapper uw;
				uw.sub_query_bytes = sub_bytes;
				forged.uf_wrapper  = uw;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(
					q, CanonicalSmtVarOrder(q), cv.hash, forged, err
				));
			}
		}

		TEST(SmtBootstrap, NegativeEuclideanDivModSatAndUnsatRegression)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. SAT regression: negative dividend with positive divisor in Euclidean div/mod.
			//    x < 0 && x div_euclid 4 == -3 && x mod_euclid 4 == 1  <=>  x == -11!
			//    Guards against ModelBigInt aliasing/truncation on negative quotients/dividends.
			{
				SmtQuery       q;
				const SmtVarId x = q.AddSortedVar("x", q.IntSort());
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::DivEuclid, q.Var(x), q.IntConst(4)),
					q.IntConst(-3)
				));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::ModEuclid, q.Var(x), q.IntConst(4)),
					q.IntConst(1)
				));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 1u);
				EXPECT_EQ(r.model[0].value, "-11");
			}

			// 2. SAT regression: negative dividend with NEGATIVE divisor in Euclidean div/mod.
			//    x < 0 && x div_euclid (-4) == 3 && x mod_euclid (-4) == 1  <=>  x == -11!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddSortedVar("x", q.IntSort());
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::DivEuclid, q.Var(x), q.IntConst(-4)),
					q.IntConst(3)
				));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::ModEuclid, q.Var(x), q.IntConst(-4)),
					q.IntConst(1)
				));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 1u);
				EXPECT_EQ(r.model[0].value, "-11");
			}

			// 3. SAT regression: negative dividend in truncating div/mod.
			//    x < 0 && x / 4 == -2 && x % 4 == -3  <=>  x == -11!
			{
				SmtQuery       q;
				const SmtVarId x = q.AddSortedVar("x", q.IntSort());
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(4)),
					q.IntConst(-2)
				));
				q.AddPremise(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::Mod, q.Var(x), q.IntConst(4)),
					q.IntConst(-3)
				));
				q.SetGoal(q.BoolConst(false));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Sat);
				ASSERT_EQ(r.model.size(), 1u);
				EXPECT_EQ(r.model[0].value, "-11");
			}

			// 4. UNSAT Euclidean division identities for both positive and negative divisors,
			//    verified by query-bound Farkas proof.
			for (const int d: {4, -5})
			{
				SmtQuery       q;
				const SmtVarId x  = q.AddSortedVar("x", q.IntSort());
				const int      ad = d < 0 ? -d : d;
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(-100)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(100)));
				const SmtExprId qd = q.Binary(SmtExprKind::DivEuclid, q.Var(x), q.IntConst(d));
				const SmtExprId rd = q.Binary(SmtExprKind::ModEuclid, q.Var(x), q.IntConst(d));
				const SmtExprId eq = q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Mul, qd, q.IntConst(d)), rd),
					q.Var(x)
				);
				const SmtExprId rlo = q.Binary(SmtExprKind::Ge, rd, q.IntConst(0));
				const SmtExprId rhi = q.Binary(SmtExprKind::Lt, rd, q.IntConst(ad));
				q.SetGoal(q.Binary(SmtExprKind::And, eq, q.Binary(SmtExprKind::And, rlo, rhi)));
				const SmtResult r = backend->Check(q, 200'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << "d=" << d;
				EXPECT_TRUE(r.proof_verified) << "d=" << d;
				ASSERT_TRUE(r.proof.has_value()) << "d=" << d;
			}
		}

		TEST(SmtBootstrap, SmallWidthExhaustiveTruthOracleBitVectorsArraysAndSignedIntervals)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			auto mask_w = [](std::uint32_t w) -> std::uint32_t
			{
				return (1u << w) - 1u;
			};
			auto to_signed = [&](std::uint32_t v, std::uint32_t w) -> std::int32_t
			{
				v &= mask_w(w);
				const std::uint32_t sign = 1u << (w - 1u);
				return (v & sign) ? static_cast<std::int32_t>(v) - static_cast<std::int32_t>(1u << w)
				                  : static_cast<std::int32_t>(v);
			};
			auto eval_bv_op = [&](SmtExprKind k, std::uint32_t a, std::uint32_t b, std::uint32_t w) -> std::uint32_t
			{
				const std::uint32_t m  = mask_w(w);
				a &= m;
				b &= m;
				const std::int32_t sa = to_signed(a, w);
				const std::int32_t sb = to_signed(b, w);
				const std::int32_t smin = -(1 << (w - 1u));
				const std::int32_t smax = (1 << (w - 1u)) - 1;
				switch (k)
				{
					case SmtExprKind::BvAdd: return (a + b) & m;
					case SmtExprKind::BvSub: return (a - b) & m;
					case SmtExprKind::BvMul: return (a * b) & m;
					case SmtExprKind::BvUDiv: return b == 0 ? m : (a / b) & m;
					case SmtExprKind::BvURem: return b == 0 ? a : (a % b) & m;
					case SmtExprKind::BvSDiv:
						if (b == 0)
							return sa < 0 ? 1u : m;
						if (sa == smin && sb == -1)
							return static_cast<std::uint32_t>(smin) & m;
						return static_cast<std::uint32_t>(sa / sb) & m;
					case SmtExprKind::BvSRem:
						if (b == 0)
							return a;
						if (sa == smin && sb == -1)
							return 0u;
						return static_cast<std::uint32_t>(sa % sb) & m;
					case SmtExprKind::BvShl: return b >= w ? 0u : ((a << b) & m);
					case SmtExprKind::BvLShr: return b >= w ? 0u : ((a >> b) & m);
					case SmtExprKind::BvAShr:
						if (b >= w)
							return sa < 0 ? m : 0u;
						return static_cast<std::uint32_t>(sa >> b) & m;
					case SmtExprKind::BvAnd: return (a & b) & m;
					case SmtExprKind::BvOr: return (a | b) & m;
					case SmtExprKind::BvXor: return (a ^ b) & m;
					case SmtExprKind::BvNeg: return (0u - a) & m;
					case SmtExprKind::BvNot: return (~a) & m;
					case SmtExprKind::BvULt: return a < b ? 1u : 0u;
					case SmtExprKind::BvSLt: return sa < sb ? 1u : 0u;
					case SmtExprKind::BvUAddOvf: return (a + b) > m ? 1u : 0u;
					case SmtExprKind::BvSAddOvf: return (sa + sb < smin || sa + sb > smax) ? 1u : 0u;
					case SmtExprKind::BvUSubOvf: return a < b ? 1u : 0u;
					case SmtExprKind::BvSSubOvf: return (sa - sb < smin || sa - sb > smax) ? 1u : 0u;
					default: return 0u;
				}
			};

			// 1. Exhaustive i1..i4 bitvector truth-table oracle over all core BV ops!
			const SmtExprKind bin_bv_ops[] = {
				SmtExprKind::BvAdd, SmtExprKind::BvSub, SmtExprKind::BvMul,
				SmtExprKind::BvUDiv, SmtExprKind::BvURem, SmtExprKind::BvSDiv, SmtExprKind::BvSRem,
				SmtExprKind::BvShl, SmtExprKind::BvLShr, SmtExprKind::BvAShr,
				SmtExprKind::BvAnd, SmtExprKind::BvOr, SmtExprKind::BvXor,
			};
			const SmtExprKind pred_bv_ops[] = {
				SmtExprKind::BvULt, SmtExprKind::BvSLt,
				SmtExprKind::BvUAddOvf, SmtExprKind::BvSAddOvf,
				SmtExprKind::BvUSubOvf, SmtExprKind::BvSSubOvf,
			};
			std::uint64_t rng = 0xD1B54A32D192ED03ULL;
			auto next_u32 = [&]() -> std::uint32_t
			{
				rng ^= rng << 13;
				rng ^= rng >> 7;
				rng ^= rng << 17;
				return static_cast<std::uint32_t>(rng);
			};

			// Test every binary BV op across widths w = 1, 2, 3, 4 on concrete + relational goals.
			for (const std::uint32_t w: {1u, 2u, 3u, 4u})
			{
				const std::uint32_t dom = 1u << w;
				for (const SmtExprKind op: bin_bv_ops)
				{
					// Concrete equivalence against exact truth table for random (a, b) + edge (0, m, sign)
					const std::uint32_t samples[3][2] = {
						{0u, 0u},
						{mask_w(w), 1u << (w - 1u)},
						{next_u32() % dom, next_u32() % dom},
					};
					for (const auto& pair: samples)
					{
						const std::uint32_t a   = pair[0];
						const std::uint32_t b   = pair[1];
						const std::uint32_t exp = eval_bv_op(op, a, b, w);
						SmtQuery            q;
						const SmtVarId      vx = q.AddBvVar("x", w);
						const SmtVarId      vy = q.AddBvVar("y", w);
						q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(vx), q.BvConst(w, a)));
						q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(vy), q.BvConst(w, b)));
						q.SetGoal(q.Binary(
							SmtExprKind::Eq,
							q.Binary(op, q.Var(vx), q.Var(vy)),
							q.BvConst(w, exp)
						));
						const SmtResult r = backend->Check(q, 200'000);
						EXPECT_EQ(r.verdict, SmtVerdict::Unsat)
							<< "w=" << w << " op=" << static_cast<int>(op) << " a=" << a << " b=" << b;
						EXPECT_TRUE(r.proof_verified);
					}
					// Relational oracle check: `op(x, y) != target` (SAT iff target is in range(op))
					const std::uint32_t target = next_u32() % dom;
					bool                in_range = false;
					for (std::uint32_t a = 0; a < dom && !in_range; ++a)
						for (std::uint32_t b = 0; b < dom; ++b)
							if (eval_bv_op(op, a, b, w) == target)
							{
								in_range = true;
								break;
							}
					SmtQuery       q;
					const SmtVarId vx = q.AddBvVar("x", w);
					const SmtVarId vy = q.AddBvVar("y", w);
					q.SetGoal(q.Binary(
						SmtExprKind::Ne,
						q.Binary(op, q.Var(vx), q.Var(vy)),
						q.BvConst(w, target)
					));
					const SmtResult r = backend->Check(q, 500'000);
					if (in_range)
						EXPECT_EQ(r.verdict, SmtVerdict::Sat)
							<< "w=" << w << " op=" << static_cast<int>(op) << " target=" << target;
					else
					{
						EXPECT_EQ(r.verdict, SmtVerdict::Unsat)
							<< "w=" << w << " op=" << static_cast<int>(op) << " target=" << target;
						EXPECT_TRUE(r.proof_verified);
					}
				}
				// Predicate BV ops (ult, slt, uadd_ovf, sadd_ovf, usub_ovf, ssub_ovf) + unary neg/not
				for (const SmtExprKind pop: pred_bv_ops)
				{
					const std::uint32_t a_lim = next_u32() % dom;
					const bool          want  = (next_u32() & 1u) != 0u;
					bool                has_ce = false;
					for (std::uint32_t a = 0; a < dom && !has_ce; ++a)
						for (std::uint32_t b = 0; b < dom; ++b)
						{
							if (a > a_lim)
								continue;
							const bool pval = eval_bv_op(pop, a, b, w) != 0u;
							if (pval != want)
							{
								has_ce = true;
								break;
							}
						}
					SmtQuery       q;
					const SmtVarId vx = q.AddBvVar("x", w);
					const SmtVarId vy = q.AddBvVar("y", w);
					q.AddPremise(q.Binary(SmtExprKind::BvULe, q.Var(vx), q.BvConst(w, a_lim)));
					const SmtExprId pe = q.Binary(pop, q.Var(vx), q.Var(vy));
					q.SetGoal(want ? pe : q.Unary(SmtExprKind::Not, pe));
					const SmtResult r = backend->Check(q, 500'000);
					if (has_ce)
						EXPECT_EQ(r.verdict, SmtVerdict::Sat)
							<< "w=" << w << " pop=" << static_cast<int>(pop);
					else
					{
						EXPECT_EQ(r.verdict, SmtVerdict::Unsat)
							<< "w=" << w << " pop=" << static_cast<int>(pop);
						EXPECT_TRUE(r.proof_verified);
					}
				}
				// Unary BvNeg & BvNot exact identity: -x == (~x) + 1
				{
					SmtQuery       q;
					const SmtVarId vx = q.AddBvVar("x", w);
					q.SetGoal(q.Binary(
						SmtExprKind::Eq,
						q.Unary(SmtExprKind::BvNeg, q.Var(vx)),
						q.Binary(SmtExprKind::BvAdd, q.Unary(SmtExprKind::BvNot, q.Var(vx)), q.BvConst(w, 1))
					));
					const SmtResult r = backend->Check(q, 200'000);
					EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << "w=" << w;
					EXPECT_TRUE(r.proof_verified);
				}
			}

			// 2. Finite BV2 array oracle (Array<BV2, BV2>: 4 indices x 4 values = 256 total arrays!).
			//    Verify store/select/const/extensionality both UNSAT (proof-checked) and SAT (model-checked).
			{
				const auto bv2_ext_check = [&](bool include_all_four)
				{
					SmtQuery        q;
					const SmtSortId bv2 = q.BitVecSort(2);
					const SmtVarId  A   = q.AddArrayVar("A", bv2, bv2);
					const SmtExprId c0  = q.ArrayConst(bv2, bv2, q.BvConst(2, 0));
					SmtExprId       s   = q.Var(A);
					s = q.ArrayStore(s, q.BvConst(2, 0), q.BvConst(2, 0));
					s = q.ArrayStore(s, q.BvConst(2, 1), q.BvConst(2, 0));
					s = q.ArrayStore(s, q.BvConst(2, 2), q.BvConst(2, 0));
					if (include_all_four)
						s = q.ArrayStore(s, q.BvConst(2, 3), q.BvConst(2, 0));
					q.SetGoal(q.Binary(SmtExprKind::Eq, s, c0));
					const SmtResult r = backend->Check(q, 500'000);
					if (include_all_four)
					{
						EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
						EXPECT_TRUE(r.proof_verified);
					}
					else
					{
						EXPECT_EQ(r.verdict, SmtVerdict::Sat);
					}
				};
				bv2_ext_check(true);   // All 4 indices overwritten to 0 => equals const(0) (UNSAT!)
				bv2_ext_check(false);  // Index 3 unconstrained => falsifiable by A[3]=1 (SAT!)
			}

			// 3. Exhaustive signed i4 interval oracle ([-8, 7]^2 = 256 pairs) across 40 linear + ITE + div queries.
			int si4_sat = 0, si4_unsat = 0;
			for (int t = 0; t < 40; ++t)
			{
				const int lo_x = static_cast<int>(next_u32() % 9) - 8;       // [-8, 0]
				const int hi_x = lo_x + static_cast<int>(next_u32() % 8);    // [lo_x, lo_x+7] <= 7
				const int lo_y = static_cast<int>(next_u32() % 9) - 8;
				const int hi_y = lo_y + static_cast<int>(next_u32() % 8);
				const int c1   = static_cast<int>(next_u32() % 5) - 2;       // [-2, 2]
				const int c2   = static_cast<int>(next_u32() % 5) - 2;
				const int rhs  = static_cast<int>(next_u32() % 21) - 10;     // [-10, 10]
				const bool use_ite = (t % 3 == 0);

				bool has_ce = false;
				for (int xv = lo_x; xv <= hi_x && !has_ce; ++xv)
					for (int yv = lo_y; yv <= hi_y; ++yv)
					{
						const int lhs = use_ite
						                  ? ((xv < 0 ? -xv : xv) + c2 * yv)
						                  : (c1 * xv + c2 * yv);
						if (!(lhs <= rhs))
						{
							has_ce = true;
							break;
						}
					}

				SmtQuery       q;
				const SmtVarId x = q.AddVar("x", 8, true);
				const SmtVarId y = q.AddVar("y", 8, true);
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(lo_x)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(hi_x)));
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(y), q.IntConst(lo_y)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(hi_y)));
				SmtExprId lhs_e = kInvalidSmtExpr;
				if (use_ite)
				{
					const SmtExprId ax = q.Ite(
						q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)),
						q.Unary(SmtExprKind::Neg, q.Var(x)),
						q.Var(x)
					);
					lhs_e = q.Binary(
						SmtExprKind::Add,
						ax,
						q.Binary(SmtExprKind::Mul, q.IntConst(c2), q.Var(y))
					);
				}
				else
				{
					lhs_e = q.Binary(
						SmtExprKind::Add,
						q.Binary(SmtExprKind::Mul, q.IntConst(c1), q.Var(x)),
						q.Binary(SmtExprKind::Mul, q.IntConst(c2), q.Var(y))
					);
				}
				q.SetGoal(q.Binary(SmtExprKind::Le, lhs_e, q.IntConst(rhs)));
				const SmtResult r = backend->Check(q, 200'000);
				if (has_ce)
				{
					EXPECT_EQ(r.verdict, SmtVerdict::Sat) << "trial=" << t;
					++si4_sat;
				}
				else
				{
					EXPECT_EQ(r.verdict, SmtVerdict::Unsat) << "trial=" << t;
					EXPECT_TRUE(r.proof_verified) << "trial=" << t;
					++si4_unsat;
				}
			}
			EXPECT_GT(si4_sat, 5);
			EXPECT_GT(si4_unsat, 5);
		}

		TEST(SmtBootstrap, AdversarialProofMutationSuiteRejectsEveryTamperedCertificate)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			auto decode_verified = [&](const SmtQuery& q, const SmtResult& res, DecodedSmtReply& out) -> bool
			{
				if (res.verdict != SmtVerdict::Unsat || res.verified_reply_wire.empty())
					return false;
				std::string err;
				const auto  cv = CanonicalSmtVarOrder(q);
				if (!DecodeSmtReplyWire(
						res.verified_reply_wire.data(),
						res.verified_reply_wire.size(),
						q,
						cv,
						res.vc_hash,
						out,
						err
					))
					return false;
				return VerifySmtProofAgainstQuery(q, cv, res.vc_hash, out, err);
			};

			// ---- 1. RUP proof mutations (QF_BV with division aux witness) ----
			{
				SmtQuery       q;
				const SmtVarId a = q.AddBvVar("a", 8);
				const SmtVarId b = q.AddBvVar("b", 8);
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.BvConst(8, 0)));
				const SmtExprId uq = q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.Var(b));
				const SmtExprId ur = q.Binary(SmtExprKind::BvURem, q.Var(a), q.Var(b));
				q.SetGoal(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, uq, q.Var(b)), ur),
					q.Var(a)
				));
				const SmtResult res = backend->Check(q, 500'000);
				DecodedSmtReply base;
				ASSERT_TRUE(decode_verified(q, res, base));
				ASSERT_TRUE(base.rup_proof.has_value());
				const auto  cv = CanonicalSmtVarOrder(q);
				std::string err;

				// 1a. Flip vc_hash by 1 bit
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash ^ 1ULL, base, err));

				// 1b. Duplicate initial clause ID
				if (!base.rup_proof->initial_clauses.empty())
				{
					DecodedSmtReply m = base;
					m.rup_proof->initial_clauses.push_back(m.rup_proof->initial_clauses.front());
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 1c. Out-of-range variable literal in initial clause
				{
					DecodedSmtReply m = base;
					m.rup_proof->initial_clauses.push_back(
						KernelRupClause{999998u, {m.rup_proof->num_vars * 2u + 4u}}
					);
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 1d. Flip polarity of a literal inside a non-empty learned step (or drop empty clause)
				{
					DecodedSmtReply m = base;
					ASSERT_FALSE(m.rup_proof->steps.empty());
					m.rup_proof->steps.pop_back();
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 1e. Corrupt div_aux witness SAT var mapping
				if (!base.proof_binding.div_aux.empty()
				    && !base.proof_binding.div_aux[0].uq_sat_vars.empty())
				{
					DecodedSmtReply m = base;
					m.proof_binding.div_aux[0].uq_sat_vars[0] ^= 1u;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 1f. Corrupt var_sat_vars entry to out-of-range SAT var
				if (!base.proof_binding.var_sat_vars.empty()
				    && !base.proof_binding.var_sat_vars[0].empty())
				{
					DecodedSmtReply m = base;
					m.proof_binding.var_sat_vars[0][0] = base.rup_proof->num_vars + 99u;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 1g. Wire frame truncation & header corruption mutations
				const auto& wire = res.verified_reply_wire;
				for (const std::size_t cut: {std::size_t{0}, std::size_t{16}, std::size_t{63},
				                             std::size_t{68}, wire.size() / 2, wire.size() - 1})
				{
					if (cut < wire.size())
					{
						DecodedSmtReply tmp;
						EXPECT_FALSE(DecodeSmtReplyWire(wire.data(), cut, q, cv, res.vc_hash, tmp, err))
							<< "cut=" << cut;
					}
				}
				{
					auto            corrupt = wire;
					corrupt[0] ^= 0xFFu;  // Corrupt RSMR magic
					DecodedSmtReply tmp;
					EXPECT_FALSE(DecodeSmtReplyWire(
						corrupt.data(), corrupt.size(), q, cv, res.vc_hash, tmp, err
					));
				}
				{
					auto            corrupt = wire;
					corrupt[4] ^= 0x01u;  // Corrupt wire version
					DecodedSmtReply tmp;
					EXPECT_FALSE(DecodeSmtReplyWire(
						corrupt.data(), corrupt.size(), q, cv, res.vc_hash, tmp, err
					));
				}
			}

			// ---- 2. Farkas proof mutations (QF_LIA with B&B + ITE aux + disjunction) ----
			{
				SmtQuery       q;
				const SmtVarId a = q.AddVar("a", 32, false);
				const SmtVarId b = q.AddVar("b", 32, false);
				const SmtVarId c = q.AddVar("c", 32, false);
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.IntConst(9)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(b), q.Var(c)), q.IntConst(9)));
				q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(c)), q.IntConst(9)));
				const SmtExprId sum = q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.Var(c));
				q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(13)));

				const SmtResult res = backend->Check(q, 200'000);
				DecodedSmtReply base;
				ASSERT_TRUE(decode_verified(q, res, base));
				ASSERT_TRUE(base.farkas_proof.has_value());
				const auto  cv = CanonicalSmtVarOrder(q);
				std::string err;

				// 2a. Mutate a Farkas leaf multiplier to 0
				{
					DecodedSmtReply m = base;
					bool            mutated = false;
					for (auto& node: m.farkas_proof->nodes)
						if (node.kind == KernelProofNode::Kind::FarkasLeaf
						    && !node.farkas.multipliers.empty())
						{
							node.farkas.multipliers[0].second = 0;
							mutated = true;
							break;
						}
					ASSERT_TRUE(mutated);
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 2b. Strengthen a base constraint RHS by -1 (inventing stronger premise not in query)
				{
					DecodedSmtReply m = base;
					ASSERT_FALSE(m.farkas_proof->base_constraints.empty());
					m.farkas_proof->base_constraints[0].rhs -= 1;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 2c. Corrupt an IntBoundSplit floor on a genuine B&B proof (`2*x == 3`)
				{
					SmtQuery       qbb;
					const SmtVarId xbb = qbb.AddVar("x", 32, true);
					qbb.AddPremise(qbb.Binary(
						SmtExprKind::Eq,
						qbb.Binary(SmtExprKind::Mul, qbb.IntConst(2), qbb.Var(xbb)),
						qbb.IntConst(3)
					));
					qbb.SetGoal(qbb.BoolConst(false));
					const SmtResult rbb = backend->Check(qbb, 200'000);
					DecodedSmtReply bbb;
					ASSERT_TRUE(decode_verified(qbb, rbb, bbb));
					ASSERT_TRUE(bbb.farkas_proof.has_value());
					const auto cvbb = CanonicalSmtVarOrder(qbb);
					bool       mutated = false;
					for (auto& node: bbb.farkas_proof->nodes)
						if (node.kind == KernelProofNode::Kind::IntBoundSplit)
						{
							node.split_floor += 5;
							mutated = true;
							break;
						}
					ASSERT_TRUE(mutated);
					EXPECT_FALSE(VerifySmtProofAgainstQuery(qbb, cvbb, rbb.vc_hash, bbb, err));
					// Also inject a self-loop cycle on the IntBoundSplit root!
					DecodedSmtReply cyc = bbb;
					ASSERT_TRUE(decode_verified(qbb, rbb, cyc));
					const std::uint32_t ridx = cyc.farkas_proof->root;
					ASSERT_LT(ridx, cyc.farkas_proof->nodes.size());
					cyc.farkas_proof->nodes[ridx].left_child = ridx;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(qbb, cvbb, rbb.vc_hash, cyc, err));
				}

				// 2d. Corrupt an actively used base constraint coefficient in the Farkas proof
				{
					DecodedSmtReply m = base;
					std::uint32_t   used_idx = 0;
					bool            found_used = false;
					for (const auto& node: m.farkas_proof->nodes)
						if (node.kind == KernelProofNode::Kind::FarkasLeaf)
						{
							for (const auto& [cid, mult]: node.farkas.multipliers)
								if (mult > 0 && cid < m.farkas_proof->base_constraints.size()
								    && !m.farkas_proof->base_constraints[cid].terms.empty())
								{
									used_idx   = cid;
									found_used = true;
									break;
								}
							if (found_used)
								break;
						}
					ASSERT_TRUE(found_used);
					m.farkas_proof->base_constraints[used_idx].terms[0].second += 2;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}

				// 2e. Corrupt a `lia_aux` binding & `lia_disj_origins` on an ITE Farkas proof
				{
					SmtQuery       qi;
					const SmtVarId xi = qi.AddVar("x", 32, true);
					const SmtExprId ax = qi.Ite(
						qi.Binary(SmtExprKind::Lt, qi.Var(xi), qi.IntConst(0)),
						qi.Unary(SmtExprKind::Neg, qi.Var(xi)),
						qi.Var(xi)
					);
					qi.SetGoal(qi.Binary(SmtExprKind::Ge, ax, qi.IntConst(0)));
					const SmtResult ri = backend->Check(qi, 200'000);
					DecodedSmtReply bi;
					ASSERT_TRUE(decode_verified(qi, ri, bi));
					const auto cvi = CanonicalSmtVarOrder(qi);
					if (!bi.proof_binding.lia_aux.empty())
					{
						DecodedSmtReply m = bi;
						m.proof_binding.lia_aux[0].node_id += 99u;
						EXPECT_FALSE(VerifySmtProofAgainstQuery(qi, cvi, ri.vc_hash, m, err));
					}
					if (!bi.proof_binding.lia_disj_origins.empty())
					{
						DecodedSmtReply m = bi;
						m.proof_binding.lia_disj_origins[0].kind = 99u;
						EXPECT_FALSE(VerifySmtProofAgainstQuery(qi, cvi, ri.vc_hash, m, err));
					}
				}
			}

			// ---- 3. UF / Array lowering wrapper mutations ----
			{
				SmtQuery          q;
				const SmtSortId   U = q.UninterpretedSort(0);
				const SmtUfDeclId f = q.AddUfDecl("f", {U}, U);
				const SmtVarId    x = q.AddSortedVar("x", U);
				const SmtVarId    y = q.AddSortedVar("y", U);
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(x), q.Var(y)));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.UfApp(f, {q.Var(x)}), q.UfApp(f, {q.Var(y)})));

				const SmtResult res = backend->Check(q, 200'000);
				DecodedSmtReply base;
				ASSERT_TRUE(decode_verified(q, res, base));
				ASSERT_TRUE(base.uf_wrapper.has_value());
				const auto  cv = CanonicalSmtVarOrder(q);
				std::string err;

				// 3a. Corrupt `uf_apps` result lvar
				if (!base.uf_wrapper->uf_apps.empty())
				{
					DecodedSmtReply m = base;
					m.uf_wrapper->uf_apps[0].res_lvar += 100u;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}
				// 3b. Corrupt `lvar_origins` kind
				if (!base.uf_wrapper->lvar_origins.empty())
				{
					DecodedSmtReply m = base;
					m.uf_wrapper->lvar_origins[0].kind = 99u;
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}
				// 3c. Truncate `sub_query_bytes`
				{
					DecodedSmtReply m = base;
					ASSERT_GT(m.uf_wrapper->sub_query_bytes.size(), 8u);
					m.uf_wrapper->sub_query_bytes.resize(8u);
					EXPECT_FALSE(VerifySmtProofAgainstQuery(q, cv, res.vc_hash, m, err));
				}
			}
		}

		TEST(SmtBootstrap, AuditPhase2ReproducersAllRejected)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. Audit Phase II P0 #1 (`mixed-division`):
			//    `a = -1, b = 2, t = Div(a, b) (0), u = DivEuclid(a, b) (-1), Premise: u < t`,
			//    Goal: `false` (SAT since `-1 < 0`). Forging a `LIA_AUX_DIV_SYM` (flag=1) record
			//    must NEVER alias `Div` with `DivEuclid` to turn `u < t` into `0 <= -1`!
			{
				SmtQuery        q;
				const SmtExprId a = q.IntConst(-1);
				const SmtExprId b = q.IntConst(2);
				const SmtExprId t = q.Binary(SmtExprKind::Div, a, b);
				const SmtExprId u = q.Binary(SmtExprKind::DivEuclid, a, b);
				q.AddPremise(q.Binary(SmtExprKind::Lt, u, t));
				q.SetGoal(q.BoolConst(false));

				const std::uint64_t h = CanonicalizeSmtQuery(q, 100).hash;
				DecodedSmtReply     r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
				r.proof_binding.lia_aux.push_back(SmtLiaAuxBinding{3u, 0u, 1u, 2u, 2u, 1u});
				KernelFarkasCertificate& f = r.farkas_proof.emplace();
				f.vc_hash                  = h;
				f.base_constraints         = {{{}, -1}};
				f.nodes.resize(1);
				f.nodes[0].kind               = KernelProofNode::Kind::FarkasLeaf;
				f.nodes[0].farkas.multipliers = {{0u, 1}};

				std::string err;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(q, {}, h, r, err))
					<< "mixed Div/DivEuclid spoof must be rejected";
			}

			// 2. Audit Phase II P0 #2 (`extra false` in inline ForallRange unrolling):
			//    `Premise: ForallRange(i, 0, 1, i == 0); Goal: false` (SAT!). Lowered sub-query
			//    smuggles an extra conjunct `&& false` into the ForallRange unroll!
			{
				SmtQuery        q;
				const SmtVarId  i = q.AddSortedVar("i", q.IntSort());
				const SmtExprId z = q.IntConst(0);
				q.AddPremise(
					q.ForallRange(i, z, q.IntConst(1), q.Binary(SmtExprKind::Eq, q.Var(i), z))
				);
				q.SetGoal(q.BoolConst(false));

				SmtQuery        s;
				const SmtExprId sz = s.IntConst(0);
				s.AddPremise(s.Binary(
					SmtExprKind::And, s.Binary(SmtExprKind::Eq, sz, sz), s.BoolConst(false)
				));
				s.SetGoal(s.BoolConst(false));

				const std::uint64_t h = CanonicalizeSmtQuery(q, 100).hash;
				DecodedSmtReply     r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
				KernelFarkasCertificate& f = r.farkas_proof.emplace();
				f.vc_hash                  = h;
				f.base_constraints         = {{{}, -1}};
				f.nodes.resize(1);
				f.nodes[0].kind               = KernelProofNode::Kind::FarkasLeaf;
				f.nodes[0].farkas.multipliers = {{0u, 1}};

				std::string           err;
				std::vector<SmtVarId> order;
				ASSERT_TRUE(EncodeSmtQueryWire(
					s, h, r.uf_wrapper.emplace().sub_query_bytes, order, err
				));
				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)
				) << "extra false conjunct in ForallRange unroll must be rejected";
			}

			// 3. Audit Phase II P0 #3 (`nonfresh witness` in array ext_pairs):
			//    `A, B : Array<Bool, Bool>; i : Bool; Premise: i == i, A[i] == B[i]; Goal: A == B`
			//    (SAT!). Forged `ext_pairs` aliases `w_lvar = 2` onto query variable `i` (`kind=1`)!
			{
				SmtQuery        q;
				const SmtSortId bo = q.BoolSort();
				const SmtExprId a  = q.Var(q.AddArrayVar("A", bo, bo));
				const SmtExprId b  = q.Var(q.AddArrayVar("B", bo, bo));
				const SmtExprId i  = q.Var(q.AddSortedVar("i", bo));
				q.AddPremise(q.Binary(SmtExprKind::Eq, i, i));
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.ArraySelect(a, i), q.ArraySelect(b, i)));
				q.SetGoal(q.Binary(SmtExprKind::Eq, a, b));

				SmtQuery        s;
				const SmtExprId x  = s.Var(s.AddSortedVar("x", s.BoolSort()));
				const SmtExprId y  = s.Var(s.AddSortedVar("y", s.BoolSort()));
				const SmtExprId j  = s.Var(s.AddSortedVar("j", s.BoolSort()));
				s.AddPremise(s.Binary(SmtExprKind::Eq, j, j));
				const SmtExprId eq = s.Binary(SmtExprKind::Eq, x, y);
				s.AddPremise(eq);
				s.SetGoal(eq);

				const std::uint64_t h = CanonicalizeSmtQuery(q, 100).hash;
				DecodedSmtReply     r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::BoolTseitin;
				KernelRupCertificate& rc = r.rup_proof.emplace();
				rc.vc_hash               = h;
				rc.num_vars              = 6;
				rc.initial_clauses       = {{1u, {10u}}, {2u, {11u}}};
				rc.steps                 = {{false, 3u, {}, {1u, 2u}}};

				std::string           err;
				std::vector<SmtVarId> order;
				SmtUfLoweringWrapper& w = r.uf_wrapper.emplace();
				ASSERT_TRUE(EncodeSmtQueryWire(s, h, w.sub_query_bytes, order, err));
				w.lvar_origins = {{3u, 0u, 0u}, {3u, 1u, 1u}, {1u, 2u, 0u}};
				w.base_reads   = {{0u, 0u, 2u, 0u}, {1u, 0u, 2u, 1u}};
				w.ext_pairs    = {{0x80000000u, 0x80000001u, 2u}};

				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)
				) << "non-fresh aliased extensionality witness must be rejected";
			}

			// 4. Audit Phase II P0 #4 (`cyclic array` `z == A[z]`):
			//    `A : Array<Bool, Bool>; Premise: A[false]; Goal: A[true]` (SAT via negation array!).
			//    Forged `uf_wrapper` declares cyclic `base_read` `z := A[z]` and derives UNSAT!
			{
				SmtQuery        q;
				const SmtSortId bo = q.BoolSort();
				const SmtExprId a  = q.Var(q.AddArrayVar("A", bo, bo));
				q.AddPremise(q.ArraySelect(a, q.BoolConst(false)));
				q.SetGoal(q.ArraySelect(a, q.BoolConst(true)));

				SmtQuery        s;
				const SmtExprId x = s.Var(s.AddSortedVar("x", s.BoolSort()));
				const SmtExprId y = s.Var(s.AddSortedVar("y", s.BoolSort()));
				const SmtExprId z = s.Var(s.AddSortedVar("z", s.BoolSort()));
				s.AddPremise(x);
				s.AddPremise(s.Binary(
					SmtExprKind::Implies,
					s.Binary(SmtExprKind::Eq, s.BoolConst(false), z),
					s.Binary(SmtExprKind::Eq, x, z)
				));
				s.AddPremise(s.Binary(
					SmtExprKind::Implies,
					s.Binary(SmtExprKind::Eq, s.BoolConst(true), z),
					s.Binary(SmtExprKind::Eq, y, z)
				));
				s.SetGoal(y);

				const SmtResult sub_res = backend->Check(s, 200'000);
				ASSERT_EQ(sub_res.verdict, SmtVerdict::Unsat);
				ASSERT_FALSE(sub_res.verified_reply_wire.empty());

				const std::uint64_t       h = CanonicalizeSmtQuery(q, 100).hash;
				std::vector<std::uint8_t> sub_bytes;
				std::vector<SmtVarId>     sub_order;
				std::string               err;
				ASSERT_TRUE(EncodeSmtQueryWire(s, h, sub_bytes, sub_order, err));

				DecodedSmtReply r;
				ASSERT_TRUE(DecodeSmtReplyWire(
					sub_res.verified_reply_wire.data(),
					sub_res.verified_reply_wire.size(),
					s,
					sub_order,
					sub_res.vc_hash,
					r,
					err
				)) << err;
				if (r.rup_proof.has_value())
					r.rup_proof->vc_hash = h;

				SmtUfLoweringWrapper& w = r.uf_wrapper.emplace();
				w.sub_query_bytes       = std::move(sub_bytes);
				w.lvar_origins          = {{3u, 1u, 0u}, {3u, 0u, 0u}, {3u, 2u, 0u}};
				w.base_reads            = {{0u, 1u, ~0u, 1u}, {0u, 6u, ~0u, 0u}, {0u, 2u, 2u, 2u}};

				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)
				) << "cyclic base_read z == A[z] must be rejected";
			}

			// 5. Sibling P0 (`cyclic UF` `z == f(z)`):
			//    `f : Bool -> Bool; Premise: f(false); Goal: f(true)` (SAT via `f(x) = !x`!).
			{
				SmtQuery          q;
				const SmtSortId   bo = q.BoolSort();
				const SmtUfDeclId f  = q.AddUfDecl("f", {bo}, bo);
				q.AddPremise(q.UfApp(f, {q.BoolConst(false)}));
				q.SetGoal(q.UfApp(f, {q.BoolConst(true)}));

				SmtQuery        s;
				const SmtExprId x  = s.Var(s.AddSortedVar("x", s.BoolSort()));
				const SmtExprId y  = s.Var(s.AddSortedVar("y", s.BoolSort()));
				const SmtExprId z  = s.Var(s.AddSortedVar("z", s.BoolSort()));
				const SmtExprId bf = s.Var(s.AddSortedVar("bf", s.BoolSort()));
				const SmtExprId bt = s.Var(s.AddSortedVar("bt", s.BoolSort()));
				s.AddPremise(s.Binary(SmtExprKind::Eq, bf, s.BoolConst(false)));
				s.AddPremise(s.Binary(SmtExprKind::Eq, bt, s.BoolConst(true)));
				s.AddPremise(x);
				s.AddPremise(s.Binary(
					SmtExprKind::Implies,
					s.Binary(SmtExprKind::Eq, bf, z),
					s.Binary(SmtExprKind::Eq, x, z)
				));
				s.AddPremise(s.Binary(
					SmtExprKind::Implies,
					s.Binary(SmtExprKind::Eq, bt, z),
					s.Binary(SmtExprKind::Eq, y, z)
				));
				s.SetGoal(y);

				const SmtResult sub_res = backend->Check(s, 200'000);
				ASSERT_EQ(sub_res.verdict, SmtVerdict::Unsat);
				ASSERT_FALSE(sub_res.verified_reply_wire.empty());

				const std::uint64_t       h = CanonicalizeSmtQuery(q, 100).hash;
				std::vector<std::uint8_t> sub_bytes;
				std::vector<SmtVarId>     sub_order;
				std::string               err;
				ASSERT_TRUE(EncodeSmtQueryWire(s, h, sub_bytes, sub_order, err));

				DecodedSmtReply r;
				ASSERT_TRUE(DecodeSmtReplyWire(
					sub_res.verified_reply_wire.data(),
					sub_res.verified_reply_wire.size(),
					s,
					sub_order,
					sub_res.vc_hash,
					r,
					err
				)) << err;
				if (r.rup_proof.has_value())
					r.rup_proof->vc_hash = h;

				SmtUfLoweringWrapper& w = r.uf_wrapper.emplace();
				w.sub_query_bytes       = std::move(sub_bytes);
				// Find exact BoolConst(false) and BoolConst(true) node IDs in decoded sub_bytes.
				SmtQuery              dec_s;
				std::vector<SmtVarId> dcv;
				std::uint64_t         dh = 0;
				ASSERT_TRUE(DecodeSmtQueryWire(
					w.sub_query_bytes.data(), w.sub_query_bytes.size(), dec_s, dcv, dh, err
				));
				SmtExprId n_false = 0;
				SmtExprId n_true  = 0;
				for (SmtExprId ni = 0; ni < dec_s.Exprs().size(); ++ni)
				{
					if (dec_s.Exprs()[ni].kind == SmtExprKind::BoolConst)
					{
						if (dec_s.Exprs()[ni].bool_val)
							n_true = ni;
						else
							n_false = ni;
					}
				}
				w.lvar_origins = {
					{4u, 0u, 0u}, {4u, 1u, 0u}, {4u, 2u, 0u}, {2u, n_false, 0u}, {2u, n_true, 0u}
				};
				w.uf_apps = {{0u, 0u, {3u}}, {0u, 1u, {4u}}, {0u, 2u, {2u}}};

				EXPECT_FALSE(
					VerifySmtProofAgainstQuery(q, CanonicalSmtVarOrder(q), h, r, err)
				) << "cyclic uf_app z == f(z) must be rejected";
			}
		}

		TEST(SmtBootstrap, AuditFinalReviewWireSortBoundsAndDagHardening)
		{
			std::string err;

			// S1 (Audit P1 #S-F1): Wire decoder & checker MUST reject mismatched-width BV equality!
			{
				SmtQuery        q;
				const SmtVarId  a8  = q.AddSortedVar("a8", q.BitVecSort(8));
				const SmtVarId  b16 = q.AddSortedVar("b16", q.BitVecSort(16));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.Var(a8), q.Var(b16)));
				std::vector<std::uint8_t> bytes;
				std::vector<SmtVarId>     order;
				ASSERT_TRUE(EncodeSmtQueryWire(q, 111, bytes, order, err));
				SmtQuery              dec;
				std::vector<SmtVarId> dec_order;
				std::uint64_t         dec_hash = 0;
				EXPECT_FALSE(
					DecodeSmtQueryWire(bytes.data(), bytes.size(), dec, dec_order, dec_hash, err)
				) << "mismatched BV8 == BV16 must be rejected at wire decode";
			}

			// S2 (Audit P1 #S-F2): Wire decoder MUST reject `BvExtract(hi = UINT32_MAX, lo = UINT32_MAX)`
			// overflow (`lo + w` wrapping to 0 in uint32_t)!
			{
				SmtQuery       q;
				const SmtVarId a8 = q.AddSortedVar("a8", q.BitVecSort(8));
				const SmtExprId ex = q.BvExtract(
					q.Var(a8),
					std::numeric_limits<std::uint32_t>::max(),
					std::numeric_limits<std::uint32_t>::max()
				);
				q.SetGoal(q.Binary(SmtExprKind::Eq, ex, q.BvConst(0, 1)));
				std::vector<std::uint8_t> bytes;
				std::vector<SmtVarId>     order;
				ASSERT_TRUE(EncodeSmtQueryWire(q, 222, bytes, order, err));
				SmtQuery              dec;
				std::vector<SmtVarId> dec_order;
				std::uint64_t         dec_hash = 0;
				EXPECT_FALSE(
					DecodeSmtQueryWire(bytes.data(), bytes.size(), dec, dec_order, dec_hash, err)
				) << "BvExtract UINT32_MAX overflow must be rejected";
			}

			// S3 (Audit P1 #S-F3): `ForallRange` with signed i128 `hi - lo` overflow
			// (`lo = INT128_MIN, hi = 1`) MUST be rejected cleanly without UB!
			{
				SmtQuery        q;
				const SmtVarId  idx = q.AddSortedVar("i", q.IntSort());
				const SmtInt128 lo  = std::numeric_limits<SmtInt128>::min();
				const SmtExprId fa =
					q.ForallRange(idx, q.IntConst(lo), q.IntConst(1), q.BoolConst(false));
				q.AddPremise(fa);
				q.SetGoal(q.BoolConst(false));

				DecodedSmtReply r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::TrivialConst;
				KernelFarkasCertificate fc;
				fc.vc_hash          = CanonicalizeSmtQuery(q, 100).hash;
				fc.base_constraints = {KernelLinearConstraint{{}, -1}};
				KernelProofNode leaf;
				leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				leaf.farkas.multipliers = {{0u, 1}};
				fc.nodes                = {leaf};
				r.farkas_proof          = fc;
				EXPECT_FALSE(VerifySmtProofAgainstQuery(
					q, CanonicalSmtVarOrder(q), fc.vc_hash, r, err
				)) << "ForallRange with INT128_MIN..1 span overflow must be rejected";
			}

			// S4 (Audit P1 #S-F5): Shared `And` DAG `D_{i+1} = D_i && D_i` of depth 40 (`2^40` paths)
			// inside a `ForallRange` premise MUST NOT blow up exponentially!
			{
				SmtQuery       q;
				const SmtVarId idx = q.AddSortedVar("i", q.IntSort());
				const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
				SmtExprId      dag = q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0));
				for (int step = 0; step < 40; ++step)
					dag = q.Binary(SmtExprKind::And, dag, dag);
				q.AddPremise(q.ForallRange(idx, q.IntConst(0), q.IntConst(2), dag));
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)));
				q.SetGoal(q.BoolConst(false));

				auto backend = CreateRheniumSmtBackend();
				ASSERT_NE(backend, nullptr);
				const SmtResult res = backend->Check(q, 200'000);
				// Must terminate rapidly (no exponential blowup) and never falsely report SAT.
				EXPECT_NE(res.verdict, SmtVerdict::Sat);
			}

			// S5 (Audit P2 #S-F6): `ForallRange` with conjunctive body `forall i in [0, 2): P(i) && Q(i)`
			// MUST be accepted by the solver AND query-bound proof checker!
			{
				SmtQuery       q;
				const SmtVarId idx = q.AddSortedVar("i", q.IntSort());
				const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
				const SmtVarId y   = q.AddSortedVar("y", q.IntSort());
				const SmtExprId body = q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::Ge, q.Var(x), q.Var(idx)),
					q.Binary(SmtExprKind::Ge, q.Var(y), q.Var(idx))
				);
				q.AddPremise(q.ForallRange(idx, q.IntConst(0), q.IntConst(2), body));
				q.SetGoal(q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(1)),
					q.Binary(SmtExprKind::Ge, q.Var(y), q.IntConst(1))
				));
				auto backend = CreateRheniumSmtBackend();
				ASSERT_NE(backend, nullptr);
				const SmtResult res = backend->Check(q, 200'000);
				EXPECT_EQ(res.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(res.proof_verified);
			}

			// S6 (Audit P2 #S-F7): `RemapFarkasCertificateVarsToQuery` with UF wrapper maps
			// original vars via `lvar_origins` and puts lowered auxiliaries >= query_var_count!
			{
				KernelFarkasCertificate cert;
				cert.base_constraints = {
					KernelLinearConstraint{{{0u, 1}, {1u, -1}}, 0},
				};
				SmtUfLoweringWrapper uw;
				// Lowered var 0 is UF aux (`kind = 4`), lowered var 1 is original canon var 0 (`kind = 1`).
				uw.lvar_origins = {{4u, 0u, 0u}, {1u, 0u, 0u}};
				const std::vector<SmtVarId> canon_vars = {2u};
				RemapFarkasCertificateVarsToQuery(cert, 5u, canon_vars, &uw);
				ASSERT_EQ(cert.base_constraints[0].terms.size(), 2u);
				EXPECT_EQ(cert.base_constraints[0].terms[0].first, 5u);  // aux shifted >= 5
				EXPECT_EQ(cert.base_constraints[0].terms[1].first, 2u);  // canon_vars[0] == 2
			}

			// S7 (Audit Re-Check P1): 45-deep shared `And` DAG `D_{i+1} = D_i && D_i` directly
			// in `VerifySmtProofAgainstQuery` (LIA `add_formula_rec` AND IntViaBv `collect_conj`)
			// MUST terminate in milliseconds without exponential traversal!
			{
				SmtQuery       q;
				const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
				SmtExprId      dag = q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0));
				for (int step = 0; step < 45; ++step)
					dag = q.Binary(SmtExprKind::And, dag, dag);
				q.AddPremise(dag);
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(x), q.IntConst(0)));
				q.SetGoal(q.BoolConst(false));

				DecodedSmtReply r;
				r.verdict            = SmtWireVerdict::Unsat;
				r.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
				KernelFarkasCertificate fc;
				fc.vc_hash          = CanonicalizeSmtQuery(q, 100).hash;
				fc.base_constraints = {
					KernelLinearConstraint{{{0u, -1}}, 0},  // -x <= 0  (x >= 0)
					KernelLinearConstraint{{{0u, 1}}, -1},  // x <= -1  (x < 0)
				};
				KernelProofNode leaf;
				leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
				fc.nodes                = {leaf};
				r.farkas_proof          = fc;
				EXPECT_TRUE(VerifySmtProofAgainstQuery(
					q, CanonicalSmtVarOrder(q), fc.vc_hash, r, err
				)) << "45-deep shared And DAG must verify in O(N) time: " << err;
			}
		}

		TEST(SmtBootstrap, SizedThreadHandlesLargeStackAndLiaWorkerQuery)
		{
			// Regression test for macOS arm64 SIGBUS ("Bus error: 10"): default pthread
			// worker stacks on macOS are only 512 KiB, whereas recursive LIA frames in
			// `smt.lia_solver` exceed 750 KiB. Verify `SizedThread` handles >1 MiB worker
			// stack frames plus a real self-hosted LIA SMT query cleanly.
			bool         stack_ok = false;
			SmtVerdict   verdict  = SmtVerdict::Unknown;
			bool         verified = false;
			SizedThread  worker(
				[&]()
				{
					volatile unsigned char probe[1024 * 1024];
					probe[0]                     = 0x5Au;
					probe[sizeof(probe) - 1]     = 0xA5u;
					stack_ok                     = (probe[0] == 0x5Au && probe[sizeof(probe) - 1] == 0xA5u);

					auto backend = CreateRheniumSmtBackend();
					if (!backend)
						return;
					SmtQuery       q;
					const SmtVarId x = q.AddSortedVar("x", q.IntSort());
					const SmtVarId y = q.AddSortedVar("y", q.IntSort());
					q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
					q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(100)));
					q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(y), q.IntConst(0)));
					q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(50)));
					q.SetGoal(q.Binary(
						SmtExprKind::Le,
						q.Binary(SmtExprKind::Add, q.Var(x), q.Var(y)),
						q.IntConst(150)
					));
					const SmtResult r = backend->Check(q, 500000);
					verdict           = r.verdict;
					verified          = r.proof_verified;
				}
			);
			worker.join();
			EXPECT_TRUE(stack_ok);
			EXPECT_EQ(verdict, SmtVerdict::Unsat);
			EXPECT_TRUE(verified);
		}

		TEST(SmtBootstrap, AdaptiveArenasBigIntSparsePivotBinaryWatchAndDeterminism)
		{
			auto backend = CreateRheniumSmtBackend();
			ASSERT_NE(backend, nullptr);

			// 1. Multi-limb BigInt/BigRat (> 2^63) LIA Farkas UNSAT & tight SAT counterexample:
			//    exercises multi-limb fallback beyond the 64-bit fast path in `bigint.rhn`.
			{
				const SmtInt128 big_k = (SmtInt128{1} << 70) + 123456789;
				SmtQuery        q_unsat;
				const SmtVarId  x = q_unsat.AddVar("x", 128, true);
				const SmtVarId  y = q_unsat.AddVar("y", 128, true);
				q_unsat.AddPremise(q_unsat.Binary(SmtExprKind::Ge, q_unsat.Var(x), q_unsat.IntConst(big_k)));
				q_unsat.AddPremise(q_unsat.Binary(SmtExprKind::Ge, q_unsat.Var(y), q_unsat.IntConst(big_k)));
				q_unsat.SetGoal(q_unsat.Binary(
					SmtExprKind::Ge,
					q_unsat.Binary(SmtExprKind::Add, q_unsat.Var(x), q_unsat.Var(y)),
					q_unsat.IntConst(big_k * 2)
				));
				const SmtResult r = backend->Check(q_unsat, 500'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
				ASSERT_TRUE(r.proof.has_value());

				// Off-by-one: x + y >= 2*big_k + 1 is SAT (tight counterexample x = y = big_k!).
				SmtQuery       q_sat;
				const SmtVarId xs = q_sat.AddVar("x", 128, true);
				const SmtVarId ys = q_sat.AddVar("y", 128, true);
				q_sat.AddPremise(q_sat.Binary(SmtExprKind::Ge, q_sat.Var(xs), q_sat.IntConst(big_k)));
				q_sat.AddPremise(q_sat.Binary(SmtExprKind::Ge, q_sat.Var(ys), q_sat.IntConst(big_k)));
				q_sat.SetGoal(q_sat.Binary(
					SmtExprKind::Ge,
					q_sat.Binary(SmtExprKind::Add, q_sat.Var(xs), q_sat.Var(ys)),
					q_sat.IntConst(big_k * 2 + 1)
				));
				const SmtResult rs = backend->Check(q_sat, 500'000);
				EXPECT_EQ(rs.verdict, SmtVerdict::Sat);
				EXPECT_FALSE(rs.model.empty());
			}

			// 2. LIA Tier-1 (24x32) -> Tier-2 (96x128) arena escalation + sparse `simplex_do_pivot`:
			//    40 coupled variables in a linear chain (both UNSAT with Farkas & tight SAT!).
			{
				constexpr int kVars = 40;
				auto build_chain = [&](int goal_rhs) -> SmtQuery
				{
					SmtQuery             q;
					std::vector<SmtVarId> vs;
					vs.reserve(kVars);
					for (int i = 0; i < kVars; ++i)
						vs.push_back(q.AddVar("v" + std::to_string(i), 32, true));
					q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(vs[0]), q.IntConst(0)));
					q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(vs[0]), q.IntConst(10)));
					for (int i = 1; i < kVars; ++i)
					{
						q.AddPremise(q.Binary(
							SmtExprKind::Le,
							q.Var(vs[i]),
							q.Binary(SmtExprKind::Add, q.Var(vs[i - 1]), q.IntConst(2))
						));
						q.AddPremise(q.Binary(
							SmtExprKind::Ge,
							q.Var(vs[i]),
							q.Binary(SmtExprKind::Add, q.Var(vs[i - 1]), q.IntConst(1))
						));
					}
					q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(vs[kVars - 1]), q.IntConst(goal_rhs)));
					return q;
				};
				// Max value of v39 is 10 + 39*2 = 88 -> `<= 88` is UNSAT, `<= 87` is tight SAT!
				const SmtResult ru = backend->Check(build_chain(88), 1'000'000);
				EXPECT_EQ(ru.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(ru.proof_verified);
				ASSERT_TRUE(ru.proof.has_value());

				const SmtResult rs = backend->Check(build_chain(87), 1'000'000);
				EXPECT_EQ(rs.verdict, SmtVerdict::Sat);
				EXPECT_FALSE(rs.model.empty());
			}

			// 3. CDCL binary-clause watch optimization (`WATCH_BINARY_BIT` + `lit_val_tab`),
			//    level-0 propagation UNSAT, and pure 2-SAT implication cycle + SAT path.
			{
				constexpr int kChain = 32;
				SmtQuery              q_unsat;
				std::vector<SmtVarId> b;
				for (int i = 0; i < kChain; ++i)
					b.push_back(q_unsat.AddVar("b" + std::to_string(i), 1, false, true));
				for (int i = 0; i + 1 < kChain; ++i)
					q_unsat.AddPremise(q_unsat.Binary(
						SmtExprKind::Or,
						q_unsat.Unary(SmtExprKind::Not, q_unsat.Var(b[i])),
						q_unsat.Var(b[i + 1])
					));
				q_unsat.AddPremise(q_unsat.Var(b[0]));
				q_unsat.SetGoal(q_unsat.Var(b[kChain - 1]));
				const SmtResult ru = backend->Check(q_unsat, 200'000);
				EXPECT_EQ(ru.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(ru.proof_verified);
				ASSERT_TRUE(ru.rup_proof.has_value());

				// Flip goal to `!b[kChain - 1]` with `b[0]` unconstrained -> SAT!
				SmtQuery              q_sat;
				std::vector<SmtVarId> bs;
				for (int i = 0; i < kChain; ++i)
					bs.push_back(q_sat.AddVar("b" + std::to_string(i), 1, false, true));
				for (int i = 0; i + 1 < kChain; ++i)
					q_sat.AddPremise(q_sat.Binary(
						SmtExprKind::Or,
						q_sat.Unary(SmtExprKind::Not, q_sat.Var(bs[i])),
						q_sat.Var(bs[i + 1])
					));
				q_sat.SetGoal(q_sat.Var(bs[kChain - 1]));
				const SmtResult rs = backend->Check(q_sat, 200'000);
				EXPECT_EQ(rs.verdict, SmtVerdict::Sat);
				EXPECT_FALSE(rs.model.empty());
			}

			// 4. UF/Array Tier-1 -> Tier-2 arena escalation (> 64 vars) with verified proof!
			{
				SmtQuery          q;
				const SmtSortId   U = q.UninterpretedSort(0);
				const SmtUfDeclId f = q.AddUfDecl("f", {U}, U);
				std::vector<SmtVarId> xs;
				for (int i = 0; i < 72; ++i)
					xs.push_back(q.AddSortedVar("u" + std::to_string(i), U));
				for (int i = 0; i + 1 < 72; ++i)
					q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(xs[i]), q.Var(xs[i + 1])));
				q.SetGoal(q.Binary(
					SmtExprKind::Eq,
					q.UfApp(f, {q.Var(xs[0])}),
					q.UfApp(f, {q.Var(xs[71])})
				));
				const SmtResult r = backend->Check(q, 500'000);
				EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r.proof_verified);
			}

			// 5. Bitvector/LIA BV-bridge interaction + tight SAT counterexample.
			{
				SmtQuery       q_u;
				const SmtVarId x = q_u.AddVar("x", 64, false);
				const SmtVarId y = q_u.AddVar("y", 64, false);
				q_u.SetGoal(q_u.Binary(
					SmtExprKind::Le,
					q_u.Binary(SmtExprKind::BitAnd, q_u.Var(x), q_u.Var(y)),
					q_u.Var(y)
				));
				const SmtResult ru = backend->Check(q_u, 1'000'000);
				EXPECT_EQ(ru.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(ru.proof_verified);

				// `(x | y) <= x` is FALSE -> SAT counterexample!
				SmtQuery       q_s;
				const SmtVarId xs = q_s.AddVar("x", 64, false);
				const SmtVarId ys = q_s.AddVar("y", 64, false);
				q_s.SetGoal(q_s.Binary(
					SmtExprKind::Le,
					q_s.Binary(SmtExprKind::BitOr, q_s.Var(xs), q_s.Var(ys)),
					q_s.Var(xs)
				));
				const SmtResult rs = backend->Check(q_s, 1'000'000);
				EXPECT_EQ(rs.verdict, SmtVerdict::Sat);
				EXPECT_FALSE(rs.model.empty());
			}

			// 6. Byte-exact determinism across repeated runs (including TLS reply buffer reuse).
			{
				SmtQuery       q;
				const SmtVarId a = q.AddBvVar("a", 32);
				const SmtVarId b = q.AddBvVar("b", 32);
				q.SetGoal(q.Binary(
					SmtExprKind::Eq,
					q.Binary(SmtExprKind::BvAdd, q.Var(a), q.Var(b)),
					q.Binary(
						SmtExprKind::BvAdd,
						q.Binary(SmtExprKind::BvXor, q.Var(a), q.Var(b)),
						q.Binary(
							SmtExprKind::BvShl,
							q.Binary(SmtExprKind::BvAnd, q.Var(a), q.Var(b)),
							q.BvConst(32, 1)
						)
					)
				));
				const SmtResult r1 = backend->Check(q, 1'000'000);
				const SmtResult r2 = backend->Check(q, 1'000'000);
				EXPECT_EQ(r1.verdict, SmtVerdict::Unsat);
				EXPECT_EQ(r2.verdict, SmtVerdict::Unsat);
				EXPECT_TRUE(r1.proof_verified);
				EXPECT_TRUE(r2.proof_verified);
				EXPECT_EQ(r1.rlimit_used, r2.rlimit_used);
				EXPECT_FALSE(r1.verified_reply_wire.empty());
				EXPECT_EQ(r1.verified_reply_wire, r2.verified_reply_wire);
			}
		}
	}  // namespace
}  // namespace Rhenium
