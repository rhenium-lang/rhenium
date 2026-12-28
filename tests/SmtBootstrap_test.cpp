#include "ProofKernel.h"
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
			pc.ir_hash     = 0xCAFEBABEULL;
			ObligationCertificate ob;
			ob.kind             = VerificationObligationKind::Assert;
			ob.witness.kind     = ProofWitnessKind::RupProof;
			ob.witness.rup      = cert;
			pc.obligations.push_back(ob);

			const auto bytes = SerializeProofCertificate(pc);
			auto       round = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
			ASSERT_TRUE(round.has_value()) << err;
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
	}  // namespace
}  // namespace Rhenium
