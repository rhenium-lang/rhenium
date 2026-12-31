#include "ProofKernel.h"
#include "SmtSolver.h"
#include "SmtWire.h"

#include <chrono>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace
{
	using namespace Rhenium;

	struct Rng
	{
		std::uint64_t s = 0x5EED123456789ABCuLL;

		std::uint64_t NextU64()
		{
			s ^= s << 13;
			s ^= s >> 7;
			s ^= s << 17;
			return s;
		}
		std::uint32_t NextU32(std::uint32_t mod)
		{
			return static_cast<std::uint32_t>(NextU64() % mod);
		}
		SmtUInt128 Mask(std::uint32_t w)
		{
			if (w >= 128)
				return ~SmtUInt128{0};
			return (SmtUInt128{1} << w) - 1u;
		}
		SmtUInt128 RandBv(std::uint32_t w)
		{
			const std::uint32_t mode = NextU32(10);
			if (mode == 0)
				return 0;
			if (mode == 1)
				return 1;
			if (mode == 2)
				return Mask(w);  // -1 / all 1s
			if (mode == 3)
				return SmtUInt128{1} << (w - 1);  // INT_MIN
			if (mode == 4)
				return (SmtUInt128{1} << (w - 1)) - 1u;  // INT_MAX
			if (mode == 5)
				return w;  // overshift boundary
			const SmtUInt128 lo = NextU64();
			const SmtUInt128 hi = NextU64();
			return ((hi << 64) | lo) & Mask(w);
		}
	};

	SmtExprId GenBvExpr(
		SmtQuery&                   q,
		Rng&                        rng,
		const std::vector<SmtVarId>& vars,
		std::uint32_t               w,
		int                         depth,
		bool                        allow_div_mul
	)
	{
		if (depth <= 0)
		{
			if (rng.NextU32(3) == 0)
				return q.BvConst(w, rng.RandBv(w));
			return q.Var(vars[rng.NextU32(static_cast<std::uint32_t>(vars.size()))]);
		}

		const std::uint32_t pick = rng.NextU32(28);
		if (pick < 4)
			return q.Var(vars[rng.NextU32(static_cast<std::uint32_t>(vars.size()))]);
		if (pick < 6)
			return q.BvConst(w, rng.RandBv(w));

		auto sub = [&]() { return GenBvExpr(q, rng, vars, w, depth - 1, allow_div_mul); };

		switch (pick)
		{
			case 6: return q.Unary(SmtExprKind::BvNeg, sub());
			case 7: return q.Unary(SmtExprKind::BvNot, sub());
			case 8: return q.Binary(SmtExprKind::BvAdd, sub(), sub());
			case 9: return q.Binary(SmtExprKind::BvSub, sub(), sub());
			case 10: return q.Binary(SmtExprKind::BvAnd, sub(), sub());
			case 11: return q.Binary(SmtExprKind::BvOr, sub(), sub());
			case 12: return q.Binary(SmtExprKind::BvXor, sub(), sub());
			case 13:
				return q.Binary(
					SmtExprKind::BvShl,
					sub(),
					rng.NextU32(2) == 0 ? q.BvConst(w, rng.NextU32(w + 3)) : sub()
				);
			case 14:
				return q.Binary(
					SmtExprKind::BvLShr,
					sub(),
					rng.NextU32(2) == 0 ? q.BvConst(w, rng.NextU32(w + 3)) : sub()
				);
			case 15:
				return q.Binary(
					SmtExprKind::BvAShr,
					sub(),
					rng.NextU32(2) == 0 ? q.BvConst(w, rng.NextU32(w + 3)) : sub()
				);
			case 16:
				return allow_div_mul && w <= 16
				         ? q.Binary(SmtExprKind::BvMul, sub(), sub())
				         : q.Binary(SmtExprKind::BvMul, sub(), q.BvConst(w, rng.NextU32(15) + 1));
			case 17:
				return allow_div_mul && w <= 8
				         ? q.Binary(SmtExprKind::BvUDiv, sub(), sub())
				         : q.Binary(SmtExprKind::BvUDiv, sub(), q.BvConst(w, 1u << (rng.NextU32(w > 4 ? 4 : w))));
			case 18:
				return allow_div_mul && w <= 8
				         ? q.Binary(SmtExprKind::BvURem, sub(), sub())
				         : q.Binary(SmtExprKind::BvURem, sub(), q.BvConst(w, 1u << (rng.NextU32(w > 4 ? 4 : w))));
			case 19:
				return allow_div_mul && w <= 8 ? q.Binary(SmtExprKind::BvSDiv, sub(), sub())
				                               : q.Binary(SmtExprKind::BvAdd, sub(), sub());
			case 20:
				return allow_div_mul && w <= 8 ? q.Binary(SmtExprKind::BvSRem, sub(), sub())
				                               : q.Binary(SmtExprKind::BvSub, sub(), sub());
			case 21:
				if (w >= 4 && w <= 32)
					return q.Unary(SmtExprKind::BvPopcount, sub());
				return q.Unary(SmtExprKind::BvNot, sub());
			case 22:
				if (w >= 4 && w <= 32)
					return q.Unary(SmtExprKind::BvCtlz, sub());
				return q.Unary(SmtExprKind::BvNeg, sub());
			case 23:
				if (w >= 4 && w <= 32)
					return q.Unary(SmtExprKind::BvCttz, sub());
				return q.Unary(SmtExprKind::BvNot, sub());
			case 24:
				if (w == 16 || w == 32 || w == 64)
					return q.Unary(SmtExprKind::BvBswap, sub());
				return q.Unary(SmtExprKind::BvNeg, sub());
			case 25:
				if (w >= 2)
				{
					const std::uint32_t half = w / 2;
					const SmtExprId     lo   = q.BvExtract(sub(), half - 1, 0);
					const SmtExprId     hi   = q.BvExtract(sub(), w - 1, half);
					return q.Binary(SmtExprKind::BvConcat, lo, hi);
				}
				return sub();
			case 26:
				if (w >= 4)
				{
					const SmtExprId narrow = q.BvResize(SmtExprKind::BvTrunc, sub(), w / 2);
					return rng.NextU32(2) == 0 ? q.BvResize(SmtExprKind::BvZExt, narrow, w)
					                           : q.BvResize(SmtExprKind::BvSExt, narrow, w);
				}
				return sub();
			default:
				{
					const SmtExprId cond = q.Binary(SmtExprKind::BvULt, sub(), sub());
					return q.Ite(cond, sub(), sub());
				}
		}
	}

	SmtExprId GenBvPred(
		SmtQuery&                    q,
		Rng&                         rng,
		const std::vector<SmtVarId>& vars,
		std::uint32_t                w,
		int                          depth,
		bool                         allow_div_mul
	)
	{
		const SmtExprId     a    = GenBvExpr(q, rng, vars, w, depth, allow_div_mul);
		const SmtExprId     b    = GenBvExpr(q, rng, vars, w, depth, allow_div_mul);
		const std::uint32_t pick = rng.NextU32(12);
		switch (pick)
		{
			case 0: return q.Binary(SmtExprKind::Eq, a, b);
			case 1: return q.Binary(SmtExprKind::Ne, a, b);
			case 2: return q.Binary(SmtExprKind::BvULt, a, b);
			case 3: return q.Binary(SmtExprKind::BvULe, a, b);
			case 4: return q.Binary(SmtExprKind::BvSLt, a, b);
			case 5: return q.Binary(SmtExprKind::BvSLe, a, b);
			case 6: return q.Binary(SmtExprKind::BvUAddOvf, a, b);
			case 7: return q.Binary(SmtExprKind::BvSAddOvf, a, b);
			case 8: return q.Binary(SmtExprKind::BvUSubOvf, a, b);
			case 9: return q.Binary(SmtExprKind::BvSSubOvf, a, b);
			case 10:
				return (allow_div_mul && w <= 16) ? q.Binary(SmtExprKind::BvUMulOvf, a, b)
				                                  : q.Binary(SmtExprKind::BvULt, a, b);
			default:
				return (allow_div_mul && w <= 16) ? q.Binary(SmtExprKind::BvSMulOvf, a, b)
				                                  : q.Binary(SmtExprKind::BvSLt, a, b);
		}
	}

	SmtExprId GenIntExpr(
		SmtQuery&                    q,
		Rng&                         rng,
		const std::vector<SmtVarId>& vars,
		int                          depth,
		bool                         allow_nia
	)
	{
		if (depth <= 0)
		{
			if (rng.NextU32(3) == 0)
			{
				const std::int64_t c = static_cast<std::int64_t>(rng.NextU32(21)) - 10;
				return q.IntConst(c);
			}
			return q.Var(vars[rng.NextU32(static_cast<std::uint32_t>(vars.size()))]);
		}
		const std::uint32_t pick = rng.NextU32(allow_nia ? 14 : 10);
		if (pick < 3)
			return q.Var(vars[rng.NextU32(static_cast<std::uint32_t>(vars.size()))]);
		if (pick < 4)
			return q.IntConst(static_cast<std::int64_t>(rng.NextU32(25)) - 12);
		auto sub = [&]() { return GenIntExpr(q, rng, vars, depth - 1, allow_nia); };
		switch (pick)
		{
			case 4: return q.Unary(SmtExprKind::Neg, sub());
			case 5: return q.Binary(SmtExprKind::Add, sub(), sub());
			case 6: return q.Binary(SmtExprKind::Sub, sub(), sub());
			case 7:
				{
					const std::int64_t k = static_cast<std::int64_t>(rng.NextU32(9)) - 4;
					return q.Binary(SmtExprKind::Mul, q.IntConst(k), sub());
				}
			case 8:
				{
					const std::int64_t d = static_cast<std::int64_t>(rng.NextU32(5)) + 2;
					return q.Binary(
						rng.NextU32(2) == 0 ? SmtExprKind::Div : SmtExprKind::DivEuclid,
						sub(),
						q.IntConst(d)
					);
				}
			case 9:
				{
					const std::int64_t d = static_cast<std::int64_t>(rng.NextU32(5)) + 2;
					return q.Binary(
						rng.NextU32(2) == 0 ? SmtExprKind::Mod : SmtExprKind::ModEuclid,
						sub(),
						q.IntConst(d)
					);
				}
			case 10: return q.Binary(SmtExprKind::Mul, sub(), sub());
			case 11:
				{
					const SmtExprId cond = q.Binary(SmtExprKind::Le, sub(), sub());
					return q.Ite(cond, sub(), sub());
				}
			default:
				return q.Binary(SmtExprKind::Add, sub(), sub());
		}
	}

	SmtExprId GenIntPred(
		SmtQuery&                    q,
		Rng&                         rng,
		const std::vector<SmtVarId>& vars,
		int                          depth,
		bool                         allow_nia
	)
	{
		const SmtExprId     a    = GenIntExpr(q, rng, vars, depth, allow_nia);
		const SmtExprId     b    = GenIntExpr(q, rng, vars, depth, allow_nia);
		const std::uint32_t pick = rng.NextU32(6);
		switch (pick)
		{
			case 0: return q.Binary(SmtExprKind::Eq, a, b);
			case 1: return q.Binary(SmtExprKind::Ne, a, b);
			case 2: return q.Binary(SmtExprKind::Lt, a, b);
			case 3: return q.Binary(SmtExprKind::Le, a, b);
			case 4: return q.Binary(SmtExprKind::Gt, a, b);
			default: return q.Binary(SmtExprKind::Ge, a, b);
		}
	}

	const char* VerdictStr(SmtVerdict v)
	{
		switch (v)
		{
			case SmtVerdict::Unsat: return "unsat";
			case SmtVerdict::Sat: return "sat";
			case SmtVerdict::Unknown: return "unknown";
		}
		return "unknown";
	}
}  // namespace

int main(int argc, char** argv)
{
	std::string   suite    = "qf_bv";
	std::uint32_t count    = 500;
	std::uint64_t seed     = 0x20261228ULL;
	std::uint64_t rlimit   = 2'000'000;
	std::string   dump_dir;

	for (int i = 1; i < argc; ++i)
	{
		const std::string arg = argv[i];
		if (arg == "-h" || arg == "--help")
		{
			std::cout << "Usage: smt_parity_driver [--suite=qf_bv|qf_lia|qf_nia|qf_aufbv|qf_auflia] "
			             "[--count=N] [--seed=HEX_OR_DEC] [--rlimit=N] [--dump-smt2-dir=DIR]\n";
			return 0;
		}
		else if (arg.rfind("--suite=", 0) == 0)
			suite = arg.substr(8);
		else if (arg.rfind("--count=", 0) == 0)
			count = static_cast<std::uint32_t>(std::stoul(arg.substr(8)));
		else if (arg.rfind("--seed=", 0) == 0)
			seed = std::stoull(arg.substr(7));
		else if (arg.rfind("--rlimit=", 0) == 0)
			rlimit = std::stoull(arg.substr(9));
		else if (arg.rfind("--dump-smt2-dir=", 0) == 0)
			dump_dir = arg.substr(16);
	}

	if (!dump_dir.empty())
		std::filesystem::create_directories(dump_dir);

	auto backend = CreateRheniumSmtBackend();
	Rng  rng{seed};

	const std::uint32_t widths[] = {1, 4, 8, 8, 16, 32, 64};

	for (std::uint32_t idx = 0; idx < count; ++idx)
	{
		SmtQuery      q;
		std::uint32_t w = widths[idx % 7];

		if (suite == "qf_bv")
		{
			const std::uint32_t   nvars = 2 + rng.NextU32(2);
			std::vector<SmtVarId> vars;
			for (std::uint32_t v = 0; v < nvars; ++v)
				vars.push_back(q.AddBvVar("v" + std::to_string(v), w));

			// Mix pure random predicates with algebraic / edge-case div-by-zero & INT_MIN/-1 queries.
			const std::uint32_t pattern = idx % 10;
			if (pattern == 0 && w >= 4 && w <= 8)
			{
				// Explicit div-by-zero & INT_MIN/-1 edge-case check!
				const SmtExprId a = q.Var(vars[0]);
				const SmtExprId b = q.Var(vars[1]);
				q.AddPremise(q.Binary(SmtExprKind::Eq, b, q.BvConst(w, 0)));
				const SmtExprId uq = q.Binary(SmtExprKind::BvUDiv, a, b);
				const SmtExprId ur = q.Binary(SmtExprKind::BvURem, a, b);
				const SmtExprId sq = q.Binary(SmtExprKind::BvSDiv, a, b);
				const SmtExprId sr = q.Binary(SmtExprKind::BvSRem, a, b);
				const SmtExprId exp_sq = q.Ite(
					q.Binary(SmtExprKind::BvSLt, a, q.BvConst(w, 0)),
					q.BvConst(w, 1),
					q.BvConst(w, rng.Mask(w))
				);
				q.SetGoal(
					q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::And, q.Binary(SmtExprKind::Eq, uq, q.BvConst(w, rng.Mask(w))), q.Binary(SmtExprKind::Eq, ur, a)),
						q.Binary(SmtExprKind::And, q.Binary(SmtExprKind::Eq, sq, exp_sq), q.Binary(SmtExprKind::Eq, sr, a))
					)
				);
			}
			else if (pattern == 1 && w >= 4 && w <= 8)
			{
				// INT_MIN / -1 signed division edge case!
				const SmtExprId a = q.Var(vars[0]);
				const SmtExprId b = q.Var(vars[1]);
				const SmtUInt128 imin = SmtUInt128{1} << (w - 1);
				q.AddPremise(q.Binary(SmtExprKind::Eq, a, q.BvConst(w, imin)));
				q.AddPremise(q.Binary(SmtExprKind::Eq, b, q.BvConst(w, rng.Mask(w))));
				q.SetGoal(
					q.Binary(
						SmtExprKind::And,
						q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::BvSDiv, a, b), q.BvConst(w, imin)),
						q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::BvSRem, a, b), q.BvConst(w, 0))
					)
				);
			}
			else
			{
				const std::uint32_t nprem = rng.NextU32(4);
				for (std::uint32_t p = 0; p < nprem; ++p)
					q.AddPremise(GenBvPred(q, rng, vars, w, 2, w <= 8));
				q.SetGoal(GenBvPred(q, rng, vars, w, 2, w <= 8));
			}
		}
		else if (suite == "qf_lia" || suite == "qf_nia")
		{
			const bool          is_nia = (suite == "qf_nia");
			const std::uint32_t nvars  = 2 + rng.NextU32(3);
			std::vector<SmtVarId> vars;
			const std::uint32_t bw     = is_nia ? 8u : (rng.NextU32(2) == 0 ? 16u : 32u);
			const bool          sgn    = rng.NextU32(2) != 0;
			w                          = bw;
			for (std::uint32_t v = 0; v < nvars; ++v)
				vars.push_back(q.AddVar("x" + std::to_string(v), bw, sgn, false));
			const std::uint32_t nprem = 1 + rng.NextU32(4);
			for (std::uint32_t p = 0; p < nprem; ++p)
			{
				SmtExprId pr = GenIntPred(q, rng, vars, 2, is_nia);
				if (rng.NextU32(4) == 0)
					pr = q.Binary(SmtExprKind::Or, pr, GenIntPred(q, rng, vars, 1, is_nia));
				q.AddPremise(pr);
			}
			q.SetGoal(GenIntPred(q, rng, vars, 2, is_nia));
		}
		else if (suite == "qf_aufbv")
		{
			const std::uint32_t addr_w = (idx % 3 == 0) ? 8u : ((idx % 3 == 1) ? 16u : 64u);
			const std::uint32_t val_w  = (idx % 2 == 0) ? 8u : 32u;
			w                          = addr_w;
			const SmtSortId   as       = q.BitVecSort(addr_w);
			const SmtSortId   vs       = q.BitVecSort(val_w);
			const SmtUfDeclId uf       = q.AddUfDecl("f", {vs}, vs);
			const SmtVarId    M        = q.AddArrayVar("M", as, vs);
			const SmtVarId    p0       = q.AddBvVar("p0", addr_w);
			const SmtVarId    p1       = q.AddBvVar("p1", addr_w);
			const SmtVarId    v0       = q.AddBvVar("v0", val_w);
			const SmtVarId    v1       = q.AddBvVar("v1", val_w);

			SmtExprId cur = (rng.NextU32(4) == 0)
			                  ? q.ArrayConst(as, vs, q.BvConst(val_w, rng.RandBv(val_w)))
			                  : q.Var(M);
			const std::uint32_t nstores = 1 + rng.NextU32(3);
			for (std::uint32_t s = 0; s < nstores; ++s)
			{
				const SmtExprId k = (s == 0)
				                      ? q.Var(p0)
				                      : q.Binary(SmtExprKind::BvAdd, q.Var(p0), q.BvConst(addr_w, s));
				const SmtExprId v = (s % 2 == 0) ? q.Var(v0) : q.Var(v1);
				cur               = q.ArrayStore(cur, k, v);
			}
			const std::uint32_t pat = rng.NextU32(5);
			if (pat == 0)
			{
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(p1), q.Var(p0)));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.UfApp(uf, {q.ArraySelect(cur, q.Var(p1))}),
						q.UfApp(uf, {q.Var(v0)})
					)
				);
			}
			else if (pat == 1)
			{
				const SmtExprId k1 = q.Binary(SmtExprKind::BvAdd, q.Var(p0), q.BvConst(addr_w, 1));
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(p1), q.Var(p0)));
				q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(p1), k1));
				q.SetGoal(
					q.Binary(SmtExprKind::Eq, q.ArraySelect(cur, q.Var(p1)), q.ArraySelect(q.Var(M), q.Var(p1)))
				);
			}
			else if (pat == 2)
			{
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.UfApp(uf, {q.Var(v0)}), q.Var(v1)));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Eq,
						q.UfApp(uf, {q.ArraySelect(cur, q.Var(p0))}),
						q.Var(v1)
					)
				);
			}
			else if (pat == 3)
			{
				// Unconstrained p1 read — typically SAT!
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(cur, q.Var(p1)), q.Var(v0)));
			}
			else
			{
				// UF non-injectivity or congruence with bitwise arithmetic
				const SmtExprId x0 = q.Binary(SmtExprKind::BvXor, q.Var(v0), q.Var(v0));
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(v1), q.BvConst(val_w, 0)));
				q.SetGoal(
					q.Binary(SmtExprKind::Eq, q.UfApp(uf, {x0}), q.UfApp(uf, {q.Var(v1)}))
				);
			}
		}
		else if (suite == "qf_auflia")
		{
			w = 32;
			const SmtSortId   is    = q.IntSort();
			const SmtUfDeclId uf    = q.AddUfDecl("g", {is}, is);
			const SmtVarId    A     = q.AddArrayVar("A", is, is);
			const SmtVarId    i     = q.AddVar("i", 16, false);
			const SmtVarId    j     = q.AddVar("j", 16, false);
			const SmtVarId    v     = q.AddVar("v", 16, true);
			const std::uint32_t pat = rng.NextU32(5);
			if (pat == 0)
			{
				const SmtExprId B = q.ArrayStore(q.Var(A), q.Var(i), q.Var(v));
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(j), q.Var(i)));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(B, q.Var(j)), q.Var(v)));
			}
			else if (pat == 1)
			{
				const SmtExprId c0 = q.ArrayConst(is, is, q.IntConst(static_cast<std::int64_t>(rng.NextU32(10))));
				const SmtExprId B  = q.ArrayStore(c0, q.Var(i), q.Var(v));
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(i), q.Var(j)));
				q.SetGoal(q.Binary(SmtExprKind::Le, q.ArraySelect(B, q.Var(j)), q.IntConst(10)));
			}
			else if (pat == 2)
			{
				q.AddPremise(q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::Add, q.Var(i), q.IntConst(1)), q.Var(j)));
				q.AddPremise(q.Binary(SmtExprKind::Ge, q.UfApp(uf, {q.Var(j)}), q.IntConst(5)));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Ge,
						q.UfApp(uf, {q.Binary(SmtExprKind::Add, q.Var(i), q.IntConst(1))}),
						q.IntConst(4)
					)
				);
			}
			else if (pat == 3)
			{
				// Bounded ForallRange over array!
				const SmtVarId bi = q.AddVar("bi", 16, false);
				const std::int64_t n = 2 + static_cast<std::int64_t>(rng.NextU32(6));
				q.AddPremise(q.ForallRange(
					bi,
					q.IntConst(0),
					q.IntConst(n),
					q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(bi)), q.IntConst(3))
				));
				q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(i), q.IntConst(n)));
				q.SetGoal(
					q.Binary(
						SmtExprKind::Ge,
						q.ArraySelect(q.Var(A), q.Var(i)),
						q.IntConst(rng.NextU32(2) == 0 ? 3 : 4)
					)
				);
			}
			else
			{
				const SmtExprId B = q.ArrayStore(q.Var(A), q.Var(i), q.Var(v));
				q.SetGoal(q.Binary(SmtExprKind::Eq, q.ArraySelect(B, q.Var(j)), q.Var(v)));
			}
		}

		const auto      t0 = std::chrono::steady_clock::now();
		const SmtResult r  = backend->Check(q, rlimit);
		const auto      t1 = std::chrono::steady_clock::now();
		const auto      us =
			std::chrono::duration_cast<std::chrono::microseconds>(t1 - t0).count();

		std::string smt2_path;
		if (!dump_dir.empty())
		{
			const CanonicalSmtVC canon = CanonicalizeSmtQuery(q, rlimit);
			smt2_path = dump_dir + "/q_" + std::to_string(idx) + ".smt2";
			std::ofstream out(smt2_path);
			out << canon.smtlib2;
		}

		std::cout << "{\"id\":" << idx << ",\"width\":" << w << ",\"verdict\":\""
		          << VerdictStr(r.verdict) << "\",\"proof_verified\":"
		          << (r.proof_verified ? "true" : "false") << ",\"us\":" << us
		          << ",\"smt2\":\"" << smt2_path << "\"}\n";
	}
	return 0;
}
