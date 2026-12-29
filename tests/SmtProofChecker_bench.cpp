#include "ProofKernel.h"
#include "SmtProofChecker.h"
#include "SmtSolver.h"
#include "SmtWire.h"

#include <benchmark/benchmark.h>

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <new>
#include <string>
#include <vector>

#ifdef RHENIUM_HEAP_PROBE
#include <unordered_map>
namespace
{
	struct HeapProbe
	{
		std::unordered_map<void*, std::size_t> live;
		std::size_t                            bytes           = 0;
		std::size_t                            peak            = 0;
		std::size_t                            requests        = 0;
		std::size_t                            requested_bytes = 0;
		bool                                   busy            = false;

		void Remember(void* pointer, std::size_t size)
		{
			if (!pointer || busy)
				return;
			busy = true;
			live.emplace(pointer, size);
			bytes += size;
			++requests;
			requested_bytes += size;
			peak = std::max(peak, bytes);
			busy = false;
		}
		void Forget(void* pointer)
		{
			if (!pointer || busy)
				return;
			busy = true;
			const auto found = live.find(pointer);
			if (found != live.end())
			{
				bytes -= found->second;
				live.erase(found);
			}
			busy = false;
		}
	};
	thread_local HeapProbe* active_heap = nullptr;
}  // namespace

extern "C" void* __real_malloc(std::size_t);
extern "C" void* __real_calloc(std::size_t, std::size_t);
extern "C" void* __real_realloc(void*, std::size_t);
extern "C" void  __real_free(void*);

extern "C" void* __wrap_malloc(std::size_t size)
{
	void* result = __real_malloc(size);
	if (active_heap)
		active_heap->Remember(result, size);
	return result;
}
extern "C" void* __wrap_calloc(std::size_t count, std::size_t size)
{
	void* result = __real_calloc(count, size);
	if (active_heap && result)
		active_heap->Remember(result, count * size);
	return result;
}
extern "C" void* __wrap_realloc(void* previous, std::size_t size)
{
	std::size_t old_size = 0;
	if (active_heap && !active_heap->busy)
	{
		const auto found = active_heap->live.find(previous);
		if (found != active_heap->live.end())
			old_size = found->second;
		active_heap->Forget(previous);
	}
	void* result = __real_realloc(previous, size);
	if (active_heap)
	{
		if (result)
			active_heap->Remember(result, size);
		else if (size && old_size)
			active_heap->Remember(previous, old_size);
	}
	return result;
}
extern "C" void __wrap_free(void* pointer)
{
	if (active_heap)
		active_heap->Forget(pointer);
	__real_free(pointer);
}
__attribute__((noinline)) void* operator new(std::size_t size)
{
	if (void* p = std::malloc(size ? size : 1))
		return p;
	throw std::bad_alloc();
}
__attribute__((noinline)) void* operator new[](std::size_t size) { return ::operator new(size); }
__attribute__((noinline)) void  operator delete(void* p) noexcept { std::free(p); }
__attribute__((noinline)) void  operator delete[](void* p) noexcept { std::free(p); }
__attribute__((noinline)) void  operator delete(void* p, std::size_t) noexcept { std::free(p); }
__attribute__((noinline)) void  operator delete[](void* p, std::size_t) noexcept { std::free(p); }
#endif

namespace
{
	using namespace Rhenium;

	struct SolvedFixture
	{
		SmtQuery              query;
		std::vector<SmtVarId> canonical_vars;
		std::uint64_t         vc_hash = 0;
		DecodedSmtReply       reply;
		bool                  ready = false;
		std::string           error;
	};

	SolvedFixture SolveAndCapture(SmtQuery query, std::uint64_t rlimit = 1'000'000)
	{
		SolvedFixture f;
		f.query          = std::move(query);
		f.canonical_vars = CanonicalSmtVarOrder(f.query);
		auto backend     = CreateRheniumSmtBackend();
		if (!backend)
		{
			f.error = "CreateRheniumSmtBackend returned null";
			return f;
		}
		const SmtResult res = backend->Check(f.query, rlimit);
		if (res.verdict != SmtVerdict::Unsat || !res.proof_verified
		    || res.verified_reply_wire.empty())
		{
			f.error = "solver did not produce verified UNSAT proof";
			return f;
		}
		f.vc_hash = res.vc_hash;
		if (!DecodeSmtReplyWire(
				res.verified_reply_wire.data(),
				res.verified_reply_wire.size(),
				f.query,
				f.canonical_vars,
				f.vc_hash,
				f.reply,
				f.error
			))
			return f;
		if (!VerifySmtProofAgainstQuery(
				f.query, f.canonical_vars, f.vc_hash, f.reply, f.error
			))
			return f;
		f.ready = true;
		return f;
	}

	template <class Fn>
	void RecordHeapProbe(benchmark::State& state, Fn&& fn)
	{
#ifdef RHENIUM_HEAP_PROBE
		HeapProbe heap;
		active_heap = &heap;
		fn();
		active_heap                                = nullptr;
		state.counters["allocation_requests"]      = static_cast<double>(heap.requests);
		state.counters["requested_bytes"]          = static_cast<double>(heap.requested_bytes);
		state.counters["peak_bytes"]               = static_cast<double>(heap.peak);
		state.counters["live_after_op_bytes"]      = static_cast<double>(heap.bytes);
#else
		(void)state;
		(void)fn;
#endif
	}

	void RunFixtureBench(benchmark::State& state, const SolvedFixture& f)
	{
		if (!f.ready)
		{
			state.SkipWithError(f.error.empty() ? "fixture failed" : f.error.c_str());
			return;
		}
		if (f.reply.rup_proof.has_value())
		{
			state.counters["rup_vars"]    = static_cast<double>(f.reply.rup_proof->num_vars);
			state.counters["rup_init"]    = static_cast<double>(f.reply.rup_proof->initial_clauses.size());
			state.counters["rup_steps"]   = static_cast<double>(f.reply.rup_proof->steps.size());
		}
		if (f.reply.farkas_proof.has_value())
		{
			state.counters["farkas_base"]  = static_cast<double>(f.reply.farkas_proof->base_constraints.size());
			state.counters["farkas_disj"]  = static_cast<double>(f.reply.farkas_proof->disjunctions.size());
			state.counters["farkas_nodes"] = static_cast<double>(f.reply.farkas_proof->nodes.size());
		}
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifySmtProofAgainstQuery(
				f.query, f.canonical_vars, f.vc_hash, f.reply, err
			);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifySmtProofAgainstQuery(
				f.query, f.canonical_vars, f.vc_hash, f.reply, perr
			);
			benchmark::DoNotOptimize(ok);
		});
	}

	// 1. BoolTseitin benchmark: chained equivalence / XOR / ITE parity tautology.
	void BM_BoolTseitin(benchmark::State& state)
	{
		const int              n = static_cast<int>(state.range(0));
		SmtQuery               q;
		std::vector<SmtVarId>  vs;
		vs.reserve(static_cast<std::size_t>(n));
		for (int i = 0; i < n; ++i)
			vs.push_back(q.AddVar("b" + std::to_string(i), 1, false, true));
		// Premise chain: b[i] == (b[i-1] xor b[0]) for i >= 2, plus ITE + Implies links.
		SmtExprId acc = q.Var(vs[0]);
		for (int i = 1; i < n; ++i)
		{
			const SmtExprId nxt = q.Binary(SmtExprKind::Xor, acc, q.Var(vs[i]));
			q.AddPremise(q.Binary(
				SmtExprKind::Implies,
				q.Var(vs[i]),
				q.Binary(SmtExprKind::Or, nxt, q.Unary(SmtExprKind::Not, nxt))
			));
			acc = nxt;
		}
		// Goal: acc == (acc xor false), proved through full Tseitin CNF + RUP.
		SmtExprId rev = q.Var(vs[n - 1]);
		for (int i = n - 2; i >= 0; --i)
			rev = q.Binary(SmtExprKind::Xor, rev, q.Var(vs[i]));
		q.SetGoal(q.Binary(SmtExprKind::Eq, acc, rev));
		const SolvedFixture f = SolveAndCapture(std::move(q), 500'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_BoolTseitin)->Arg(4)->Arg(10);

	// 2. BV AIG benchmark: 32-bit add/sub/xor/shift/bswap identity + overflow predicate.
	void BM_BvAig_ArithBitmanip(benchmark::State& state)
	{
		const std::uint32_t w = static_cast<std::uint32_t>(state.range(0));
		SmtQuery            q;
		const SmtVarId      x = q.AddBvVar("x", w);
		const SmtVarId      y = q.AddBvVar("y", w);
		// ((x + y) - y) == x && bswap(bswap(x)) == x && (x ^ y) == ((x | y) & ~(x & y))
		const SmtExprId c1 = q.Binary(
			SmtExprKind::Eq,
			q.Binary(SmtExprKind::BvSub, q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Var(y)), q.Var(y)),
			q.Var(x)
		);
		const SmtExprId c2 = q.Binary(
			SmtExprKind::Eq,
			q.Unary(SmtExprKind::BvBswap, q.Unary(SmtExprKind::BvBswap, q.Var(x))),
			q.Var(x)
		);
		const SmtExprId c3 = q.Binary(
			SmtExprKind::Eq,
			q.Binary(SmtExprKind::BvXor, q.Var(x), q.Var(y)),
			q.Binary(
				SmtExprKind::BvAnd,
				q.Binary(SmtExprKind::BvOr, q.Var(x), q.Var(y)),
				q.Unary(SmtExprKind::BvNot, q.Binary(SmtExprKind::BvAnd, q.Var(x), q.Var(y)))
			)
		);
		q.SetGoal(q.Binary(SmtExprKind::And, c1, q.Binary(SmtExprKind::And, c2, c3)));
		const SolvedFixture f = SolveAndCapture(std::move(q), 2'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_BvAig_ArithBitmanip)->Arg(16)->Arg(32)->Arg(64);

	// 3. BV AIG with division auxiliary witness (`a == (a/b)*b + (a%b)` for b != 0).
	void BM_BvAig_DivRem(benchmark::State& state)
	{
		const std::uint32_t w = static_cast<std::uint32_t>(state.range(0));
		SmtQuery            q;
		const SmtVarId      a = q.AddBvVar("a", w);
		const SmtVarId      b = q.AddBvVar("b", w);
		q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.BvConst(w, 0)));
		const SmtExprId uq = q.Binary(SmtExprKind::BvUDiv, q.Var(a), q.Var(b));
		const SmtExprId ur = q.Binary(SmtExprKind::BvURem, q.Var(a), q.Var(b));
		q.SetGoal(q.Binary(
			SmtExprKind::And,
			q.Binary(
				SmtExprKind::Eq,
				q.Binary(SmtExprKind::BvAdd, q.Binary(SmtExprKind::BvMul, uq, q.Var(b)), ur),
				q.Var(a)
			),
			q.Binary(SmtExprKind::BvULt, ur, q.Var(b))
		));
		const SolvedFixture f = SolveAndCapture(std::move(q), 2'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_BvAig_DivRem)->Arg(8)->Arg(12);

	// 4. IntViaBv benchmark: bounded integer bitwise mask & shift safety.
	void BM_IntViaBv_Bitwise(benchmark::State& state)
	{
		SmtQuery       q;
		const SmtVarId x = q.AddVar("x", 16, false);
		const SmtVarId y = q.AddVar("y", 16, false);
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(255)));
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(255)));
		const SmtExprId masked = q.Binary(SmtExprKind::BitAnd, q.Var(x), q.IntConst(15));
		const SmtExprId shifted = q.Binary(SmtExprKind::Shr, q.Var(y), q.IntConst(4));
		q.SetGoal(q.Binary(
			SmtExprKind::Le,
			q.Binary(SmtExprKind::Add, masked, shifted),
			q.IntConst(30)
		));
		const SolvedFixture f = SolveAndCapture(std::move(q), 2'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_IntViaBv_Bitwise);

	// 5. LIA Farkas: wide linear constraint chain (`n` premises -> O(n^2) bottleneck in unoptimized checker!).
	void BM_LiaFarkas_WideChain(benchmark::State& state)
	{
		const int             n = static_cast<int>(state.range(0));
		SmtQuery              q;
		std::vector<SmtVarId> vs;
		vs.reserve(static_cast<std::size_t>(n + 1));
		for (int i = 0; i <= n; ++i)
			vs.push_back(q.AddVar("x" + std::to_string(i), 32, true));
		q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(vs[0]), q.IntConst(0)));
		for (int i = 0; i < n; ++i)
		{
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Var(vs[i + 1]),
				q.Binary(SmtExprKind::Add, q.Var(vs[i]), q.IntConst(1))
			));
		}
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(vs[0]), q.IntConst(10)));
		q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(vs[n]), q.IntConst(10 + n)));
		const SolvedFixture f = SolveAndCapture(std::move(q), 1'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_LiaFarkas_WideChain)->Arg(16)->Arg(64);

	// 5b. Hand-built LIA Farkas chain of arbitrary length (`n` = 64, 128, 256) — bypasses
	// solver `MAX_LP_VARS=96` cap to isolate checker linear-entailment scaling.
	void BM_LiaFarkas_WideChainSynthetic(benchmark::State& state)
	{
		const int             n = static_cast<int>(state.range(0));
		SmtQuery              q;
		std::vector<SmtVarId> vs;
		vs.reserve(static_cast<std::size_t>(n + 1));
		for (int i = 0; i <= n; ++i)
			vs.push_back(q.AddVar("x" + std::to_string(i), 32, true));
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(vs[0]), q.IntConst(10)));
		for (int i = 0; i < n; ++i)
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Var(vs[i + 1]),
				q.Binary(SmtExprKind::Add, q.Var(vs[i]), q.IntConst(1))
			));
		q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(vs[n]), q.IntConst(10 + n)));

		const std::vector<SmtVarId> cv = CanonicalSmtVarOrder(q);
		std::vector<std::uint32_t>  v2w(q.Vars().size(), 0u);
		for (std::uint32_t wi = 0; wi < cv.size(); ++wi)
			v2w[cv[wi]] = wi;
		const std::uint64_t vc_hash = CanonicalizeSmtQuery(q, 0, false).hash;

		DecodedSmtReply reply;
		reply.verdict            = SmtWireVerdict::Unsat;
		reply.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
		KernelFarkasCertificate fc;
		fc.vc_hash = vc_hash;
		// x_0 <= 10
		fc.base_constraints.push_back(KernelLinearConstraint{{{v2w[vs[0]], 1}}, 10});
		// x_{i+1} - x_i <= 1
		for (int i = 0; i < n; ++i)
			fc.base_constraints.push_back(
				KernelLinearConstraint{{{v2w[vs[i + 1]], 1}, {v2w[vs[i]], -1}}, 1}
			);
		// Negated goal: x_n >= 11 + n  <=>  -x_n <= -(11 + n)
		fc.base_constraints.push_back(
			KernelLinearConstraint{{{v2w[vs[n]], -1}}, -(11 + n)}
		);
		KernelProofNode leaf;
		leaf.kind = KernelProofNode::Kind::FarkasLeaf;
		for (std::uint32_t cid = 0; cid < fc.base_constraints.size(); ++cid)
			leaf.farkas.multipliers.emplace_back(cid, 1);
		fc.nodes           = {std::move(leaf)};
		fc.root            = 0;
		reply.farkas_proof = std::move(fc);

		SolvedFixture f;
		f.query          = std::move(q);
		f.canonical_vars = std::move(cv);
		f.vc_hash        = vc_hash;
		f.reply          = std::move(reply);
		f.ready          = VerifySmtProofAgainstQuery(f.query, f.canonical_vars, f.vc_hash, f.reply, f.error);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_LiaFarkas_WideChainSynthetic)->Arg(64)->Arg(128)->Arg(256);

	// 5c. Shared affine DAG `D_0 = x, D_{k+1} = D_k + D_k` (`D_d <= 0 => x <= 0`) — exposes
	// exponential `enum_affines` recomputation vs O(N) memoization!
	void BM_LiaFarkas_SharedAffineDag(benchmark::State& state)
	{
		const int      d = static_cast<int>(state.range(0));
		SmtQuery       q;
		const SmtVarId x   = q.AddSortedVar("x", q.IntSort());
		SmtExprId      dag = q.Var(x);
		for (int i = 0; i < d; ++i)
			dag = q.Binary(SmtExprKind::Add, dag, dag);
		q.AddPremise(q.Binary(SmtExprKind::Le, dag, q.IntConst(0)));
		q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(0)));

		const std::vector<SmtVarId> cv      = CanonicalSmtVarOrder(q);
		const std::uint64_t         vc_hash = CanonicalizeSmtQuery(q, 0, false).hash;
		const KernelInt128          scale   = KernelInt128{1} << d;

		DecodedSmtReply reply;
		reply.verdict            = SmtWireVerdict::Unsat;
		reply.proof_binding.kind = SmtProofBindingKind::LiaFarkas;
		KernelFarkasCertificate fc;
		fc.vc_hash = vc_hash;
		fc.base_constraints.push_back(KernelLinearConstraint{{{0u, scale}}, 0});   // 2^d * x <= 0
		fc.base_constraints.push_back(KernelLinearConstraint{{{0u, -1}}, -1});     // -x <= -1
		KernelProofNode leaf;
		leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
		leaf.farkas.multipliers = {{0u, 1}, {1u, scale}};
		fc.nodes                = {std::move(leaf)};
		fc.root                 = 0;
		reply.farkas_proof      = std::move(fc);

		SolvedFixture f;
		f.query          = std::move(q);
		f.canonical_vars = std::move(cv);
		f.vc_hash        = vc_hash;
		f.reply          = std::move(reply);
		f.ready          = VerifySmtProofAgainstQuery(f.query, f.canonical_vars, f.vc_hash, f.reply, f.error);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_LiaFarkas_SharedAffineDag)->Arg(12)->Arg(16);

	// 6. LIA Farkas: multi-ITE + Branch-and-Bound tree.
	void BM_LiaFarkas_IteAndBranchBound(benchmark::State& state)
	{
		SmtQuery       q;
		const SmtVarId a = q.AddVar("a", 32, false);
		const SmtVarId b = q.AddVar("b", 32, false);
		const SmtVarId c = q.AddVar("c", 32, false);
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.IntConst(9)));
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(b), q.Var(c)), q.IntConst(9)));
		q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(c)), q.IntConst(9)));
		const SmtExprId m_ab = q.Ite(
			q.Binary(SmtExprKind::Le, q.Var(a), q.Var(b)), q.Var(b), q.Var(a)
		);
		const SmtExprId m_abc = q.Ite(
			q.Binary(SmtExprKind::Le, m_ab, q.Var(c)), q.Var(c), m_ab
		);
		const SmtExprId sum = q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.Var(c));
		q.SetGoal(q.Binary(
			SmtExprKind::And,
			q.Binary(SmtExprKind::Le, sum, q.IntConst(13)),
			q.Binary(SmtExprKind::Le, m_abc, q.IntConst(9))
		));
		const SolvedFixture f = SolveAndCapture(std::move(q), 1'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_LiaFarkas_IteAndBranchBound);

	// 7. UF Ackermann chain (`n` UF apps -> O(n^2) Ackermann congruence premises).
	void BM_UfArray_AckermannChain(benchmark::State& state)
	{
		const int              n = static_cast<int>(state.range(0));
		SmtQuery               q;
		const SmtSortId        is = q.IntSort();
		const SmtUfDeclId      f  = q.AddUfDecl("f", {is}, is);
		std::vector<SmtVarId>  xs;
		xs.reserve(static_cast<std::size_t>(n));
		for (int i = 0; i < n; ++i)
			xs.push_back(q.AddSortedVar("x" + std::to_string(i), is));
		for (int i = 0; i + 1 < n; ++i)
			q.AddPremise(q.Binary(SmtExprKind::Eq, q.Var(xs[i]), q.Var(xs[i + 1])));
		// Touch f(x_i) in premises to force all n UF applications into Ackermannization.
		for (int i = 0; i < n; ++i)
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.UfApp(f, {q.Var(xs[i])}), q.IntConst(0)));
		q.SetGoal(q.Binary(
			SmtExprKind::Eq,
			q.UfApp(f, {q.Var(xs[0])}),
			q.UfApp(f, {q.Var(xs[n - 1])})
		));
		const SolvedFixture fix = SolveAndCapture(std::move(q), 1'000'000);
		RunFixtureBench(state, fix);
	}
	BENCHMARK(BM_UfArray_AckermannChain)->Arg(4)->Arg(8)->Arg(12);

	// 8. Array store/select + extensionality + ForallRange.
	void BM_UfArray_StoreSelectForall(benchmark::State& state)
	{
		SmtQuery        q;
		const SmtSortId is = q.IntSort();
		const SmtVarId  A  = q.AddArrayVar("A", is, is);
		const SmtVarId  i  = q.AddSortedVar("i", is);
		const SmtVarId  k  = q.AddSortedVar("k", is);
		q.AddPremise(q.ForallRange(
			i,
			q.IntConst(0),
			q.IntConst(8),
			q.Binary(SmtExprKind::Ge, q.ArraySelect(q.Var(A), q.Var(i)), q.IntConst(0))
		));
		const SmtExprId A1 = q.ArrayStore(q.Var(A), q.IntConst(2), q.IntConst(42));
		const SmtExprId A2 = q.ArrayStore(A1, q.IntConst(5), q.IntConst(99));
		q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(k), q.IntConst(0)));
		q.AddPremise(q.Binary(SmtExprKind::Lt, q.Var(k), q.IntConst(8)));
		q.SetGoal(q.Binary(SmtExprKind::Ge, q.ArraySelect(A2, q.Var(k)), q.IntConst(0)));
		const SolvedFixture f = SolveAndCapture(std::move(q), 1'000'000);
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_UfArray_StoreSelectForall);

	// 9. Direct VerifyRupCertificate: large hinted LRAT chain + deletes.
	KernelRupCertificate MakeSyntheticRupChain(std::uint32_t n_vars, bool with_hints)
	{
		KernelRupCertificate cert;
		cert.vc_hash  = 0xCAFEBABE12345678ULL;
		cert.num_vars = n_vars + 2u;
		std::uint32_t next_id = 1u;
		// Initial clauses:
		//  c1: (x1)
		//  c2..cN: (!x_i v x_{i+1})  and  (!x_i v !x_{i+1} v x_{i+1}) filler
		//  final: (!x_N)
		cert.initial_clauses.push_back(KernelRupClause{next_id++, {2u}});  // x1
		std::vector<std::uint32_t> imp_ids;
		imp_ids.reserve(n_vars);
		for (std::uint32_t v = 1u; v < n_vars; ++v)
		{
			const std::uint32_t cid = next_id++;
			// (!x_v v x_{v+1})
			cert.initial_clauses.push_back(KernelRupClause{cid, {(v << 1u) | 1u, (v + 1u) << 1u}});
			imp_ids.push_back(cid);
			// Also add an extra ternary clause (!x_v v x_{v+1} v x_N) to simulate realistic clause DB density.
			cert.initial_clauses.push_back(
				KernelRupClause{next_id++, {(v << 1u) | 1u, (v + 1u) << 1u, n_vars << 1u}}
			);
		}
		const std::uint32_t neg_last_id = next_id++;
		cert.initial_clauses.push_back(KernelRupClause{neg_last_id, {(n_vars << 1u) | 1u}});

		// Derive intermediate unit clauses x2, x3, ..., x_N (with periodic deletions of stale units)
		std::uint32_t prev_unit_id = 1u;
		for (std::uint32_t v = 2u; v <= n_vars; ++v)
		{
			KernelRupStep st;
			st.is_delete = false;
			st.clause_id = next_id++;
			st.lits      = {v << 1u};
			if (with_hints)
				st.hints = {prev_unit_id, imp_ids[v - 2u]};
			cert.steps.push_back(std::move(st));
			if (v > 2u)
			{
				KernelRupStep del;
				del.is_delete = true;
				del.clause_id = prev_unit_id;
				cert.steps.push_back(del);
			}
			prev_unit_id = next_id - 1u;
		}
		// Final empty clause
		KernelRupStep empty_st;
		empty_st.is_delete = false;
		empty_st.clause_id = next_id++;
		if (with_hints)
			empty_st.hints = {prev_unit_id, neg_last_id};
		cert.steps.push_back(std::move(empty_st));
		return cert;
	}

	void BM_RupKernel_Hinted(benchmark::State& state)
	{
		const std::uint32_t        n    = static_cast<std::uint32_t>(state.range(0));
		const KernelRupCertificate cert = MakeSyntheticRupChain(n, true);
		state.counters["clauses"]       = static_cast<double>(cert.initial_clauses.size());
		state.counters["steps"]         = static_cast<double>(cert.steps.size());
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyRupCertificateBound(cert, cert.vc_hash, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyRupCertificateBound(cert, cert.vc_hash, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_RupKernel_Hinted)->Arg(256)->Arg(2048)->Arg(8192);

	void BM_RupKernel_Unhinted(benchmark::State& state)
	{
		const std::uint32_t        n    = static_cast<std::uint32_t>(state.range(0));
		const KernelRupCertificate cert = MakeSyntheticRupChain(n, false);
		state.counters["clauses"]       = static_cast<double>(cert.initial_clauses.size());
		state.counters["steps"]         = static_cast<double>(cert.steps.size());
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyRupCertificateBound(cert, cert.vc_hash, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyRupCertificateBound(cert, cert.vc_hash, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_RupKernel_Unhinted)->Arg(64)->Arg(256)->Arg(512);

	// 10. Direct VerifyFarkasCertificate: binary IntBoundSplit tree of depth `d` (`2^d` leaves).
	KernelFarkasCertificate MakeSyntheticFarkasTree(int depth)
	{
		KernelFarkasCertificate cert;
		cert.vc_hash = 0x123456789ABCDEF0ULL;
		// Base constraints: for each level v = 0..depth-1, we have:
		//  0 <= x_v <= 1  (2 constraints: -x_v <= 0, x_v <= 1)
		// And sum of all x_v == 1/2 (contradicted on every 0/1 integer leaf!):
		//  2*(sum x_v) <= 1 and -2*(sum x_v) <= -1  -> actually let's make every leaf contradict
		//  directly with its own split constraints:
		//  Base: 2*x_0 + 2*x_1 + ... + 2*x_{d-1} <= 2k - 1? Better:
		//  Each level v splits on x_v <= 0 vs -x_v <= -1.
		//  For a balanced tree with arbitrary depth, just put base constraints:
		//    base[0]: x_0 <= 100
		//    base[1]: -x_0 <= 100
		//    base[2]: 2*z <= 1   (and -2*z <= -1 => wait z = 1/2 contradicts at every leaf after splitting z<=0 vs -z<=-1!)
		//  Even better: split dummy vars v=0..depth-2, then at depth-1 split on z<=0 vs -z<=-1!
		const std::uint32_t z = static_cast<std::uint32_t>(depth);
		cert.base_constraints.push_back(KernelLinearConstraint{{{z, 2}}, 1});   // id 0: 2z <= 1
		cert.base_constraints.push_back(KernelLinearConstraint{{{z, -2}}, -1}); // id 1: -2z <= -1
		// Add filler constraints referencing vars 0..depth-1 to simulate realistic constraint table size
		for (int v = 0; v < depth; ++v)
			cert.base_constraints.push_back(
				KernelLinearConstraint{{{static_cast<std::uint32_t>(v), 1}}, 1000}
			);
		const std::uint32_t base_cnt = static_cast<std::uint32_t>(cert.base_constraints.size());

		auto build = [&](auto&& self, int lvl) -> std::uint32_t
		{
			if (lvl == depth - 1)
			{
				// Split on z <= 0 (adds active[base_cnt + lvl]: z <= 0) vs -z <= -1 (adds -z <= -1).
				// Left leaf: (-2z <= -1) + 2*(z <= 0) => 0 <= -1!
				// Right leaf: (2z <= 1) + 2*(-z <= -1) => 0 <= -1!
				const std::uint32_t split_cid = base_cnt + static_cast<std::uint32_t>(lvl);
				KernelProofNode     lleaf;
				lleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				lleaf.farkas.multipliers = {{1u, 1}, {split_cid, 2}};
				const std::uint32_t lid  = static_cast<std::uint32_t>(cert.nodes.size());
				cert.nodes.push_back(std::move(lleaf));

				KernelProofNode rleaf;
				rleaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				rleaf.farkas.multipliers = {{0u, 1}, {split_cid, 2}};
				const std::uint32_t rid  = static_cast<std::uint32_t>(cert.nodes.size());
				cert.nodes.push_back(std::move(rleaf));

				KernelProofNode sp;
				sp.kind        = KernelProofNode::Kind::IntBoundSplit;
				sp.split_var   = z;
				sp.split_floor = 0;
				sp.left_child  = lid;
				sp.right_child = rid;
				const std::uint32_t sid = static_cast<std::uint32_t>(cert.nodes.size());
				cert.nodes.push_back(std::move(sp));
				return sid;
			}
			const std::uint32_t lid = self(self, lvl + 1);
			const std::uint32_t rid = self(self, lvl + 1);
			KernelProofNode     sp;
			sp.kind        = KernelProofNode::Kind::IntBoundSplit;
			sp.split_var   = static_cast<std::uint32_t>(lvl);
			sp.split_floor = 0;
			sp.left_child  = lid;
			sp.right_child = rid;
			const std::uint32_t sid = static_cast<std::uint32_t>(cert.nodes.size());
			cert.nodes.push_back(std::move(sp));
			return sid;
		};
		cert.root = build(build, 0);
		return cert;
	}

	void BM_FarkasKernel_Tree(benchmark::State& state)
	{
		const int                     depth = static_cast<int>(state.range(0));
		const KernelFarkasCertificate cert  = MakeSyntheticFarkasTree(depth);
		state.counters["nodes"]             = static_cast<double>(cert.nodes.size());
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_FarkasKernel_Tree)->Arg(4)->Arg(8)->Arg(10);

	// 11. SmallDomainCheck kernel benchmark: 2-variable 4096-point box + wide constraints.
	void BM_SmallDomain_Kernel(benchmark::State& state)
	{
		const int               n_terms = static_cast<int>(state.range(0));
		KernelFarkasCertificate cert;
		cert.vc_hash = 0x55AA55AA12345678ULL;
		// 0 <= x <= 63, 0 <= y <= 63 (64*64 = 4096 points), plus impossible constraint 2x + 2y == 1!
		cert.base_constraints.push_back(KernelLinearConstraint{{{0u, -1}}, 0});
		cert.base_constraints.push_back(KernelLinearConstraint{{{0u, 1}}, 63});
		cert.base_constraints.push_back(KernelLinearConstraint{{{1u, -1}}, 0});
		cert.base_constraints.push_back(KernelLinearConstraint{{{1u, 1}}, 63});
		// Include a constraint with many repeated/cancelling terms to benchmark ComputeConstraintNetTerms.
		KernelLinearConstraint c_even_lo;
		c_even_lo.rhs = 1;
		for (int t = 0; t < n_terms; ++t)
		{
			c_even_lo.terms.emplace_back(static_cast<std::uint32_t>(t + 2), 1);
			c_even_lo.terms.emplace_back(static_cast<std::uint32_t>(t + 2), -1);
		}
		c_even_lo.terms.emplace_back(0u, 2);
		c_even_lo.terms.emplace_back(1u, 2);
		cert.base_constraints.push_back(std::move(c_even_lo));
		cert.base_constraints.push_back(KernelLinearConstraint{{{0u, -2}, {1u, -2}}, -1});

		KernelProofNode sd;
		sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
		sd.small_domain_boxes = {{0u, KernelInterval{0, 63}}, {1u, KernelInterval{0, 63}}};
		cert.nodes            = {std::move(sd)};
		cert.root             = 0;

		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_SmallDomain_Kernel)->Arg(16)->Arg(512);

	// 12. Shuffled BV AIG CNF benchmark: measures non-consecutive Tseitin triple parser path.
	void BM_BvAig_ShuffledCnf(benchmark::State& state)
	{
		const std::uint32_t w = static_cast<std::uint32_t>(state.range(0));
		SmtQuery            q;
		const SmtVarId      x = q.AddBvVar("x", w);
		const SmtVarId      y = q.AddBvVar("y", w);
		q.SetGoal(q.Binary(
			SmtExprKind::Eq,
			q.Binary(SmtExprKind::BvSub, q.Binary(SmtExprKind::BvAdd, q.Var(x), q.Var(y)), q.Var(y)),
			q.Var(x)
		));
		SolvedFixture f = SolveAndCapture(std::move(q), 2'000'000);
		if (f.ready && f.reply.rup_proof.has_value())
		{
			// Deterministically permute initial clauses to exercise the general non-consecutive AIG parser.
			auto&        cls = f.reply.rup_proof->initial_clauses;
			std::uint64_t rng = 0xA1B2C3D4E5F60718ULL;
			for (std::size_t i = cls.size(); i > 1u; --i)
			{
				rng ^= rng << 13;
				rng ^= rng >> 7;
				rng ^= rng << 17;
				std::swap(cls[i - 1u], cls[rng % i]);
			}
		}
		RunFixtureBench(state, f);
	}
	BENCHMARK(BM_BvAig_ShuffledCnf)->Arg(32)->Arg(64);

	// 13. Sparse Farkas cancellation kernel benchmark (var IDs >= 65536 — Audit F08).
	void BM_SparseFarkas_Kernel(benchmark::State& state)
	{
		const std::uint32_t     n = static_cast<std::uint32_t>(state.range(0));
		KernelFarkasCertificate cert;
		cert.vc_hash = 0x5152535455565758ULL;
		KernelLinearConstraint row;
		row.rhs = -1;
		row.terms.reserve(static_cast<std::size_t>(n) * 2u);
		for (std::uint32_t i = 0; i < n; ++i)
		{
			row.terms.emplace_back(65536u + i, 1);
			row.terms.emplace_back(65536u + i, -1);
		}
		cert.base_constraints.push_back(std::move(row));
		KernelProofNode lf;
		lf.kind               = KernelProofNode::Kind::FarkasLeaf;
		lf.farkas.multipliers = {{0u, 1}};
		cert.nodes            = {std::move(lf)};
		cert.root             = 0;
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyFarkasCertificateBound(cert, cert.vc_hash, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_SparseFarkas_Kernel)->Arg(2000)->Arg(8000);

	// 14. BV division-cache scaling benchmark (n distinct BV16 divisions — Audit F13).
	void BM_BvDivCache_Distinct(benchmark::State& state)
	{
		const unsigned n = static_cast<unsigned>(state.range(0));
		SmtQuery       q;
		const SmtExprId d = q.BvConst(16, 2);
		for (unsigned i = 0; i < n; ++i)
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
		std::string err;
		for (auto _: state)
		{
			err.clear();
			bool ok = VerifyBvRupProofAgainstQuery(q, {}, h, rc, b, err);
			benchmark::DoNotOptimize(ok);
			if (!ok)
			{
				state.SkipWithError(err.c_str());
				return;
			}
		}
		RecordHeapProbe(state, [&] {
			std::string perr;
			bool        ok = VerifyBvRupProofAgainstQuery(q, {}, h, rc, b, perr);
			benchmark::DoNotOptimize(ok);
		});
	}
	BENCHMARK(BM_BvDivCache_Distinct)->Arg(512)->Arg(2048);
}  // namespace
