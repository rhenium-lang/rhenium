#include "SmtProofChecker.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint32_t kEmptySlot = 0xFFFFFFFFu;
		constexpr SmtInt128     kI128Max   = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
		constexpr SmtInt128     kI128Min   = -kI128Max - 1;

		inline std::uint64_t SplitMix64(std::uint64_t x) noexcept
		{
			x += 0x9e3779b97f4a7c15ULL;
			x = (x ^ (x >> 30u)) * 0xbf58476d1ce4e5b9ULL;
			x = (x ^ (x >> 27u)) * 0x94d049bb133111ebULL;
			return x ^ (x >> 31u);
		}

		inline std::uint32_t Mix32(std::uint32_t x) noexcept
		{
			x ^= x >> 16u;
			x *= 0x7feb352du;
			x ^= x >> 15u;
			x *= 0x846ca68bu;
			x ^= x >> 16u;
			return x;
		}

		inline std::size_t NextPow2(std::size_t n) noexcept
		{
			std::size_t p = 16u;
			while (p < n)
				p <<= 1u;
			return p;
		}

		// Compact flat open-addressed hash set of uint32_t (zero per-element heap allocations!).
		class FlatU32Set
		{
		public:
			explicit FlatU32Set(std::size_t expected = 32u)
			{
				const std::size_t cap = NextPow2(expected * 2u + 16u);
				m_slots.assign(cap, kEmptySlot);
				m_mask = cap - 1u;
			}

			void Insert(std::uint32_t v)
			{
				if (v == kEmptySlot)
				{
					m_has_sentinel = true;
					return;
				}
				if ((m_size + 1u) * 10u >= m_slots.size() * 7u)
					Rehash(m_slots.size() * 2u);
				std::size_t h = Mix32(v) & m_mask;
				for (;;)
				{
					const std::uint32_t cur = m_slots[h];
					if (cur == v)
						return;
					if (cur == kEmptySlot)
					{
						m_slots[h] = v;
						++m_size;
						return;
					}
					h = (h + 1u) & m_mask;
				}
			}

			bool Contains(std::uint32_t v) const noexcept
			{
				if (v == kEmptySlot)
					return m_has_sentinel;
				std::size_t h = Mix32(v) & m_mask;
				for (;;)
				{
					const std::uint32_t cur = m_slots[h];
					if (cur == v)
						return true;
					if (cur == kEmptySlot)
						return false;
					h = (h + 1u) & m_mask;
				}
			}

		private:
			void Rehash(std::size_t new_cap)
			{
				std::vector<std::uint32_t> next(new_cap, kEmptySlot);
				const std::size_t          mask = new_cap - 1u;
				for (std::uint32_t cur: m_slots)
				{
					if (cur == kEmptySlot)
						continue;
					std::size_t h = Mix32(cur) & mask;
					while (next[h] != kEmptySlot)
						h = (h + 1u) & mask;
					next[h] = cur;
				}
				m_slots.swap(next);
				m_mask = mask;
			}

			std::vector<std::uint32_t> m_slots;
			std::size_t                m_mask         = 0u;
			std::size_t                m_size         = 0u;
			bool                       m_has_sentinel = false;
		};

		inline SmtUInt128 BvMask(std::uint32_t w) noexcept
		{
			if (w == 0u)
				return 0u;
			if (w >= 128u)
				return ~SmtUInt128{0};
			return (SmtUInt128{1} << w) - 1u;
		}

		inline bool VarHasBoundedMin(const SmtVarDecl& decl) noexcept
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return true;
			return decl.bit_width > 0u && decl.bit_width <= 127u;
		}

		inline bool VarHasBoundedMax(const SmtVarDecl& decl) noexcept
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return decl.bit_width > 0u && decl.bit_width <= 126u;
			return decl.bit_width > 0u && decl.bit_width <= 127u;
		}

		inline SmtInt128 VarMinValue(const SmtVarDecl& decl) noexcept
		{
			if (decl.is_bool || !decl.is_signed)
				return 0;
			if (decl.bit_width == 0u || decl.bit_width > 127u)
				return kI128Min;
			return -(SmtInt128{1} << (decl.bit_width - 1u));
		}

		inline SmtInt128 VarMaxValue(const SmtVarDecl& decl) noexcept
		{
			if (decl.is_bool)
				return 1;
			if (!decl.is_signed)
			{
				if (decl.bit_width == 0u || decl.bit_width >= 127u)
					return kI128Max;
				return (SmtInt128{1} << decl.bit_width) - 1;
			}
			if (decl.bit_width == 0u || decl.bit_width > 127u)
				return kI128Max;
			return (SmtInt128{1} << (decl.bit_width - 1u)) - 1;
		}

		inline bool CheckedAdd128(SmtInt128 a, SmtInt128 b, SmtInt128& out) noexcept
		{
			return !__builtin_add_overflow(a, b, &out);
		}

		inline bool CheckedSub128(SmtInt128 a, SmtInt128 b, SmtInt128& out) noexcept
		{
			return !__builtin_sub_overflow(a, b, &out);
		}

		inline bool CheckedNeg128(SmtInt128 a, SmtInt128& out) noexcept
		{
			if (__builtin_expect(a == kI128Min, 0))
				return false;
			out = -a;
			return true;
		}

		inline bool CheckedMul128(SmtInt128 a, SmtInt128 b, SmtInt128& out) noexcept
		{
			const auto a64 = static_cast<std::int64_t>(a);
			const auto b64 = static_cast<std::int64_t>(b);
			if (__builtin_expect(
					static_cast<SmtInt128>(a64) == a && static_cast<SmtInt128>(b64) == b, 1
				))
			{
				out = static_cast<SmtInt128>(a64) * static_cast<SmtInt128>(b64);
				return true;
			}
			if (a == 0 || b == 0)
			{
				out = 0;
				return true;
			}
			const bool       neg = (a < 0) != (b < 0);
			const SmtUInt128 ua  = a < 0 ? (SmtUInt128{0} - static_cast<SmtUInt128>(a))
			                             : static_cast<SmtUInt128>(a);
			const SmtUInt128 ub  = b < 0 ? (SmtUInt128{0} - static_cast<SmtUInt128>(b))
			                             : static_cast<SmtUInt128>(b);
			const SmtUInt128 lim =
				neg ? (SmtUInt128{1} << 127u) : static_cast<SmtUInt128>(kI128Max);
			if (ua > lim / ub)
				return false;
			const SmtUInt128 prod = ua * ub;
			out = neg ? (prod == (SmtUInt128{1} << 127u) ? kI128Min : -static_cast<SmtInt128>(prod))
			          : static_cast<SmtInt128>(prod);
			return true;
		}

		inline SmtInt128 FloorDivPos128(SmtInt128 num, SmtInt128 den) noexcept
		{
			SmtInt128 q = num / den;
			SmtInt128 r = num % den;
			if (r < 0)
				--q;
			return q;
		}

		inline SmtInt128 CeilDivPos128(SmtInt128 num, SmtInt128 den) noexcept
		{
			SmtInt128 q = num / den;
			SmtInt128 r = num % den;
			if (r > 0)
				++q;
			return q;
		}

		inline SmtSortKind NodeSortKind(const SmtQuery& q, SmtExprId id) noexcept
		{
			const SmtSortId sid = q.ExprSort(id);
			if (sid < q.Sorts().size())
				return q.Sorts()[sid].kind;
			return SmtSortKind::Int;
		}

		inline std::uint32_t NodeBvWidth(const SmtQuery& q, SmtExprId id) noexcept
		{
			const SmtSortId sid = q.ExprSort(id);
			if (sid < q.Sorts().size() && q.Sorts()[sid].kind == SmtSortKind::BitVec)
				return q.Sorts()[sid].param0;
			return q.Exprs()[id].bit_width;
		}

		inline SmtSortKind VarSortKind(const SmtQuery& q, SmtVarId vid) noexcept
		{
			const SmtVarDecl& d = q.Vars()[vid];
			if (d.sort < q.Sorts().size())
				return q.Sorts()[d.sort].kind;
			return d.is_bool ? SmtSortKind::Bool : SmtSortKind::Int;
		}

		inline std::uint32_t VarBvWidth(const SmtQuery& q, SmtVarId vid) noexcept
		{
			const SmtVarDecl& d = q.Vars()[vid];
			if (d.sort < q.Sorts().size() && q.Sorts()[d.sort].kind == SmtSortKind::BitVec)
				return q.Sorts()[d.sort].param0;
			return d.bit_width;
		}

		// Direct in-memory canonicalization matching `EncodeSmtQueryWire` + `DecodeSmtQueryWire`
		// 1-for-1 (exact reachable topological ordering, exact canonical variable numbering, exact
		// sort/arity/bounds validation, iterative stack-safe traversal) without wire round-trip or
		// temporary variable-name allocations.
		bool CanonicalizeQueryDirect(
			const SmtQuery&              orig,
			const std::vector<SmtVarId>& expected_canonical_vars,
			SmtQuery&                    out_canon,
			std::vector<SmtVarId>&       out_vars,
			std::string&                 err
		)
		{
			out_canon = SmtQuery{};
			out_vars.clear();

			const std::size_t n_exprs = orig.Exprs().size();
			const std::size_t n_vars  = orig.Vars().size();
			const std::size_t n_sorts = orig.Sorts().size();
			const std::size_t n_ufs   = orig.UfDecls().size();
			const std::size_t n_prems = orig.Premises().size();

			if (orig.Goal() == kInvalidSmtExpr || orig.Goal() >= n_exprs)
			{
				err = "SMT query has invalid goal expression";
				return false;
			}
			if (n_sorts > 4096u || n_vars > 16384u || n_ufs > 2048u || n_prems > 16384u)
			{
				err = "SMT query section counts out of bounds";
				return false;
			}

			out_vars = CanonicalSmtVarOrder(orig);
			if (!expected_canonical_vars.empty() && expected_canonical_vars != out_vars)
			{
				err = "SMT proof checker: caller canonical_vars does not match canonical variable order";
				return false;
			}

			std::vector<std::uint32_t> var_to_wire(n_vars, kInvalidSmtVar);
			for (std::size_t wi = 0; wi < out_vars.size(); ++wi)
				var_to_wire[out_vars[wi]] = static_cast<std::uint32_t>(wi);

			// Iterative topological DFS matching `EncodeSmtQueryWire` exactly.
			std::vector<std::uint8_t>  visit_state(n_exprs, 0u);
			std::vector<std::uint32_t> expr_to_wire(n_exprs, kInvalidSmtExpr);
			std::vector<SmtExprId>     topo_exprs;
			topo_exprs.reserve(std::min<std::size_t>(n_exprs, 65536u));

			struct TopoFrame
			{
				SmtExprId id;
				bool      post;
			};
			std::vector<TopoFrame> stk;
			auto topo_visit = [&](SmtExprId root) -> bool
			{
				if (root >= n_exprs)
				{
					err = "SMT query references out-of-range expression";
					return false;
				}
				if (visit_state[root] == 2u)
					return true;
				stk.push_back({root, false});
				while (!stk.empty())
				{
					const TopoFrame fr = stk.back();
					stk.pop_back();
					if (fr.post)
					{
						visit_state[fr.id]  = 2u;
						expr_to_wire[fr.id] = static_cast<std::uint32_t>(topo_exprs.size());
						topo_exprs.push_back(fr.id);
						if (topo_exprs.size() > 65536u)
						{
							err = "SMT query reachable DAG node count exceeds limit (65536)";
							return false;
						}
						continue;
					}
					if (fr.id >= n_exprs)
					{
						err = "SMT query references out-of-range expression";
						return false;
					}
					if (visit_state[fr.id] == 2u)
						continue;
					if (visit_state[fr.id] == 1u)
					{
						err = "SMT query expression DAG contains a cycle";
						return false;
					}
					visit_state[fr.id] = 1u;
					stk.push_back({fr.id, true});
					const SmtExpr& e = orig.Exprs()[fr.id];
					for (std::size_t i = e.args.size(); i > 0u; --i)
					{
						const SmtExprId arg = e.args[i - 1u];
						if (arg >= n_exprs)
						{
							err = "SMT query references out-of-range expression";
							return false;
						}
						if (visit_state[arg] == 1u)
						{
							err = "SMT query expression DAG contains a cycle";
							return false;
						}
						if (visit_state[arg] == 0u)
							stk.push_back({arg, false});
					}
					auto push_c = [&](SmtExprId cid) -> bool
					{
						if (cid == kInvalidSmtExpr)
							return true;
						if (cid >= n_exprs)
						{
							err = "SMT query references out-of-range expression";
							return false;
						}
						if (visit_state[cid] == 1u)
						{
							err = "SMT query expression DAG contains a cycle";
							return false;
						}
						if (visit_state[cid] == 0u)
							stk.push_back({cid, false});
						return true;
					};
					if (!push_c(e.c) || !push_c(e.b) || !push_c(e.a))
						return false;
				}
				return true;
			};

			for (SmtExprId p: orig.Premises())
				if (!topo_visit(p))
					return false;
			if (!topo_visit(orig.Goal()))
				return false;
			if (topo_exprs.empty())
			{
				err = "SMT query has no reachable expressions";
				return false;
			}

			// Validate sorts (non-array first, then array) & build sort map into `out_canon`
			// matching `EncodeSmtQueryWire` + `DecodeSmtQueryWire` 1-for-1 (including implicit
			// default Bool/Int sorts and aggregate sort count <= 4096 — fixes F05 Cases A & D!).
			std::vector<SmtSort> eff_sorts = orig.Sorts();
			auto intern_eff = [&](SmtSort s) -> std::uint32_t
			{
				for (std::size_t i = 0; i < eff_sorts.size(); ++i)
					if (eff_sorts[i] == s)
						return static_cast<std::uint32_t>(i);
				eff_sorts.push_back(s);
				return static_cast<std::uint32_t>(eff_sorts.size() - 1u);
			};
			intern_eff(SmtSort{SmtSortKind::Bool, 0, 0});
			intern_eff(SmtSort{SmtSortKind::Int, 0, 0});
			for (SmtExprId orig_id: topo_exprs)
			{
				const SmtExpr& e = orig.Exprs()[orig_id];
				if (e.kind == SmtExprKind::BvConst)
				{
					if (e.bit_width == 0u || e.bit_width > 128u)
					{
						err = "BvConst bit_width out of range [1, 128]";
						return false;
					}
					intern_eff(SmtSort{SmtSortKind::BitVec, e.bit_width, 0});
				}
			}
			const std::size_t n_eff_sorts = eff_sorts.size();
			if (n_eff_sorts > 4096u)
			{
				err = "SMT query effective sort count exceeds wire limit (4096)";
				return false;
			}
			std::vector<SmtSortId> sort_map(n_eff_sorts, kInvalidSmtSort);
			for (std::size_t i = 0; i < n_eff_sorts; ++i)
			{
				const SmtSort& s = eff_sorts[i];
				if (s.kind == SmtSortKind::Bool)
					sort_map[i] = out_canon.BoolSort();
				else if (s.kind == SmtSortKind::Int)
					sort_map[i] = out_canon.IntSort();
				else if (s.kind == SmtSortKind::BitVec)
				{
					if (s.param0 == 0u || s.param0 > 128u)
					{
						err = "SMT BitVec sort width out of range [1, 128]";
						return false;
					}
					sort_map[i] = out_canon.BitVecSort(s.param0);
				}
				else if (s.kind == SmtSortKind::Uninterpreted)
					sort_map[i] = out_canon.UninterpretedSort(s.param0);
			}
			for (std::size_t i = 0; i < n_eff_sorts; ++i)
			{
				const SmtSort& s = eff_sorts[i];
				if (s.kind != SmtSortKind::Array)
					continue;
				if (s.param0 >= n_sorts || s.param1 >= n_sorts
				    || sort_map[s.param0] == kInvalidSmtSort
				    || sort_map[s.param1] == kInvalidSmtSort)
				{
					err = "SMT Array sort references invalid or nested sort";
					return false;
				}
				sort_map[i] = out_canon.ArraySort(sort_map[s.param0], sort_map[s.param1]);
			}

			// Reconstruct variables in exact canonical wire order `0 .. n_vars - 1`.
			for (std::size_t wi = 0; wi < out_vars.size(); ++wi)
			{
				const SmtVarDecl& d = orig.Vars()[out_vars[wi]];
				if (d.sort >= n_sorts || sort_map[d.sort] == kInvalidSmtSort)
				{
					err = "SMT variable has invalid sort ID";
					return false;
				}
				const SmtSort& os = orig.Sorts()[d.sort];
				if (os.kind == SmtSortKind::Bool)
					out_canon.AddVar("", 1u, false, true);
				else if (os.kind == SmtSortKind::Int)
				{
					if (d.bit_width == 0u && !d.is_signed)
					{
						err = "SMT Int variable has invalid unsigned width-0 metadata";
						return false;
					}
					out_canon.AddVar("", d.bit_width, d.is_signed, false);
				}
				else if (os.kind == SmtSortKind::BitVec)
				{
					if (d.bit_width != os.param0)
					{
						err = "SMT BitVec var bit_width disagrees with sort width";
						return false;
					}
					out_canon.AddBvVar("", os.param0);
				}
				else if (os.kind == SmtSortKind::Array)
					out_canon.AddArrayVar("", sort_map[os.param0], sort_map[os.param1]);
				else
					out_canon.AddSortedVar("", sort_map[d.sort]);
			}

			// Track wire-equivalent aggregate arg_pool count (<= 262144 — fixes F05 Case B!).
			std::size_t total_arg_pool = 0u;

			// Reconstruct UF declarations.
			for (const SmtUfDecl& ufd: orig.UfDecls())
			{
				if (ufd.result_sort >= n_sorts || sort_map[ufd.result_sort] == kInvalidSmtSort
				    || ufd.param_sorts.size() > 32u)
				{
					err = "SMT UF declaration has invalid sort or arity";
					return false;
				}
				total_arg_pool += ufd.param_sorts.size();
				if (total_arg_pool > 262144u)
				{
					err = "SMT query aggregate argument pool exceeds wire limit (262144)";
					return false;
				}
				std::vector<SmtSortId> ps;
				ps.reserve(ufd.param_sorts.size());
				for (SmtSortId p: ufd.param_sorts)
				{
					if (p >= n_sorts || sort_map[p] == kInvalidSmtSort)
					{
						err = "SMT UF declaration parameter sort out of range";
						return false;
					}
					ps.push_back(sort_map[p]);
				}
				out_canon.AddUfDecl("", std::move(ps), sort_map[ufd.result_sort]);
			}

			auto sort_kind_of = [&](SmtSortId sid) -> SmtSortKind
			{
				return out_canon.Sorts()[sid].kind;
			};
			auto bv_w_of = [&](SmtSortId sid) -> std::uint32_t
			{
				return out_canon.Sorts()[sid].kind == SmtSortKind::BitVec
				         ? out_canon.Sorts()[sid].param0
				         : 0u;
			};

			// Reconstruct reachable DAG nodes in strict topological order (1-to-1 with wire IDs).
			for (std::uint32_t i = 0; i < topo_exprs.size(); ++i)
			{
				const SmtExpr& e = orig.Exprs()[topo_exprs[i]];
				// Count exact wire arg_pool footprint matching `EncodeSmtQueryWire` (F05 Case B).
				std::size_t node_args = 0u;
				if (e.kind == SmtExprKind::UfApp)
					node_args = e.args.size();
				else if (e.kind == SmtExprKind::ForallRange)
					node_args = 3u;
				else if (e.kind == SmtExprKind::BvExtract || e.kind == SmtExprKind::BvZExt
				         || e.kind == SmtExprKind::BvSExt || e.kind == SmtExprKind::BvTrunc
				         || e.kind == SmtExprKind::IntToBv)
					node_args = 1u;
				else if (e.kind != SmtExprKind::Var && e.kind != SmtExprKind::BoolConst
				         && e.kind != SmtExprKind::IntConst && e.kind != SmtExprKind::BvConst)
				{
					if (e.a != kInvalidSmtExpr)
						++node_args;
					if (e.b != kInvalidSmtExpr)
						++node_args;
					if (e.c != kInvalidSmtExpr)
						++node_args;
				}
				total_arg_pool += node_args;
				if (total_arg_pool > 262144u)
				{
					err = "SMT query aggregate argument pool exceeds wire limit (262144)";
					return false;
				}
				SmtSortId      expected_sort = kInvalidSmtSort;
				if (e.kind == SmtExprKind::BoolConst)
					expected_sort = out_canon.BoolSort();
				else if (e.kind == SmtExprKind::IntConst)
					expected_sort = out_canon.IntSort();
				else if (e.kind == SmtExprKind::BvConst)
				{
					if (e.bit_width == 0u || e.bit_width > 128u)
					{
						err = "BvConst bit_width out of range [1, 128]";
						return false;
					}
					expected_sort = out_canon.BitVecSort(e.bit_width);
				}
				else
				{
					if (e.sort >= n_sorts || sort_map[e.sort] == kInvalidSmtSort)
					{
						err = "SMT expression node has invalid sort ID";
						return false;
					}
					expected_sort = sort_map[e.sort];
				}

				auto map_child = [&](SmtExprId c) -> SmtExprId
				{
					return expr_to_wire[c];
				};
				SmtExprId eid = kInvalidSmtExpr;
				switch (e.kind)
				{
					case SmtExprKind::Var:
						if (e.var >= n_vars)
						{
							err = "SMT Var references invalid variable ID";
							return false;
						}
						eid = out_canon.Var(var_to_wire[e.var]);
						break;
					case SmtExprKind::BoolConst:
						eid = out_canon.BoolConst(e.bool_val);
						break;
					case SmtExprKind::IntConst:
						eid = out_canon.IntConst(e.int_value);
						break;
					case SmtExprKind::BvConst:
						eid = out_canon.BvConst(e.bit_width, e.bv_value & BvMask(e.bit_width));
						break;
					case SmtExprKind::Not:
						if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr || e.c != kInvalidSmtExpr
						    || sort_kind_of(out_canon.ExprSort(map_child(e.a))) != SmtSortKind::Bool)
							return false;
						eid = out_canon.Unary(e.kind, map_child(e.a));
						break;
					case SmtExprKind::Neg:
						if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr || e.c != kInvalidSmtExpr
						    || sort_kind_of(out_canon.ExprSort(map_child(e.a))) != SmtSortKind::Int)
							return false;
						eid = out_canon.Unary(e.kind, map_child(e.a));
						break;
					case SmtExprKind::BvNeg:
					case SmtExprKind::BvNot:
					case SmtExprKind::BvToUInt:
					case SmtExprKind::BvToSInt:
					case SmtExprKind::BvPopcount:
					case SmtExprKind::BvBswap:
					case SmtExprKind::BvCtlz:
					case SmtExprKind::BvCttz:
						{
							if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::BitVec)
								return false;
							if (e.kind == SmtExprKind::BvBswap && (bv_w_of(sa) % 8u) != 0u)
								return false;
							eid = out_canon.Unary(e.kind, ma);
							break;
						}
					case SmtExprKind::BvZExt:
					case SmtExprKind::BvSExt:
					case SmtExprKind::BvTrunc:
						{
							if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr || e.bit_width == 0u || e.bit_width > 128u)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::BitVec)
								return false;
							const std::uint32_t sw = bv_w_of(sa);
							if ((e.kind == SmtExprKind::BvZExt || e.kind == SmtExprKind::BvSExt)
							    && e.bit_width < sw)
								return false;
							if (e.kind == SmtExprKind::BvTrunc && e.bit_width > sw)
								return false;
							eid = out_canon.BvResize(e.kind, ma, e.bit_width);
							break;
						}
					case SmtExprKind::IntToBv:
						{
							if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr || e.bit_width == 0u || e.bit_width > 128u)
								return false;
							const SmtExprId ma = map_child(e.a);
							if (sort_kind_of(out_canon.ExprSort(ma)) != SmtSortKind::Int)
								return false;
							eid = out_canon.IntToBv(ma, e.bit_width);
							break;
						}
					case SmtExprKind::BvExtract:
						{
							if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::BitVec)
								return false;
							const std::uint32_t sw = bv_w_of(sa);
							if (e.lo > e.hi || e.hi >= sw)
								return false;
							eid = out_canon.BvExtract(ma, e.hi, e.lo);
							break;
						}
					case SmtExprKind::Ite:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c == kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							const SmtExprId mc = map_child(e.c);
							if (sort_kind_of(out_canon.ExprSort(ma)) != SmtSortKind::Bool
							    || out_canon.ExprSort(mb) != out_canon.ExprSort(mc))
								return false;
							eid = out_canon.Ite(ma, mb, mc);
							break;
						}
					case SmtExprKind::ArraySelect:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::Array
							    || out_canon.ExprSort(mb) != out_canon.Sorts()[sa].param0)
								return false;
							eid = out_canon.ArraySelect(ma, mb);
							break;
						}
					case SmtExprKind::ArrayStore:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c == kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							const SmtExprId mc = map_child(e.c);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::Array
							    || out_canon.ExprSort(mb) != out_canon.Sorts()[sa].param0
							    || out_canon.ExprSort(mc) != out_canon.Sorts()[sa].param1)
								return false;
							eid = out_canon.ArrayStore(ma, mb, mc);
							break;
						}
					case SmtExprKind::ArrayConst:
						{
							if (e.a == kInvalidSmtExpr || e.b != kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr
							    || orig.Sorts()[e.sort].kind != SmtSortKind::Array)
								return false;
							const SmtExprId ma  = map_child(e.a);
							const SmtSort&  oas = orig.Sorts()[e.sort];
							if (out_canon.ExprSort(ma) != sort_map[oas.param1])
								return false;
							eid = out_canon.ArrayConst(
								sort_map[oas.param0], sort_map[oas.param1], ma
							);
							break;
						}
					case SmtExprKind::UfApp:
						{
							if (e.uf_decl >= n_ufs)
								return false;
							const SmtUfDecl& ud = out_canon.UfDecls()[e.uf_decl];
							if (e.args.size() != ud.param_sorts.size())
								return false;
							std::vector<SmtExprId> uargs;
							uargs.reserve(e.args.size());
							for (std::size_t k = 0; k < e.args.size(); ++k)
							{
								const SmtExprId mk = map_child(e.args[k]);
								if (out_canon.ExprSort(mk) != ud.param_sorts[k])
									return false;
								uargs.push_back(mk);
							}
							eid = out_canon.UfApp(e.uf_decl, std::move(uargs));
							break;
						}
					case SmtExprKind::ForallRange:
						{
							if (e.var >= n_vars || e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c == kInvalidSmtExpr)
								return false;
							const std::uint32_t wv = var_to_wire[e.var];
							const SmtExprId     ma = map_child(e.a);
							const SmtExprId     mb = map_child(e.b);
							const SmtExprId     mc = map_child(e.c);
							if (sort_kind_of(out_canon.Vars()[wv].sort) != SmtSortKind::Int
							    || sort_kind_of(out_canon.ExprSort(ma)) != SmtSortKind::Int
							    || sort_kind_of(out_canon.ExprSort(mb)) != SmtSortKind::Int
							    || sort_kind_of(out_canon.ExprSort(mc)) != SmtSortKind::Bool)
								return false;
							eid = out_canon.ForallRange(wv, ma, mb, mc);
							break;
						}
					case SmtExprKind::And:
					case SmtExprKind::Or:
					case SmtExprKind::Xor:
					case SmtExprKind::Implies:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							if (sort_kind_of(out_canon.ExprSort(ma)) != SmtSortKind::Bool
							    || sort_kind_of(out_canon.ExprSort(mb)) != SmtSortKind::Bool)
								return false;
							eid = out_canon.Binary(e.kind, ma, mb);
							break;
						}
					case SmtExprKind::Eq:
					case SmtExprKind::Ne:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							if (out_canon.ExprSort(ma) != out_canon.ExprSort(mb))
								return false;
							eid = out_canon.Binary(e.kind, ma, mb);
							break;
						}
					case SmtExprKind::Add:
					case SmtExprKind::Sub:
					case SmtExprKind::Mul:
					case SmtExprKind::Div:
					case SmtExprKind::Mod:
					case SmtExprKind::DivEuclid:
					case SmtExprKind::ModEuclid:
					case SmtExprKind::BitAnd:
					case SmtExprKind::BitOr:
					case SmtExprKind::BitXor:
					case SmtExprKind::Shl:
					case SmtExprKind::Shr:
					case SmtExprKind::Lt:
					case SmtExprKind::Le:
					case SmtExprKind::Gt:
					case SmtExprKind::Ge:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							if (sort_kind_of(out_canon.ExprSort(ma)) != SmtSortKind::Int
							    || sort_kind_of(out_canon.ExprSort(mb)) != SmtSortKind::Int)
								return false;
							eid = out_canon.Binary(e.kind, ma, mb);
							break;
						}
					case SmtExprKind::BvConcat:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							const SmtSortId sa = out_canon.ExprSort(ma);
							const SmtSortId sb = out_canon.ExprSort(mb);
							if (sort_kind_of(sa) != SmtSortKind::BitVec
							    || sort_kind_of(sb) != SmtSortKind::BitVec
							    || bv_w_of(sa) + bv_w_of(sb) > 128u)
								return false;
							eid = out_canon.Binary(e.kind, ma, mb);
							break;
						}
					case SmtExprKind::BvAdd:
					case SmtExprKind::BvSub:
					case SmtExprKind::BvMul:
					case SmtExprKind::BvUDiv:
					case SmtExprKind::BvURem:
					case SmtExprKind::BvSDiv:
					case SmtExprKind::BvSRem:
					case SmtExprKind::BvAnd:
					case SmtExprKind::BvOr:
					case SmtExprKind::BvXor:
					case SmtExprKind::BvShl:
					case SmtExprKind::BvLShr:
					case SmtExprKind::BvAShr:
					case SmtExprKind::BvULt:
					case SmtExprKind::BvULe:
					case SmtExprKind::BvSLt:
					case SmtExprKind::BvSLe:
					case SmtExprKind::BvUAddOvf:
					case SmtExprKind::BvSAddOvf:
					case SmtExprKind::BvUSubOvf:
					case SmtExprKind::BvSSubOvf:
					case SmtExprKind::BvUMulOvf:
					case SmtExprKind::BvSMulOvf:
						{
							if (e.a == kInvalidSmtExpr || e.b == kInvalidSmtExpr
							    || e.c != kInvalidSmtExpr)
								return false;
							const SmtExprId ma = map_child(e.a);
							const SmtExprId mb = map_child(e.b);
							const SmtSortId sa = out_canon.ExprSort(ma);
							if (sort_kind_of(sa) != SmtSortKind::BitVec
							    || sa != out_canon.ExprSort(mb))
								return false;
							eid = out_canon.Binary(e.kind, ma, mb);
							break;
						}
					default:
						return false;
				}
				if (eid != i || out_canon.ExprSort(eid) != expected_sort)
				{
					err = "SMT node sort disagrees with opcode-inferred sort";
					return false;
				}
			}

			for (SmtExprId p: orig.Premises())
			{
				const SmtExprId mp = expr_to_wire[p];
				if (sort_kind_of(out_canon.ExprSort(mp)) != SmtSortKind::Bool)
				{
					err = "SMT premise does not have Bool sort";
					return false;
				}
				out_canon.AddPremise(mp);
			}
			const SmtExprId mg = expr_to_wire[orig.Goal()];
			if (sort_kind_of(out_canon.ExprSort(mg)) != SmtSortKind::Bool)
			{
				err = "SMT goal does not have Bool sort";
				return false;
			}
			out_canon.SetGoal(mg);
			return true;
		}

		// =====================================================================
		// Exact Fixed-Capacity 512-Bit Signed Integer (Zero Heap Allocations, Alias-Safe)
		// =====================================================================

		struct CheckBigInt
		{
			static constexpr std::size_t kMaxLimbs64 = 8u;  // 8 * 64 = 512 bits
			std::array<std::uint64_t, kMaxLimbs64> limbs{};
			std::uint8_t                           len = 0u;
			bool                                   neg = false;

			inline void Norm() noexcept
			{
				while (len > 0u && limbs[len - 1u] == 0u)
					--len;
				if (len == 0u)
					neg = false;
			}
			inline bool IsZero() const noexcept { return len == 0u; }
			inline bool IsNeg() const noexcept { return neg && len != 0u; }

			static CheckBigInt FromU128(SmtUInt128 u) noexcept
			{
				CheckBigInt r;
				const std::uint64_t lo = static_cast<std::uint64_t>(u);
				const std::uint64_t hi = static_cast<std::uint64_t>(u >> 64u);
				if (hi != 0u)
				{
					r.limbs[0] = lo;
					r.limbs[1] = hi;
					r.len      = 2u;
				}
				else if (lo != 0u)
				{
					r.limbs[0] = lo;
					r.len      = 1u;
				}
				return r;
			}

			static CheckBigInt FromI128(SmtInt128 v) noexcept
			{
				if (v == 0)
					return {};
				const bool       is_neg = v < 0;
				const SmtUInt128 mag    = is_neg ? (SmtUInt128{0} - static_cast<SmtUInt128>(v))
				                                 : static_cast<SmtUInt128>(v);
				CheckBigInt      r      = FromU128(mag);
				r.neg                   = is_neg;
				return r;
			}

			static int CmpAbs(const CheckBigInt& a, const CheckBigInt& b) noexcept
			{
				if (a.len != b.len)
					return a.len < b.len ? -1 : 1;
				for (std::size_t i = a.len; i > 0u; --i)
					if (a.limbs[i - 1u] != b.limbs[i - 1u])
						return a.limbs[i - 1u] < b.limbs[i - 1u] ? -1 : 1;
				return 0;
			}

			static int Cmp(const CheckBigInt& a, const CheckBigInt& b) noexcept
			{
				const bool an = a.IsNeg();
				const bool bn = b.IsNeg();
				if (an != bn)
					return an ? -1 : 1;
				const int c = CmpAbs(a, b);
				return an ? -c : c;
			}

			bool operator<(const CheckBigInt& o) const noexcept { return Cmp(*this, o) < 0; }
			bool operator<=(const CheckBigInt& o) const noexcept { return Cmp(*this, o) <= 0; }
			bool operator>(const CheckBigInt& o) const noexcept { return Cmp(*this, o) > 0; }
			bool operator>=(const CheckBigInt& o) const noexcept { return Cmp(*this, o) >= 0; }

			static CheckBigInt Neg(CheckBigInt a) noexcept
			{
				if (a.len != 0u)
					a.neg = !a.neg;
				return a;
			}

			static CheckBigInt Abs(CheckBigInt a) noexcept
			{
				a.neg = false;
				return a;
			}

			std::uint32_t BitLength() const noexcept
			{
				if (len == 0u)
					return 0u;
				std::uint64_t top  = limbs[len - 1u];
				std::uint32_t bits = static_cast<std::uint32_t>((len - 1u) * 64u);
				bits += static_cast<std::uint32_t>(64 - __builtin_clzll(top));
				return bits;
			}

			static bool AddAbs(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out) noexcept
			{
				const std::size_t n = std::max<std::size_t>(a.len, b.len);
				CheckBigInt       res;
				SmtUInt128        carry = 0u;
				for (std::size_t i = 0; i < n; ++i)
				{
					const SmtUInt128 av = i < a.len ? a.limbs[i] : 0u;
					const SmtUInt128 bv = i < b.len ? b.limbs[i] : 0u;
					const SmtUInt128 s  = av + bv + carry;
					res.limbs[i]        = static_cast<std::uint64_t>(s);
					carry               = s >> 64u;
				}
				res.len = static_cast<std::uint8_t>(n);
				if (carry != 0u)
				{
					if (res.len >= kMaxLimbs64)
						return false;
					res.limbs[res.len++] = static_cast<std::uint64_t>(carry);
				}
				res.Norm();
				out = res;
				return true;
			}

			static void SubAbs(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out) noexcept
			{
				// Precondition: |a| >= |b|
				CheckBigInt   res;
				std::uint64_t borrow = 0u;
				for (std::size_t i = 0; i < a.len; ++i)
				{
					const std::uint64_t av = a.limbs[i];
					const std::uint64_t bv = i < b.len ? b.limbs[i] : 0u;
					const std::uint64_t d1 = av - bv;
					const std::uint64_t b1 = (av < bv) ? 1u : 0u;
					const std::uint64_t d2 = d1 - borrow;
					const std::uint64_t b2 = (d1 < borrow) ? 1u : 0u;
					res.limbs[i]           = d2;
					borrow                 = b1 | b2;
				}
				res.len = a.len;
				res.Norm();
				out = res;
			}

			static bool Add(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out) noexcept
			{
				if (a.neg == b.neg)
				{
					CheckBigInt res;
					if (!AddAbs(a, b, res))
						return false;
					res.neg = a.neg && res.len != 0u;
					out     = res;
					return true;
				}
				const int c = CmpAbs(a, b);
				if (c == 0)
				{
					out = {};
					return true;
				}
				CheckBigInt res;
				if (c > 0)
				{
					SubAbs(a, b, res);
					res.neg = a.neg && res.len != 0u;
				}
				else
				{
					SubAbs(b, a, res);
					res.neg = b.neg && res.len != 0u;
				}
				out = res;
				return true;
			}

			static bool Sub(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out) noexcept
			{
				return Add(a, Neg(b), out);
			}

			static bool Mul(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out) noexcept
			{
				if (a.IsZero() || b.IsZero())
				{
					out = {};
					return true;
				}
				std::array<std::uint64_t, kMaxLimbs64 * 2u> acc{};
				for (std::size_t i = 0; i < a.len; ++i)
				{
					SmtUInt128 carry = 0u;
					for (std::size_t j = 0; j < b.len; ++j)
					{
						const SmtUInt128 prod = static_cast<SmtUInt128>(a.limbs[i]) * b.limbs[j]
						                      + acc[i + j] + carry;
						acc[i + j] = static_cast<std::uint64_t>(prod);
						carry      = prod >> 64u;
					}
					acc[i + b.len] += static_cast<std::uint64_t>(carry);
				}
				std::size_t top = static_cast<std::size_t>(a.len) + b.len;
				while (top > 0u && acc[top - 1u] == 0u)
					--top;
				if (top > kMaxLimbs64)
					return false;
				CheckBigInt res;
				res.len = static_cast<std::uint8_t>(top);
				for (std::size_t i = 0; i < top; ++i)
					res.limbs[i] = acc[i];
				res.neg = (a.neg != b.neg) && (res.len != 0u);
				out     = res;
				return true;
			}

			// Exact truncating quotient `floor(|a| / |b|)` for `b > 0` (used for tight IntViaBv div ranges).
			static CheckBigInt DivAbs(const CheckBigInt& a, const CheckBigInt& b) noexcept
			{
				if (a.IsZero() || b.IsZero())
					return {};
				if (CmpAbs(a, b) < 0)
					return {};
				if (b.len == 1u && b.limbs[0] == 1u)
					return Abs(a);
				if (a.len <= 2u && b.len <= 2u)
				{
					const SmtUInt128 ua =
						static_cast<SmtUInt128>(a.limbs[0])
						| (a.len == 2u ? (static_cast<SmtUInt128>(a.limbs[1]) << 64u) : SmtUInt128{0});
					const SmtUInt128 ub =
						static_cast<SmtUInt128>(b.limbs[0])
						| (b.len == 2u ? (static_cast<SmtUInt128>(b.limbs[1]) << 64u) : SmtUInt128{0});
					return FromU128(ua / ub);
				}
				// Bitwise long division over <= 512 bits (at most 512 iterations, zero allocations).
				const std::uint32_t abits = a.BitLength();
				CheckBigInt         q, rem;
				const CheckBigInt   db = Abs(b);
				for (std::uint32_t bi = abits; bi > 0u; --bi)
				{
					// rem = (rem << 1) | bit(a, bi - 1)
					std::uint64_t carry = (a.limbs[(bi - 1u) / 64u] >> ((bi - 1u) & 63u)) & 1u;
					for (std::size_t i = 0; i < rem.len; ++i)
					{
						const std::uint64_t nc = rem.limbs[i] >> 63u;
						rem.limbs[i]           = (rem.limbs[i] << 1u) | carry;
						carry                  = nc;
					}
					if (carry != 0u && rem.len < kMaxLimbs64)
						rem.limbs[rem.len++] = carry;
					rem.Norm();
					if (CmpAbs(rem, db) >= 0)
					{
						SubAbs(rem, db, rem);
						const std::uint32_t word = (bi - 1u) / 64u;
						q.limbs[word] |= (std::uint64_t{1} << ((bi - 1u) & 63u));
						if (word + 1u > q.len)
							q.len = static_cast<std::uint8_t>(word + 1u);
					}
				}
				q.Norm();
				return q;
			}

			bool ToI128(SmtInt128& out) const noexcept
			{
				if (len > 2u)
					return false;
				SmtUInt128 mag = 0u;
				if (len >= 1u)
					mag = limbs[0];
				if (len == 2u)
					mag |= static_cast<SmtUInt128>(limbs[1]) << 64u;
				if (!neg)
				{
					if (mag > static_cast<SmtUInt128>(kI128Max))
						return false;
					out = static_cast<SmtInt128>(mag);
					return true;
				}
				const SmtUInt128 min_mag = SmtUInt128{1} << 127u;
				if (mag > min_mag)
					return false;
				out = (mag == min_mag) ? kI128Min : -static_cast<SmtInt128>(mag);
				return true;
			}
		};

		// =====================================================================
		// 1. Pure Propositional Tseitin RUP Checker (BIND_BOOL_TSEITIN)
		//    Flat open-addressed table of packed 1..3-literal clauses (zero allocs/clause!).
		// =====================================================================

		struct PackedClause3
		{
			std::uint32_t len = 0u;  // 0 = empty hash slot; valid Tseitin clauses have len 1..3
			std::uint32_t l0  = 0u;
			std::uint32_t l1  = 0u;
			std::uint32_t l2  = 0u;

			bool operator==(const PackedClause3& o) const noexcept
			{
				return len == o.len && l0 == o.l0 && l1 == o.l1 && l2 == o.l2;
			}
		};

		inline std::uint64_t HashPackedClause3(const PackedClause3& c) noexcept
		{
			const std::uint64_t k0 = (static_cast<std::uint64_t>(c.len) << 32u) | c.l0;
			const std::uint64_t k1 = (static_cast<std::uint64_t>(c.l1) << 32u) | c.l2;
			return SplitMix64(k0 ^ SplitMix64(k1));
		}

		class PackedClause3Set
		{
		public:
			explicit PackedClause3Set(std::size_t expected)
			{
				const std::size_t cap = NextPow2(expected * 2u + 16u);
				m_slots.resize(cap);
				m_mask = cap - 1u;
			}

			void Insert(const PackedClause3& c)
			{
				if ((m_size + 1u) * 10u >= m_slots.size() * 7u)
					Rehash(m_slots.size() * 2u);
				std::size_t h = static_cast<std::size_t>(HashPackedClause3(c)) & m_mask;
				for (;;)
				{
					if (m_slots[h].len == 0u)
					{
						m_slots[h] = c;
						++m_size;
						return;
					}
					if (m_slots[h] == c)
						return;
					h = (h + 1u) & m_mask;
				}
			}

			bool Contains(const PackedClause3& c) const noexcept
			{
				std::size_t h = static_cast<std::size_t>(HashPackedClause3(c)) & m_mask;
				for (;;)
				{
					if (m_slots[h].len == 0u)
						return false;
					if (m_slots[h] == c)
						return true;
					h = (h + 1u) & m_mask;
				}
			}

		private:
			void Rehash(std::size_t new_cap)
			{
				std::vector<PackedClause3> next(new_cap);
				const std::size_t          mask = new_cap - 1u;
				for (const PackedClause3& c: m_slots)
				{
					if (c.len == 0u)
						continue;
					std::size_t h = static_cast<std::size_t>(HashPackedClause3(c)) & mask;
					while (next[h].len != 0u)
						h = (h + 1u) & mask;
					next[h] = c;
				}
				m_slots.swap(next);
				m_mask = mask;
			}

			std::vector<PackedClause3> m_slots;
			std::size_t                m_mask = 0u;
			std::size_t                m_size = 0u;
		};

		inline PackedClause3 MakePacked1(std::uint32_t a) noexcept { return {1u, a, 0u, 0u}; }
		inline PackedClause3 MakePacked2(std::uint32_t a, std::uint32_t b) noexcept
		{
			if (a > b)
				std::swap(a, b);
			return {2u, a, b, 0u};
		}
		inline PackedClause3 MakePacked3(std::uint32_t a, std::uint32_t b, std::uint32_t c) noexcept
		{
			if (a > b)
				std::swap(a, b);
			if (b > c)
				std::swap(b, c);
			if (a > b)
				std::swap(a, b);
			return {3u, a, b, c};
		}

		bool VerifyBoolRupOnCanonQuery(
			const SmtQuery&             q,
			std::uint64_t               expected_vc_hash,
			const KernelRupCertificate& rup_cert,
			std::string&                error_out
		)
		{
			if (q.Goal() == kInvalidSmtExpr || q.Goal() >= q.Exprs().size())
			{
				error_out = "bool proof checker: invalid query goal";
				return false;
			}
			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
			{
				if (VarSortKind(q, static_cast<SmtVarId>(vi)) != SmtSortKind::Bool)
				{
					error_out = "bool proof checker: query contains non-Bool variable";
					return false;
				}
			}

			const std::uint32_t        n_vars = static_cast<std::uint32_t>(q.Vars().size());
			const std::uint32_t        n_expr = static_cast<std::uint32_t>(q.Exprs().size());
			std::vector<std::uint32_t> node_lit(n_expr, 0u);
			std::uint32_t              next_var = 1u + n_vars;

			PackedClause3Set trusted_clauses(static_cast<std::size_t>(n_expr) * 4u
			                                 + q.Premises().size() + 4u);

			// Unit clause var 0 = TRUE.
			trusted_clauses.Insert(MakePacked1(0u));

			for (std::uint32_t ni = 0; ni < n_expr; ++ni)
			{
				if (NodeSortKind(q, ni) != SmtSortKind::Bool)
				{
					error_out = "bool proof checker: query contains non-Bool node";
					return false;
				}
				const SmtExpr& e = q.Exprs()[ni];
				if (e.kind == SmtExprKind::BoolConst)
				{
					node_lit[ni] = e.bool_val ? 0u : 1u;
					continue;
				}
				if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= n_vars)
					{
						error_out = "bool proof checker: Var out of range";
						return false;
					}
					node_lit[ni] = (1u + e.var) << 1u;
					continue;
				}
				if (e.kind == SmtExprKind::Not)
				{
					if (e.a >= ni)
					{
						error_out = "bool proof checker: non-topological Not";
						return false;
					}
					node_lit[ni] = node_lit[e.a] ^ 1u;
					continue;
				}
				const std::uint32_t z = next_var << 1u;
				++next_var;
				node_lit[ni] = z;

				if (e.kind == SmtExprKind::And)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					trusted_clauses.Insert(MakePacked2(z ^ 1u, a));
					trusted_clauses.Insert(MakePacked2(z ^ 1u, b));
					trusted_clauses.Insert(MakePacked3(z, a ^ 1u, b ^ 1u));
				}
				else if (e.kind == SmtExprKind::Or)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					trusted_clauses.Insert(MakePacked2(z, a ^ 1u));
					trusted_clauses.Insert(MakePacked2(z, b ^ 1u));
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a, b));
				}
				else if (e.kind == SmtExprKind::Implies)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a] ^ 1u;
					const std::uint32_t b = node_lit[e.b];
					trusted_clauses.Insert(MakePacked2(z, a ^ 1u));
					trusted_clauses.Insert(MakePacked2(z, b ^ 1u));
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a, b));
				}
				else if (e.kind == SmtExprKind::Xor || e.kind == SmtExprKind::Ne)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a, b));
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a ^ 1u, b ^ 1u));
					trusted_clauses.Insert(MakePacked3(z, a ^ 1u, b));
					trusted_clauses.Insert(MakePacked3(z, a, b ^ 1u));
				}
				else if (e.kind == SmtExprKind::Eq)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a ^ 1u, b));
					trusted_clauses.Insert(MakePacked3(z ^ 1u, a, b ^ 1u));
					trusted_clauses.Insert(MakePacked3(z, a, b));
					trusted_clauses.Insert(MakePacked3(z, a ^ 1u, b ^ 1u));
				}
				else if (e.kind == SmtExprKind::Ite)
				{
					if (e.a >= ni || e.b >= ni || e.c >= ni)
						return false;
					const std::uint32_t c = node_lit[e.a];
					const std::uint32_t t = node_lit[e.b];
					const std::uint32_t f = node_lit[e.c];
					trusted_clauses.Insert(MakePacked3(c ^ 1u, z ^ 1u, t));
					trusted_clauses.Insert(MakePacked3(c ^ 1u, z, t ^ 1u));
					trusted_clauses.Insert(MakePacked3(c, z ^ 1u, f));
					trusted_clauses.Insert(MakePacked3(c, z, f ^ 1u));
				}
				else
				{
					error_out = "bool proof checker: unsupported non-propositional opcode";
					return false;
				}
			}

			for (SmtExprId p: q.Premises())
			{
				if (p >= n_expr)
					return false;
				trusted_clauses.Insert(MakePacked1(node_lit[p]));
			}
			trusted_clauses.Insert(MakePacked1(node_lit[q.Goal()] ^ 1u));

			if (rup_cert.num_vars < next_var)
			{
				error_out = "bool proof checker: RUP num_vars smaller than Tseitin encoding";
				return false;
			}
			for (const KernelRupClause& cl: rup_cert.initial_clauses)
			{
				const std::size_t sz = cl.lits.size();
				if (sz == 0u)
				{
					error_out = "bool proof checker: RUP initial clause is empty";
					return false;
				}
				if (sz > 3u)
				{
					error_out = "bool proof checker: RUP contains untrusted initial clause not in query Tseitin CNF";
					return false;
				}
				const PackedClause3 pk = (sz == 1u)
				                           ? MakePacked1(cl.lits[0])
				                           : ((sz == 2u)
				                                  ? MakePacked2(cl.lits[0], cl.lits[1])
				                                  : MakePacked3(cl.lits[0], cl.lits[1], cl.lits[2]));
				if (!trusted_clauses.Contains(pk))
				{
					error_out = "bool proof checker: RUP contains untrusted initial clause not in query Tseitin CNF";
					return false;
				}
			}
			return VerifyRupCertificateBound(rup_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 2. Shared Flat Structurally-Hashed Reference AIG + Inline SmallBv
		//    (Covers both BIND_BV_AIG and BIND_INT_VIA_BV, checked against 2^31 overflow!)
		// =====================================================================

		class RefAig
		{
		public:
			static constexpr std::uint32_t kFalse    = 0u;
			static constexpr std::uint32_t kTrue     = 1u;
			// Strict capacity bound far below `2^31` so `id << 1` can NEVER overflow `uint32_t`.
			static constexpr std::uint32_t kMaxNodes = 1u << 23u;

			explicit RefAig(std::size_t expected_gates = 256u)
			{
				const std::size_t cap = NextPow2(expected_gates * 2u + 64u);
				m_table.resize(cap);
				m_mask = cap - 1u;
			}

			bool Overflowed() const noexcept { return m_overflow; }

			std::uint32_t NewInput() noexcept
			{
				if (m_node_count >= kMaxNodes)
				{
					m_overflow = true;
					return kFalse;
				}
				const std::uint32_t id = m_node_count++;
				return id << 1u;
			}

			std::uint32_t And(std::uint32_t a, std::uint32_t b)
			{
				if (a == kFalse || b == kFalse)
					return kFalse;
				if (a == kTrue)
					return b;
				if (b == kTrue)
					return a;
				if (a == b)
					return a;
				if (a == (b ^ 1u))
					return kFalse;
				if (a > b)
					std::swap(a, b);
				// Both a >= 2 and b >= 2, so key is strictly nonzero (0 = empty table slot).
				const std::uint64_t key =
					(static_cast<std::uint64_t>(a) << 32u) | static_cast<std::uint64_t>(b);
				if ((m_size + 1u) * 10u >= m_table.size() * 6u)
					Rehash(m_table.size() * 2u);
				std::size_t h = static_cast<std::size_t>(SplitMix64(key)) & m_mask;
				for (;;)
				{
					const Slot& s = m_table[h];
					if (s.key == key)
						return s.id << 1u;
					if (s.key == 0u)
					{
						if (m_node_count >= kMaxNodes)
						{
							m_overflow = true;
							return kFalse;
						}
						const std::uint32_t id = m_node_count++;
						m_table[h]             = Slot{key, id};
						++m_size;
						return id << 1u;
					}
					h = (h + 1u) & m_mask;
				}
			}

			inline std::uint32_t Or(std::uint32_t a, std::uint32_t b)
			{
				return And(a ^ 1u, b ^ 1u) ^ 1u;
			}

			inline std::uint32_t Xor(std::uint32_t a, std::uint32_t b)
			{
				if (a == kFalse)
					return b;
				if (b == kFalse)
					return a;
				if (a == kTrue)
					return b ^ 1u;
				if (b == kTrue)
					return a ^ 1u;
				if (a == b)
					return kFalse;
				if (a == (b ^ 1u))
					return kTrue;
				return Or(And(a, b ^ 1u), And(a ^ 1u, b));
			}

			inline std::uint32_t Iff(std::uint32_t a, std::uint32_t b) { return Xor(a, b) ^ 1u; }

			inline std::uint32_t Ite(std::uint32_t c, std::uint32_t t, std::uint32_t e)
			{
				if (c == kTrue)
					return t;
				if (c == kFalse)
					return e;
				if (t == e)
					return t;
				if (t == kTrue)
					return Or(c, e);
				if (t == kFalse)
					return And(c ^ 1u, e);
				if (e == kTrue)
					return Or(c ^ 1u, t);
				if (e == kFalse)
					return And(c, t);
				if (t == (e ^ 1u))
					return Xor(c, e);
				return Or(And(c, t), And(c ^ 1u, e));
			}

			inline void FullAdder(
				std::uint32_t  a,
				std::uint32_t  b,
				std::uint32_t  cin,
				std::uint32_t& sum,
				std::uint32_t& cout
			)
			{
				const std::uint32_t axb = Xor(a, b);
				sum                     = Xor(axb, cin);
				cout                    = Or(And(a, b), And(cin, axb));
			}

		private:
			struct Slot
			{
				std::uint64_t key = 0u;
				std::uint32_t id  = 0u;
			};

			void Rehash(std::size_t new_cap)
			{
				std::vector<Slot> next(new_cap);
				const std::size_t mask = new_cap - 1u;
				for (const Slot& s: m_table)
				{
					if (s.key == 0u)
						continue;
					std::size_t h = static_cast<std::size_t>(SplitMix64(s.key)) & mask;
					while (next[h].key != 0u)
						h = (h + 1u) & mask;
					next[h] = s;
				}
				m_table.swap(next);
				m_mask = mask;
			}

			std::vector<Slot> m_table;
			std::size_t       m_mask       = 0u;
			std::size_t       m_size       = 0u;
			std::uint32_t     m_node_count = 1u;
			bool              m_overflow   = false;
		};

		// Inline fixed-capacity bit-vector (width <= 128, zero heap allocations!).
		struct RefBv
		{
			std::array<std::uint32_t, 128> bits{};
			std::uint32_t                  len = 0u;

			RefBv() = default;
			RefBv(std::uint32_t w, std::uint32_t fill = RefAig::kFalse) noexcept : len(w)
			{
				for (std::uint32_t i = 0; i < w; ++i)
					bits[i] = fill;
			}

			std::uint32_t  size() const noexcept { return len; }
			bool           empty() const noexcept { return len == 0u; }
			std::uint32_t& operator[](std::size_t i) noexcept { return bits[i]; }
			std::uint32_t  operator[](std::size_t i) const noexcept { return bits[i]; }
			std::uint32_t  back() const noexcept { return bits[len - 1u]; }
			void           resize(std::uint32_t w) noexcept { len = w; }
			void           assign(std::uint32_t w, std::uint32_t fill) noexcept
			{
				len = w;
				for (std::uint32_t i = 0; i < w; ++i)
					bits[i] = fill;
			}
			bool operator==(const RefBv& o) const noexcept
			{
				if (len != o.len)
					return false;
				return std::memcmp(bits.data(), o.bits.data(), len * sizeof(std::uint32_t)) == 0;
			}
		};

		// Compact contiguous storage for DAG node bit-vectors (avoids n_expr * 516 bytes stack/heap).
		struct BvPool
		{
			std::vector<std::uint32_t>                         pool;
			std::vector<std::pair<std::uint32_t, std::uint32_t>> span;  // (off, len)

			explicit BvPool(std::size_t n_nodes) : span(n_nodes, {0u, 0u})
			{
				pool.reserve(n_nodes * 16u);
			}

			void Set(std::uint32_t ni, const RefBv& v)
			{
				const std::uint32_t off = static_cast<std::uint32_t>(pool.size());
				pool.insert(pool.end(), v.bits.data(), v.bits.data() + v.len);
				span[ni] = {off, v.len};
			}

			std::uint32_t Width(std::uint32_t ni) const noexcept { return span[ni].second; }
			const std::uint32_t* Data(std::uint32_t ni) const noexcept
			{
				return pool.data() + span[ni].first;
			}

			RefBv Load(std::uint32_t ni) const noexcept
			{
				RefBv               r;
				const auto [off, w] = span[ni];
				r.len               = w;
				if (w != 0u)
					std::memcpy(r.bits.data(), pool.data() + off, w * sizeof(std::uint32_t));
				return r;
			}
		};

		inline RefBv RefBvConst(std::uint32_t w, SmtUInt128 v) noexcept
		{
			RefBv r;
			r.len = w;
			for (std::uint32_t i = 0; i < w; ++i)
				r[i] = (((v >> i) & 1u) != 0u) ? RefAig::kTrue : RefAig::kFalse;
			return r;
		}

		RefBv RefBvAdd(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			std::uint32_t        w,
			bool                 invert_b,
			std::uint32_t        cin_init,
			std::uint32_t&       out_cout,
			std::uint32_t&       out_c_msb
		)
		{
			RefBv         dst;
			dst.len             = w;
			std::uint32_t carry = cin_init;
			out_c_msb           = cin_init;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				if (i + 1u == w)
					out_c_msb = carry;
				const std::uint32_t bb = invert_b ? (b[i] ^ 1u) : b[i];
				std::uint32_t       s = 0, c = 0;
				aig.FullAdder(a[i], bb, carry, s, c);
				dst[i] = s;
				carry  = c;
			}
			out_cout = carry;
			return dst;
		}

		RefBv RefBvNeg(RefAig& aig, const std::uint32_t* a, std::uint32_t w)
		{
			RefBv         dst;
			dst.len             = w;
			std::uint32_t carry = RefAig::kTrue;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				std::uint32_t s = 0, c = 0;
				aig.FullAdder(a[i] ^ 1u, RefAig::kFalse, carry, s, c);
				dst[i] = s;
				carry  = c;
			}
			return dst;
		}

		std::uint32_t RefBvEq(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			std::uint32_t        w
		)
		{
			std::uint32_t eq = RefAig::kTrue;
			for (std::uint32_t i = 0; i < w; ++i)
				eq = aig.And(eq, aig.Iff(a[i], b[i]));
			return eq;
		}

		std::uint32_t RefBvLt(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			std::uint32_t        w,
			bool                 is_signed
		)
		{
			std::uint32_t borrow = RefAig::kFalse;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				const bool          flip = is_signed && (i + 1u == w);
				const std::uint32_t ba   = flip ? (a[i] ^ 1u) : a[i];
				const std::uint32_t bb   = flip ? (b[i] ^ 1u) : b[i];
				const std::uint32_t na_b = aig.And(ba ^ 1u, bb);
				const std::uint32_t eq   = aig.Iff(ba, bb);
				borrow                   = aig.Or(na_b, aig.And(borrow, eq));
			}
			return borrow;
		}

		RefBv RefBvMul(RefAig& aig, const std::uint32_t* a, const std::uint32_t* b, std::uint32_t w)
		{
			RefBv dst(w, RefAig::kFalse);
			for (std::uint32_t i = 0; i < w; ++i)
			{
				if (b[i] == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::uint32_t j = 0; j < w - i; ++j)
				{
					const std::uint32_t pos = i + j;
					const std::uint32_t pp  = aig.And(a[j], b[i]);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(dst[pos], pp, carry, s, c);
					dst[pos] = s;
					carry    = c;
				}
			}
			return dst;
		}

		RefBv RefBvMulWithOvf(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			std::uint32_t        w,
			std::uint32_t&       out_ovf
		)
		{
			RefBv dst(w, RefAig::kFalse);
			out_ovf = RefAig::kFalse;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				if (b[i] == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::uint32_t j = 0; j < w - i; ++j)
				{
					const std::uint32_t pos = i + j;
					const std::uint32_t pp  = aig.And(a[j], b[i]);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(dst[pos], pp, carry, s, c);
					dst[pos] = s;
					carry    = c;
				}
				out_ovf = aig.Or(out_ovf, carry);
				for (std::uint32_t j = w - i; j < w; ++j)
					out_ovf = aig.Or(out_ovf, aig.And(a[j], b[i]));
			}
			return dst;
		}

		std::uint32_t RefBvMulOvfFull(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			std::uint32_t        w,
			bool                 is_signed
		)
		{
			const std::uint32_t            w2 = w * 2u;
			std::array<std::uint32_t, 256> acc;
			for (std::uint32_t i = 0; i < w2; ++i)
				acc[i] = RefAig::kFalse;
			const std::uint32_t sa = a[w - 1u];
			const std::uint32_t sb = b[w - 1u];
			for (std::uint32_t i = 0; i < w2; ++i)
			{
				const std::uint32_t bi = i < w ? b[i] : (is_signed ? sb : RefAig::kFalse);
				if (bi == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::uint32_t j = 0; j < w2 - i; ++j)
				{
					const std::uint32_t aj  = j < w ? a[j] : (is_signed ? sa : RefAig::kFalse);
					const std::uint32_t pos = i + j;
					const std::uint32_t pp  = aig.And(aj, bi);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(acc[pos], pp, carry, s, c);
					acc[pos] = s;
					carry    = c;
				}
			}
			const std::uint32_t expected_hi = is_signed ? acc[w - 1u] : RefAig::kFalse;
			std::uint32_t       ovf         = RefAig::kFalse;
			for (std::uint32_t k = w; k < w2; ++k)
				ovf = aig.Or(ovf, aig.Xor(acc[k], expected_hi));
			return ovf;
		}

		RefBv RefBvShift(
			RefAig&              aig,
			const std::uint32_t* a,
			std::uint32_t        w,
			const std::uint32_t* amt,
			std::uint32_t        amt_w,
			std::uint32_t        mode
		)
		{
			const std::uint32_t fill = (mode == 2u) ? a[w - 1u] : RefAig::kFalse;
			RefBv               cur;
			cur.len = w;
			std::memcpy(cur.bits.data(), a, w * sizeof(std::uint32_t));
			RefBv nxt;
			nxt.len = w;
			for (std::uint32_t k = 0; k < 7u; ++k)
			{
				const std::uint32_t step = 1u << k;
				if (step >= w || k >= amt_w)
					break;
				const std::uint32_t sel = amt[k];
				if (sel == RefAig::kFalse)
					continue;
				for (std::uint32_t i = 0; i < w; ++i)
				{
					std::uint32_t shifted = fill;
					if (mode == 0u)
					{
						if (i >= step)
							shifted = cur[i - step];
					}
					else
					{
						if (i + step < w)
							shifted = cur[i + step];
					}
					nxt[i] = aig.Ite(sel, shifted, cur[i]);
				}
				std::memcpy(cur.bits.data(), nxt.bits.data(), w * sizeof(std::uint32_t));
			}
			std::uint32_t ge_w = RefAig::kFalse;
			for (std::uint32_t k = 7u; k < amt_w; ++k)
				ge_w = aig.Or(ge_w, amt[k]);
			const std::uint32_t lo_w   = std::min<std::uint32_t>(amt_w, 8u);
			std::uint32_t       borrow = RefAig::kFalse;
			for (std::uint32_t k = 0; k < lo_w; ++k)
			{
				const std::uint32_t ak   = amt[k];
				const std::uint32_t wk   = ((w >> k) & 1u) != 0u ? RefAig::kTrue : RefAig::kFalse;
				const std::uint32_t na_w = aig.And(ak ^ 1u, wk);
				const std::uint32_t eq   = aig.Iff(ak, wk);
				borrow                   = aig.Or(na_w, aig.And(borrow, eq));
			}
			if (lo_w == 8u || w < (1u << lo_w))
				ge_w = aig.Or(ge_w, borrow ^ 1u);
			RefBv dst;
			dst.len = w;
			for (std::uint32_t i = 0; i < w; ++i)
				dst[i] = aig.Ite(ge_w, fill, cur[i]);
			return dst;
		}

		RefBv RefBvBitmanip(RefAig& aig, SmtExprKind op, const std::uint32_t* a, std::uint32_t w)
		{
			RefBv dst(w, RefAig::kFalse);
			if (op == SmtExprKind::BvBswap)
			{
				if ((w & 7u) != 0u)
				{
					std::memcpy(dst.bits.data(), a, w * sizeof(std::uint32_t));
					return dst;
				}
				const std::uint32_t nb = w / 8u;
				for (std::uint32_t bi = 0; bi < nb; ++bi)
					for (std::uint32_t bit = 0; bit < 8u; ++bit)
						dst[(nb - 1u - bi) * 8u + bit] = a[bi * 8u + bit];
				return dst;
			}
			const std::uint32_t cnt_w = std::min<std::uint32_t>(w, 8u);
			if (op == SmtExprKind::BvPopcount)
			{
				for (std::uint32_t i = 0; i < w; ++i)
				{
					std::uint32_t carry = a[i];
					for (std::uint32_t j = 0; j < cnt_w; ++j)
					{
						std::uint32_t s = 0, c = 0;
						aig.FullAdder(dst[j], carry, RefAig::kFalse, s, c);
						dst[j] = s;
						carry  = c;
					}
				}
				return dst;
			}
			std::uint32_t still_zero = RefAig::kTrue;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				const std::uint32_t idx = (op == SmtExprKind::BvCtlz) ? (w - 1u - i) : i;
				still_zero              = aig.And(still_zero, a[idx] ^ 1u);
				std::uint32_t carry     = still_zero;
				for (std::uint32_t j = 0; j < cnt_w; ++j)
				{
					std::uint32_t s = 0, c = 0;
					aig.FullAdder(dst[j], carry, RefAig::kFalse, s, c);
					dst[j] = s;
					carry  = c;
				}
			}
			return dst;
		}

		// Parse ALL clauses of `rup_cert.initial_clauses`:
		// - Fast O(C) path for consecutive Tseitin triples `(!z v a), (!z v b), (z v !a v !b)`
		//   emitted by `src/smt/bv_aig.rhn` (zero maps, zero sorting!).
		// - Order-independent flat sorted-vector fallback for arbitrary-order CNFs (zero std::map!).
		struct ParsedSolverAig
		{
			std::vector<std::uint8_t>  is_gate;
			std::vector<std::uint32_t> sat_to_ref;
			std::vector<std::uint32_t> unit_roots;
		};

		bool ParseAndVerifySolverAigCnf(
			const KernelRupCertificate& rup_cert,
			RefAig&                     ref_aig,
			ParsedSolverAig&            out,
			std::string&                error_out
		)
		{
			const std::uint32_t n = rup_cert.num_vars;
			if (n == 0u || n > 524288u)
			{
				error_out = "AIG proof checker: invalid RUP num_vars";
				return false;
			}
			const std::uint32_t max_lit = n * 2u;
			struct GateDef
			{
				bool          has = false;
				std::uint32_t a   = 0;
				std::uint32_t b   = 0;
			};
			std::vector<GateDef>       gates(n);
			std::vector<std::uint32_t> raw_units;

			const auto&                               cls = rup_cert.initial_clauses;
			const std::size_t                         m   = cls.size();
			std::vector<std::uint64_t>                rem_bins;
			std::vector<std::array<std::uint32_t, 3>> rem_tris;

			auto pack_bin = [](std::uint32_t x, std::uint32_t y) noexcept -> std::uint64_t
			{
				if (x > y)
					std::swap(x, y);
				return (static_cast<std::uint64_t>(x) << 32u) | static_cast<std::uint64_t>(y);
			};

			// Single pass: validate every clause length & literal range, fast-match consecutive
			// `(bin, bin, tri)` triples directly in registers, and spill any non-consecutive
			// clauses to flat vectors.
			for (std::size_t i = 0; i < m;)
			{
				const auto& c0  = cls[i].lits;
				const auto  sz0 = c0.size();
				if (sz0 == 0u || sz0 > 3u)
				{
					error_out = "AIG proof checker: initial clause has invalid length (must be 1..3)";
					return false;
				}
				for (std::uint32_t lit: c0)
				{
					if (lit >= max_lit)
					{
						error_out = "AIG proof checker: initial clause literal out of num_vars range";
						return false;
					}
				}
				if (sz0 == 1u)
				{
					raw_units.push_back(c0[0]);
					++i;
					continue;
				}
				// Fast consecutive Tseitin triple check: `cls[i]` (len 2), `cls[i+1]` (len 2),
				// `cls[i+2]` (len 3).
				if (sz0 == 2u && i + 2u < m && cls[i + 1u].lits.size() == 2u
				    && cls[i + 2u].lits.size() == 3u)
				{
					const auto& c1 = cls[i + 1u].lits;
					const auto& c2 = cls[i + 2u].lits;
					bool        ok_lits = (c1[0] < max_lit && c1[1] < max_lit && c2[0] < max_lit
					                       && c2[1] < max_lit && c2[2] < max_lit);
					if (!ok_lits)
					{
						error_out = "AIG proof checker: initial clause literal out of num_vars range";
						return false;
					}
					const std::uint64_t b0 = pack_bin(c0[0], c0[1]);
					const std::uint64_t b1 = pack_bin(c1[0], c1[1]);
					bool                fast_matched = false;
					for (int zi = 0; zi < 3; ++zi)
					{
						const std::uint32_t zlit = c2[zi];
						if ((zlit & 1u) != 0u)
							continue;
						const std::uint32_t z = zlit >> 1u;
						if (z == 0u || gates[z].has)
							continue;
						const std::uint32_t a  = c2[(zi + 1) % 3] ^ 1u;
						const std::uint32_t b  = c2[(zi + 2) % 3] ^ 1u;
						const std::uint32_t nz = zlit ^ 1u;
						const std::uint64_t e0 = pack_bin(nz, a);
						const std::uint64_t e1 = pack_bin(nz, b);
						if ((b0 == e0 && b1 == e1) || (b0 == e1 && b1 == e0))
						{
							gates[z]     = {true, a, b};
							fast_matched = true;
							break;
						}
					}
					if (fast_matched)
					{
						i += 3u;
						continue;
					}
				}
				if (sz0 == 2u)
					rem_bins.push_back(pack_bin(c0[0], c0[1]));
				else
					rem_tris.push_back({c0[0], c0[1], c0[2]});
				++i;
			}

			// Fallback matching for any non-consecutive non-unit clauses (F04 fix!).
			// If speculative consecutive matching left ANY unmatched clauses, discard the
			// speculative matches and reconstruct cleanly from the COMPLETE original clause
			// multiset, committing uniquely forced ternary gates before any ambiguous ones!
			if (!rem_bins.empty() || !rem_tris.empty())
			{
				gates.assign(n, GateDef{});
				rem_bins.clear();
				rem_tris.clear();
				for (const KernelRupClause& c: cls)
				{
					const auto& lits = c.lits;
					if (lits.size() == 2u)
						rem_bins.push_back(pack_bin(lits[0], lits[1]));
					else if (lits.size() == 3u)
						rem_tris.push_back({lits[0], lits[1], lits[2]});
				}
				if (rem_bins.size() != rem_tris.size() * 2u)
				{
					error_out = "AIG proof checker: non-unit initial clauses do not partition cleanly into Tseitin AND gates";
					return false;
				}
				std::sort(rem_bins.begin(), rem_bins.end());
				struct BinEntry
				{
					std::uint64_t key;
					std::uint32_t count;
				};
				std::vector<BinEntry> bins;
				bins.reserve(rem_bins.size());
				for (std::uint64_t k: rem_bins)
				{
					if (!bins.empty() && bins.back().key == k)
						++bins.back().count;
					else
						bins.push_back(BinEntry{k, 1u});
				}
				auto find_bin = [&](std::uint64_t key) -> BinEntry*
				{
					auto it = std::lower_bound(
						bins.begin(),
						bins.end(),
						key,
						[](const BinEntry& e, std::uint64_t k) { return e.key < k; }
					);
					if (it == bins.end() || it->key != key)
						return nullptr;
					return &(*it);
				};

				struct TriCand
				{
					std::uint32_t z = 0u;
					std::uint32_t a = 0u;
					std::uint32_t b = 0u;
					BinEntry*     e0 = nullptr;
					BinEntry*     e1 = nullptr;
				};
				auto collect_cands = [&](const std::array<std::uint32_t, 3>& tri,
				                         std::array<TriCand, 3>&             cands) -> int
				{
					int cnt = 0;
					for (int zi = 0; zi < 3; ++zi)
					{
						const std::uint32_t zlit = tri[zi];
						if ((zlit & 1u) != 0u)
							continue;
						const std::uint32_t z = zlit >> 1u;
						if (z == 0u || gates[z].has)
							continue;
						const std::uint32_t a  = tri[(zi + 1) % 3] ^ 1u;
						const std::uint32_t b  = tri[(zi + 2) % 3] ^ 1u;
						const std::uint32_t nz = zlit ^ 1u;
						BinEntry* const     e0 = find_bin(pack_bin(nz, a));
						BinEntry* const     e1 = find_bin(pack_bin(nz, b));
						if (e0 == nullptr || e1 == nullptr)
							continue;
						if (e0 == e1 ? (e0->count < 2u) : (e0->count == 0u || e1->count == 0u))
							continue;
						cands[cnt++] = TriCand{z, a, b, e0, e1};
					}
					return cnt;
				};

				// Commit forced (unique-candidate) ternaries iteratively until fixpoint, then
				// break any remaining symmetric tie deterministically.
				std::vector<std::uint8_t> done_tri(rem_tris.size(), 0u);
				std::size_t               remaining_tris = rem_tris.size();
				std::array<TriCand, 3>    cands{};
				while (remaining_tris > 0u)
				{
					bool        progressed = false;
					std::size_t first_amb  = rem_tris.size();
					TriCand     amb_cand{};
					for (std::size_t ti = 0; ti < rem_tris.size(); ++ti)
					{
						if (done_tri[ti])
							continue;
						const int cnt = collect_cands(rem_tris[ti], cands);
						if (cnt == 0)
						{
							error_out = "AIG proof checker: ternary clause is not a valid unique Tseitin AND gate";
							return false;
						}
						if (cnt == 1)
						{
							const TriCand& c = cands[0];
							--c.e0->count;
							--c.e1->count;
							gates[c.z]     = {true, c.a, c.b};
							done_tri[ti]   = 1u;
							--remaining_tris;
							progressed = true;
						}
						else if (first_amb == rem_tris.size())
						{
							first_amb = ti;
							amb_cand  = cands[0];
						}
					}
					if (!progressed && remaining_tris > 0u)
					{
						--amb_cand.e0->count;
						--amb_cand.e1->count;
						gates[amb_cand.z]    = {true, amb_cand.a, amb_cand.b};
						done_tri[first_amb]  = 1u;
						--remaining_tris;
					}
				}
				for (const BinEntry& be: bins)
				{
					if (be.count != 0u)
					{
						error_out = "AIG proof checker: leftover binary clause outside Tseitin AND gates";
						return false;
					}
				}
			}

			// Verify gate graph is strictly acyclic and build `sat_to_ref` in topological order.
			out.is_gate.assign(n, 0u);
			out.sat_to_ref.assign(n, kEmptySlot);
			for (std::uint32_t v = 1u; v < n; ++v)
			{
				out.is_gate[v] = gates[v].has ? 1u : 0u;
				if (!gates[v].has)
					out.sat_to_ref[v] = ref_aig.NewInput();
			}
			if (ref_aig.Overflowed())
			{
				error_out = "AIG proof checker: reference AIG node capacity exceeded";
				return false;
			}

			// Iterative 3-color DFS over ALL Tseitin AND gates (bounded heap stack).
			std::vector<std::uint8_t> color(n, 0u);  // 0=unvisited, 1=visiting, 2=done
			struct GateFrame
			{
				std::uint32_t v;
				std::uint8_t  stage;
			};
			std::vector<GateFrame> stk;
			stk.reserve(64u);
			for (std::uint32_t root_v = 1u; root_v < n; ++root_v)
			{
				if (!gates[root_v].has || color[root_v] != 0u)
					continue;
				stk.clear();
				stk.push_back({root_v, 0u});
				while (!stk.empty())
				{
					GateFrame&          fr = stk.back();
					const std::uint32_t sv = fr.v;
					if (fr.stage == 0u)
					{
						if (color[sv] == 2u)
						{
							stk.pop_back();
							continue;
						}
						if (color[sv] == 1u)
						{
							error_out = "AIG proof checker: cyclic Tseitin AND gate definition";
							return false;
						}
						color[sv]              = 1u;
						fr.stage               = 1u;
						const std::uint32_t va = gates[sv].a >> 1u;
						const std::uint32_t vb = gates[sv].b >> 1u;
						if (vb != 0u && gates[vb].has)
						{
							if (color[vb] == 1u)
							{
								error_out = "AIG proof checker: cyclic Tseitin AND gate definition";
								return false;
							}
							if (color[vb] == 0u)
								stk.push_back({vb, 0u});
						}
						if (va != vb && va != 0u && gates[va].has)
						{
							if (color[va] == 1u)
							{
								error_out = "AIG proof checker: cyclic Tseitin AND gate definition";
								return false;
							}
							if (color[va] == 0u)
								stk.push_back({va, 0u});
						}
					}
					else
					{
						auto resolve_lit = [&](std::uint32_t slit) noexcept -> std::uint32_t
						{
							const std::uint32_t lv  = slit >> 1u;
							const std::uint32_t pol = slit & 1u;
							if (lv == 0u)
								return (pol == 0u) ? RefAig::kTrue : RefAig::kFalse;
							return out.sat_to_ref[lv] ^ pol;
						};
						out.sat_to_ref[sv] =
							ref_aig.And(resolve_lit(gates[sv].a), resolve_lit(gates[sv].b));
						if (ref_aig.Overflowed())
						{
							error_out = "AIG proof checker: reference AIG node capacity exceeded";
							return false;
						}
						color[sv] = 2u;
						stk.pop_back();
					}
				}
			}

			out.unit_roots.clear();
			out.unit_roots.reserve(raw_units.size());
			for (std::uint32_t ulit: raw_units)
			{
				if (ulit == 0u)
					continue;
				const std::uint32_t lv  = ulit >> 1u;
				const std::uint32_t pol = ulit & 1u;
				if (lv >= out.sat_to_ref.size())
				{
					error_out = "AIG proof checker: unit literal var out of range";
					return false;
				}
				const std::uint32_t ref_u =
					(lv == 0u) ? ((pol == 0u) ? RefAig::kTrue : RefAig::kFalse)
					           : (out.sat_to_ref[lv] ^ pol);
				out.unit_roots.push_back(ref_u);
			}
			return true;
		}

		void BuildRefUdivAxioms(
			RefAig&              aig,
			const std::uint32_t* a,
			const std::uint32_t* b,
			const std::uint32_t* q,
			const std::uint32_t* r,
			std::uint32_t        w,
			FlatU32Set&          trusted_roots
		)
		{
			std::uint32_t b_nz = RefAig::kFalse;
			for (std::uint32_t i = 0; i < w; ++i)
				b_nz = aig.Or(b_nz, b[i]);
			const std::uint32_t b_zero = b_nz ^ 1u;

			std::uint32_t q_ones = RefAig::kTrue;
			for (std::uint32_t i = 0; i < w; ++i)
				q_ones = aig.And(q_ones, q[i]);
			const std::uint32_t r_eq_a  = RefBvEq(aig, r, a, w);
			const std::uint32_t ax_zero = aig.Or(b_nz, aig.And(q_ones, r_eq_a));
			const std::uint32_t ax_rem  = aig.Or(b_zero, RefBvLt(aig, r, b, w, false));

			std::uint32_t mul_ovf = RefAig::kFalse;
			const RefBv   prod    = RefBvMulWithOvf(aig, q, b, w, mul_ovf);
			std::uint32_t cout = 0, cmsb = 0;
			const RefBv   sum = RefBvAdd(aig, prod.bits.data(), r, w, false, RefAig::kFalse, cout, cmsb);
			const std::uint32_t no_ovf = aig.And(mul_ovf ^ 1u, cout ^ 1u);
			const std::uint32_t ax_mul = aig.Or(b_zero, aig.And(no_ovf, RefBvEq(aig, sum.bits.data(), a, w)));

			trusted_roots.Insert(ax_zero);
			trusted_roots.Insert(ax_rem);
			trusted_roots.Insert(ax_mul);
		}

		bool BuildRefUdivOrSdiv(
			RefAig&                                                  aig,
			std::uint32_t                                            ni,
			bool                                                     is_signed,
			const std::uint32_t*                                     a,
			const std::uint32_t*                                     b,
			std::uint32_t                                            w,
			const std::vector<const SmtBvDivAuxBinding*>&            div_by_node,
			const std::vector<std::uint32_t>&                        sat_to_ref,
			FlatU32Set&                                              trusted_roots,
			RefBv&                                                   quot_out,
			RefBv&                                                   rem_out,
			std::string&                                             error_out
		)
		{
			auto make_aux_bv = [&](const std::vector<std::uint32_t>& svs) -> RefBv
			{
				RefBv v;
				v.len = w;
				for (std::uint32_t i = 0; i < w; ++i)
					v[i] = (svs[i] == kEmptySlot) ? aig.NewInput() : sat_to_ref[svs[i]];
				return v;
			};

			auto do_udiv = [&](const std::uint32_t* ua, const std::uint32_t* ub, RefBv& uq,
			                   RefBv& ur) -> bool
			{
				bool          b_const = true;
				std::uint32_t ones    = 0;
				std::uint32_t one_bit = 0;
				for (std::uint32_t i = 0; i < w; ++i)
				{
					if (ub[i] == RefAig::kTrue)
					{
						++ones;
						one_bit = i;
					}
					else if (ub[i] != RefAig::kFalse)
					{
						b_const = false;
						break;
					}
				}
				if (b_const && ones == 1u)
				{
					uq.assign(w, RefAig::kFalse);
					ur.assign(w, RefAig::kFalse);
					for (std::uint32_t i = 0; i < w; ++i)
					{
						if (i + one_bit < w)
							uq[i] = ua[i + one_bit];
						if (i < one_bit)
							ur[i] = ua[i];
					}
					return true;
				}
				const SmtBvDivAuxBinding* const db =
					ni < div_by_node.size() ? div_by_node[ni] : nullptr;
				if (db == nullptr || db->width != w || db->is_signed != is_signed)
				{
					error_out = "BV proof checker: missing or mismatched div aux binding for node "
					          + std::to_string(ni);
					return false;
				}
				uq = make_aux_bv(db->uq_sat_vars);
				ur = make_aux_bv(db->ur_sat_vars);
				BuildRefUdivAxioms(aig, ua, ub, uq.bits.data(), ur.bits.data(), w, trusted_roots);
				return true;
			};

			if (!is_signed)
				return do_udiv(a, b, quot_out, rem_out);

			const std::uint32_t sa    = a[w - 1u];
			const std::uint32_t sb    = b[w - 1u];
			const RefBv         neg_a = RefBvNeg(aig, a, w);
			const RefBv         neg_b = RefBvNeg(aig, b, w);
			RefBv               abs_a, abs_b;
			abs_a.len = w;
			abs_b.len = w;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				abs_a[i] = aig.Ite(sa, neg_a[i], a[i]);
				abs_b[i] = aig.Ite(sb, neg_b[i], b[i]);
			}
			RefBv uq, ur;
			if (!do_udiv(abs_a.bits.data(), abs_b.bits.data(), uq, ur))
				return false;
			const std::uint32_t neg_q = aig.Xor(sa, sb);
			const RefBv         nq    = RefBvNeg(aig, uq.bits.data(), w);
			const RefBv         nr    = RefBvNeg(aig, ur.bits.data(), w);
			quot_out.len              = w;
			rem_out.len               = w;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				quot_out[i] = aig.Ite(neg_q, nq[i], uq[i]);
				rem_out[i]  = aig.Ite(sa, nr[i], ur[i]);
			}
			std::uint32_t b_nz = RefAig::kFalse;
			for (std::uint32_t i = 0; i < w; ++i)
				b_nz = aig.Or(b_nz, b[i]);
			const RefBv   sprod = RefBvMul(aig, quot_out.bits.data(), b, w);
			std::uint32_t co = 0, cm = 0;
			const RefBv   ssum =
				RefBvAdd(aig, sprod.bits.data(), rem_out.bits.data(), w, false, RefAig::kFalse, co, cm);
			const std::uint32_t ax_s = aig.Or(b_nz ^ 1u, RefBvEq(aig, ssum.bits.data(), a, w));
			trusted_roots.Insert(ax_s);
			return true;
		}

		bool VerifyBvRupOnCanonQuery(
			const SmtQuery&             q,
			std::uint64_t               expected_vc_hash,
			const KernelRupCertificate& rup_cert,
			const SmtProofBinding&      binding,
			std::string&                error_out
		)
		{
			if (binding.kind != SmtProofBindingKind::BvAig)
			{
				error_out = "BV proof checker: expected BvAig proof binding";
				return false;
			}
			if (q.Goal() == kInvalidSmtExpr || q.Goal() >= q.Exprs().size())
			{
				error_out = "BV proof checker: invalid query goal";
				return false;
			}
			if (binding.var_sat_vars.size() != q.Vars().size())
			{
				error_out = "BV proof checker: var_sat_vars count mismatch with query";
				return false;
			}

			// Validate SAT variable count BEFORE constructing RefAig (fixes F02 OOM on huge num_vars!).
			if (rup_cert.num_vars == 0u || rup_cert.num_vars > 524288u)
			{
				error_out = "AIG proof checker: invalid RUP num_vars";
				return false;
			}
			const std::size_t aig_hint = std::min<std::size_t>(
				rup_cert.num_vars, rup_cert.initial_clauses.size() + 64u
			);
			RefAig          aig(aig_hint);
			ParsedSolverAig parsed;
			if (!ParseAndVerifySolverAigCnf(rup_cert, aig, parsed, error_out))
				return false;

			const std::uint32_t       n_sat = rup_cert.num_vars;
			std::vector<std::uint8_t> seen_input(n_sat, 0u);

			auto claim_input = [&](std::uint32_t sv, std::uint32_t& out_ref) -> bool
			{
				if (sv == kEmptySlot)
				{
					out_ref = aig.NewInput();
					if (aig.Overflowed())
					{
						error_out = "BV proof checker: reference AIG node capacity exceeded";
						return false;
					}
					return true;
				}
				if (sv == 0u || sv >= n_sat || parsed.is_gate[sv] || seen_input[sv])
				{
					error_out = "BV proof checker: invalid, gate-constrained, or aliased input SAT variable";
					return false;
				}
				seen_input[sv] = 1u;
				out_ref        = parsed.sat_to_ref[sv];
				return true;
			};

			BvPool var_bvs(q.Vars().size());
			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
			{
				const SmtSortKind sk = VarSortKind(q, static_cast<SmtVarId>(vi));
				std::uint32_t     w  = 0;
				if (sk == SmtSortKind::Bool)
					w = 1u;
				else if (sk == SmtSortKind::BitVec)
					w = VarBvWidth(q, static_cast<SmtVarId>(vi));
				else
				{
					error_out = "BV proof checker: query contains non-Bool/BV variable";
					return false;
				}
				if (w == 0u || w > 128u || binding.var_sat_vars[vi].size() != w)
				{
					error_out = "BV proof checker: variable bit-width mismatch in binding";
					return false;
				}
				RefBv vbv;
				vbv.len = w;
				for (std::uint32_t b = 0; b < w; ++b)
					if (!claim_input(binding.var_sat_vars[vi][b], vbv[b]))
						return false;
				var_bvs.Set(static_cast<std::uint32_t>(vi), vbv);
			}

			const std::size_t                       n_expr = q.Exprs().size();
			std::vector<const SmtBvDivAuxBinding*>  div_by_node(n_expr, nullptr);
			for (const SmtBvDivAuxBinding& db: binding.div_aux)
			{
				if (db.node_id >= n_expr || db.width == 0u || db.width > 128u
				    || db.uq_sat_vars.size() != db.width || db.ur_sat_vars.size() != db.width
				    || div_by_node[db.node_id] != nullptr)
				{
					error_out = "BV proof checker: invalid or duplicate div aux binding";
					return false;
				}
				const SmtExprKind k     = q.Exprs()[db.node_id].kind;
				const bool        ok_op =
					db.is_signed ? (k == SmtExprKind::BvSDiv || k == SmtExprKind::BvSRem)
					             : (k == SmtExprKind::BvUDiv || k == SmtExprKind::BvURem);
				if (!ok_op || NodeBvWidth(q, db.node_id) != db.width)
				{
					error_out = "BV proof checker: div aux binding does not match query division node";
					return false;
				}
				for (std::uint32_t sv: db.uq_sat_vars)
				{
					std::uint32_t tmp = 0;
					if (!claim_input(sv, tmp))
						return false;
				}
				for (std::uint32_t sv: db.ur_sat_vars)
				{
					std::uint32_t tmp = 0;
					if (!claim_input(sv, tmp))
						return false;
				}
				div_by_node[db.node_id] = &db;
			}

			BvPool                     node_bv(n_expr);
			std::vector<std::uint32_t> node_bool(n_expr, RefAig::kFalse);
			FlatU32Set                 trusted_roots(q.Premises().size() + binding.div_aux.size() * 4u + 16u);

			// O(1) open-addressed BV division cache with flat pooled bit-vector storage (fixes F13!).
			struct DivCacheEntry
			{
				std::uint64_t hash      = 0u;
				std::uint32_t pool_off  = 0u;  // layout in div_lit_pool: [a(w), b(w), q(w), r(w)]
				std::uint16_t w         = 0u;
				std::uint8_t  is_signed = 0u;
			};
			std::vector<std::uint32_t> div_lit_pool;
			std::vector<DivCacheEntry> div_entries;
			std::vector<std::uint32_t> div_ht;  // entry_idx + 1, 0 = empty (lazy-allocated on first div!)
			std::size_t                div_ht_mask = 0u;
			auto hash_div_key = [](bool is_sgn, const std::uint32_t* a, const std::uint32_t* b,
			                       std::uint32_t w) noexcept -> std::uint64_t
			{
				std::uint64_t h = SplitMix64((static_cast<std::uint64_t>(w) << 1u) | (is_sgn ? 1u : 0u));
				for (std::uint32_t i = 0; i < w; ++i)
					h = SplitMix64(h ^ ((static_cast<std::uint64_t>(a[i]) << 32u) | b[i]));
				return h;
			};
			auto div_cache_find = [&](std::uint64_t dh, bool is_sgn, const std::uint32_t* a,
			                          const std::uint32_t* b, std::uint32_t w) noexcept -> const DivCacheEntry*
			{
				if (div_ht.empty())
					return nullptr;
				std::size_t h = static_cast<std::size_t>(dh) & div_ht_mask;
				for (;;)
				{
					const std::uint32_t idx1 = div_ht[h];
					if (idx1 == 0u)
						return nullptr;
					const DivCacheEntry& de = div_entries[idx1 - 1u];
					if (de.hash == dh && de.w == w && (de.is_signed != 0u) == is_sgn)
					{
						const std::uint32_t* const p = div_lit_pool.data() + de.pool_off;
						if (std::memcmp(p, a, w * sizeof(std::uint32_t)) == 0
						    && std::memcmp(p + w, b, w * sizeof(std::uint32_t)) == 0)
							return &de;
					}
					h = (h + 1u) & div_ht_mask;
				}
			};
			auto div_cache_insert = [&](std::uint64_t dh, bool is_sgn, const std::uint32_t* a,
			                            const std::uint32_t* b, const RefBv& qv, const RefBv& rv,
			                            std::uint32_t w)
			{
				if (div_ht.empty())
				{
					div_ht.assign(64u, 0u);
					div_ht_mask = 63u;
				}
				else if ((div_entries.size() + 1u) * 10u >= div_ht.size() * 7u)
				{
					const std::size_t          nc = div_ht.size() * 2u;
					std::vector<std::uint32_t> next(nc, 0u);
					const std::size_t          nm = nc - 1u;
					for (std::uint32_t ei = 0; ei < div_entries.size(); ++ei)
					{
						std::size_t h = static_cast<std::size_t>(div_entries[ei].hash) & nm;
						while (next[h] != 0u)
							h = (h + 1u) & nm;
						next[h] = ei + 1u;
					}
					div_ht.swap(next);
					div_ht_mask = nm;
				}
				const std::uint32_t off = static_cast<std::uint32_t>(div_lit_pool.size());
				div_lit_pool.resize(off + 4u * w);
				std::memcpy(div_lit_pool.data() + off, a, w * sizeof(std::uint32_t));
				std::memcpy(div_lit_pool.data() + off + w, b, w * sizeof(std::uint32_t));
				std::memcpy(div_lit_pool.data() + off + 2u * w, qv.bits.data(), w * sizeof(std::uint32_t));
				std::memcpy(div_lit_pool.data() + off + 3u * w, rv.bits.data(), w * sizeof(std::uint32_t));
				const std::uint32_t ei = static_cast<std::uint32_t>(div_entries.size());
				div_entries.push_back(
					DivCacheEntry{dh, off, static_cast<std::uint16_t>(w), static_cast<std::uint8_t>(is_sgn ? 1u : 0u)}
				);
				std::size_t h = static_cast<std::size_t>(dh) & div_ht_mask;
				while (div_ht[h] != 0u)
					h = (h + 1u) & div_ht_mask;
				div_ht[h] = ei + 1u;
			};

			for (std::uint32_t ni = 0; ni < n_expr; ++ni)
			{
				const SmtExpr&    e  = q.Exprs()[ni];
				const SmtSortKind sk = NodeSortKind(q, ni);
				if (e.kind == SmtExprKind::BoolConst)
				{
					node_bool[ni] = e.bool_val ? RefAig::kTrue : RefAig::kFalse;
					continue;
				}
				if (e.kind == SmtExprKind::BvConst)
				{
					const std::uint32_t w = NodeBvWidth(q, ni);
					if (w == 0u || w > 128u)
						return false;
					node_bv.Set(ni, RefBvConst(w, e.bv_value & BvMask(w)));
					continue;
				}
				if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= q.Vars().size())
						return false;
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = var_bvs.Data(e.var)[0];
					else
						node_bv.Set(ni, var_bvs.Load(e.var));
					continue;
				}
				if (e.kind == SmtExprKind::Not)
				{
					if (e.a >= ni)
						return false;
					node_bool[ni] = node_bool[e.a] ^ 1u;
					continue;
				}
				if (e.kind == SmtExprKind::And || e.kind == SmtExprKind::Or
				    || e.kind == SmtExprKind::Xor || e.kind == SmtExprKind::Implies)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					if (e.kind == SmtExprKind::And)
						node_bool[ni] = aig.And(node_bool[e.a], node_bool[e.b]);
					else if (e.kind == SmtExprKind::Or)
						node_bool[ni] = aig.Or(node_bool[e.a], node_bool[e.b]);
					else if (e.kind == SmtExprKind::Xor)
						node_bool[ni] = aig.Xor(node_bool[e.a], node_bool[e.b]);
					else
						node_bool[ni] = aig.Or(node_bool[e.a] ^ 1u, node_bool[e.b]);
					continue;
				}
				if (e.kind == SmtExprKind::Eq || e.kind == SmtExprKind::Ne)
				{
					if (e.a >= ni || e.b >= ni || q.ExprSort(e.a) != q.ExprSort(e.b))
						return false;
					const SmtSortKind ask = NodeSortKind(q, e.a);
					if (ask != SmtSortKind::Bool
					    && (ask != SmtSortKind::BitVec || node_bv.Width(e.a) == 0u
					        || node_bv.Width(e.a) != node_bv.Width(e.b)))
						return false;
					const std::uint32_t eq =
						(ask == SmtSortKind::Bool)
							? aig.Iff(node_bool[e.a], node_bool[e.b])
							: RefBvEq(aig, node_bv.Data(e.a), node_bv.Data(e.b), node_bv.Width(e.a));
					node_bool[ni] = (e.kind == SmtExprKind::Eq) ? eq : (eq ^ 1u);
					continue;
				}
				if (e.kind == SmtExprKind::Ite)
				{
					if (e.a >= ni || e.b >= ni || e.c >= ni
					    || NodeSortKind(q, e.a) != SmtSortKind::Bool
					    || q.ExprSort(e.b) != q.ExprSort(e.c) || q.ExprSort(e.b) != q.ExprSort(ni))
						return false;
					const std::uint32_t cond = node_bool[e.a];
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = aig.Ite(cond, node_bool[e.b], node_bool[e.c]);
					else
					{
						const std::uint32_t w = node_bv.Width(e.b);
						if (w == 0u || w != node_bv.Width(e.c))
							return false;
						const std::uint32_t* tb = node_bv.Data(e.b);
						const std::uint32_t* fb = node_bv.Data(e.c);
						RefBv                out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = aig.Ite(cond, tb[i], fb[i]);
						node_bv.Set(ni, out_bv);
					}
					continue;
				}
				// Unary BV ops
				if (e.kind == SmtExprKind::BvNot || e.kind == SmtExprKind::BvNeg
				    || e.kind == SmtExprKind::BvZExt || e.kind == SmtExprKind::BvSExt
				    || e.kind == SmtExprKind::BvTrunc || e.kind == SmtExprKind::BvExtract
				    || e.kind == SmtExprKind::BvPopcount || e.kind == SmtExprKind::BvBswap
				    || e.kind == SmtExprKind::BvCtlz || e.kind == SmtExprKind::BvCttz)
				{
					if (e.a >= ni || NodeSortKind(q, e.a) != SmtSortKind::BitVec)
						return false;
					const std::uint32_t  aw = node_bv.Width(e.a);
					const std::uint32_t* a  = node_bv.Data(e.a);
					const std::uint32_t  w  = NodeBvWidth(q, ni);
					if (w == 0u || w > 128u || aw == 0u)
						return false;
					if (e.kind == SmtExprKind::BvNot)
					{
						if (aw != w)
							return false;
						RefBv out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = a[i] ^ 1u;
						node_bv.Set(ni, out_bv);
					}
					else if (e.kind == SmtExprKind::BvNeg)
					{
						if (aw != w)
							return false;
						node_bv.Set(ni, RefBvNeg(aig, a, w));
					}
					else if (e.kind == SmtExprKind::BvZExt || e.kind == SmtExprKind::BvTrunc)
					{
						if ((e.kind == SmtExprKind::BvZExt && w < aw)
						    || (e.kind == SmtExprKind::BvTrunc && w > aw))
							return false;
						RefBv out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = i < aw ? a[i] : RefAig::kFalse;
						node_bv.Set(ni, out_bv);
					}
					else if (e.kind == SmtExprKind::BvSExt)
					{
						if (w < aw)
							return false;
						const std::uint32_t sgn = a[aw - 1u];
						RefBv               out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = i < aw ? a[i] : sgn;
						node_bv.Set(ni, out_bv);
					}
					else if (e.kind == SmtExprKind::BvExtract)
					{
						if (e.lo > e.hi || e.hi >= aw || (e.hi - e.lo + 1u) != w)
							return false;
						RefBv out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = a[e.lo + i];
						node_bv.Set(ni, out_bv);
					}
					else
					{
						if (aw != w)
							return false;
						node_bv.Set(ni, RefBvBitmanip(aig, e.kind, a, w));
					}
					continue;
				}
				// Binary BV ops & predicates
				if (e.a >= ni || e.b >= ni || NodeSortKind(q, e.a) != SmtSortKind::BitVec
				    || NodeSortKind(q, e.b) != SmtSortKind::BitVec)
					return false;
				const std::uint32_t  aw = node_bv.Width(e.a);
				const std::uint32_t  bw = node_bv.Width(e.b);
				const std::uint32_t* a  = node_bv.Data(e.a);
				const std::uint32_t* b  = node_bv.Data(e.b);
				if (aw == 0u || bw == 0u)
					return false;
				if (e.kind != SmtExprKind::BvConcat && aw != bw)
					return false;
				if (sk == SmtSortKind::Bool)
				{
					if (e.kind == SmtExprKind::BvULt || e.kind == SmtExprKind::BvUSubOvf)
						node_bool[ni] = RefBvLt(aig, a, b, aw, false);
					else if (e.kind == SmtExprKind::BvULe)
						node_bool[ni] = RefBvLt(aig, b, a, aw, false) ^ 1u;
					else if (e.kind == SmtExprKind::BvSLt)
						node_bool[ni] = RefBvLt(aig, a, b, aw, true);
					else if (e.kind == SmtExprKind::BvSLe)
						node_bool[ni] = RefBvLt(aig, b, a, aw, true) ^ 1u;
					else if (e.kind == SmtExprKind::BvUAddOvf || e.kind == SmtExprKind::BvSAddOvf
					         || e.kind == SmtExprKind::BvSSubOvf)
					{
						const bool    is_sub = (e.kind == SmtExprKind::BvSSubOvf);
						std::uint32_t cout = 0, cmsb = 0;
						(void)RefBvAdd(
							aig, a, b, aw, is_sub, is_sub ? RefAig::kTrue : RefAig::kFalse, cout, cmsb
						);
						node_bool[ni] = (e.kind == SmtExprKind::BvUAddOvf)
						                  ? cout
						                  : aig.Xor(cout, cmsb);
					}
					else if (e.kind == SmtExprKind::BvUMulOvf)
						node_bool[ni] = RefBvMulOvfFull(aig, a, b, aw, false);
					else if (e.kind == SmtExprKind::BvSMulOvf)
						node_bool[ni] = RefBvMulOvfFull(aig, a, b, aw, true);
					else
					{
						error_out = "BV proof checker: unsupported BV predicate opcode";
						return false;
					}
					continue;
				}
				const std::uint32_t w = NodeBvWidth(q, ni);
				if (w == 0u || w > 128u)
					return false;
				if (e.kind != SmtExprKind::BvConcat && aw != w)
					return false;
				if (e.kind == SmtExprKind::BvConcat && aw + bw != w)
					return false;
				if (e.kind == SmtExprKind::BvAnd || e.kind == SmtExprKind::BvOr
				    || e.kind == SmtExprKind::BvXor)
				{
					RefBv out_bv;
					out_bv.len = w;
					for (std::uint32_t i = 0; i < w; ++i)
					{
						if (e.kind == SmtExprKind::BvAnd)
							out_bv[i] = aig.And(a[i], b[i]);
						else if (e.kind == SmtExprKind::BvOr)
							out_bv[i] = aig.Or(a[i], b[i]);
						else
							out_bv[i] = aig.Xor(a[i], b[i]);
					}
					node_bv.Set(ni, out_bv);
				}
				else if (e.kind == SmtExprKind::BvAdd || e.kind == SmtExprKind::BvSub)
				{
					const bool    is_sub = (e.kind == SmtExprKind::BvSub);
					std::uint32_t co = 0, cm = 0;
					node_bv.Set(
						ni,
						RefBvAdd(
							aig, a, b, w, is_sub, is_sub ? RefAig::kTrue : RefAig::kFalse, co, cm
						)
					);
				}
				else if (e.kind == SmtExprKind::BvMul)
					node_bv.Set(ni, RefBvMul(aig, a, b, w));
				else if (e.kind == SmtExprKind::BvUDiv || e.kind == SmtExprKind::BvURem
				         || e.kind == SmtExprKind::BvSDiv || e.kind == SmtExprKind::BvSRem)
				{
					const bool          is_sgn =
						(e.kind == SmtExprKind::BvSDiv || e.kind == SmtExprKind::BvSRem);
					const bool          want_r =
						(e.kind == SmtExprKind::BvURem || e.kind == SmtExprKind::BvSRem);
					const std::uint64_t        dh = hash_div_key(is_sgn, a, b, w);
					const DivCacheEntry* const hit = div_cache_find(dh, is_sgn, a, b, w);
					if (hit != nullptr)
					{
						const std::uint32_t* const res_ptr =
							div_lit_pool.data() + hit->pool_off + (want_r ? 3u * w : 2u * w);
						RefBv res_bv;
						res_bv.len = w;
						std::memcpy(res_bv.bits.data(), res_ptr, w * sizeof(std::uint32_t));
						node_bv.Set(ni, res_bv);
					}
					else
					{
						RefBv qv, rv;
						if (!BuildRefUdivOrSdiv(
								aig, ni, is_sgn, a, b, w, div_by_node, parsed.sat_to_ref,
								trusted_roots, qv, rv, error_out
							))
							return false;
						div_cache_insert(dh, is_sgn, a, b, qv, rv, w);
						node_bv.Set(ni, want_r ? rv : qv);
					}
				}
				else if (e.kind == SmtExprKind::BvShl)
					node_bv.Set(ni, RefBvShift(aig, a, aw, b, bw, 0u));
				else if (e.kind == SmtExprKind::BvLShr)
					node_bv.Set(ni, RefBvShift(aig, a, aw, b, bw, 1u));
				else if (e.kind == SmtExprKind::BvAShr)
					node_bv.Set(ni, RefBvShift(aig, a, aw, b, bw, 2u));
				else if (e.kind == SmtExprKind::BvConcat)
				{
					RefBv out_bv;
					out_bv.len = w;
					for (std::uint32_t i = 0; i < w; ++i)
						out_bv[i] = (i < bw) ? b[i] : a[i - bw];
					node_bv.Set(ni, out_bv);
				}
				else
				{
					error_out = "BV proof checker: unsupported BV binary opcode";
					return false;
				}
				if (aig.Overflowed())
				{
					error_out = "BV proof checker: reference AIG node capacity exceeded";
					return false;
				}
			}
			if (aig.Overflowed())
			{
				error_out = "BV proof checker: reference AIG node capacity exceeded";
				return false;
			}

			for (SmtExprId p: q.Premises())
			{
				if (p >= q.Exprs().size() || NodeSortKind(q, p) != SmtSortKind::Bool)
					return false;
				trusted_roots.Insert(node_bool[p]);
			}
			if (q.Goal() >= q.Exprs().size() || NodeSortKind(q, q.Goal()) != SmtSortKind::Bool)
				return false;
			trusted_roots.Insert(node_bool[q.Goal()] ^ 1u);

			for (std::uint32_t ur: parsed.unit_roots)
			{
				if (ur == RefAig::kTrue)
					continue;
				if (!trusted_roots.Contains(ur))
				{
					error_out = "BV proof checker: RUP initial unit root does not match any premise, negated goal, or division axiom of the query";
					return false;
				}
			}

			return VerifyRupCertificateBound(rup_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 3. Bounded-Int-via-BV RUP Verifier (BIND_INT_VIA_BV)
		// =====================================================================

		struct IntVarBound
		{
			bool        has_lo = false;
			bool        has_hi = false;
			CheckBigInt lo;
			CheckBigInt hi;
		};

		// Extract strictly sound top-level single-variable bounds implied by `q` (type bounds +
		// top-level conjuncts in premises & negated goal).
		// Uses a single bottom-up topological pass for `SimpleLin` (O(N), zero recursion, order-
		// independent) and an iterative visited-set traversal for top-level conjunctions.
		void ExtractSoundTopLevelIntBounds(const SmtQuery& q, std::vector<IntVarBound>& bounds)
		{
			const std::size_t n_vars = q.Vars().size();
			const std::size_t n_expr = q.Exprs().size();
			bounds.assign(n_vars, IntVarBound{});
			for (std::size_t vi = 0; vi < n_vars; ++vi)
			{
				const SmtVarDecl& d = q.Vars()[vi];
				if (VarSortKind(q, static_cast<SmtVarId>(vi)) == SmtSortKind::Bool)
				{
					bounds[vi].has_lo = true;
					bounds[vi].has_hi = true;
					bounds[vi].lo     = CheckBigInt::FromI128(0);
					bounds[vi].hi     = CheckBigInt::FromI128(1);
					continue;
				}
				if (VarHasBoundedMin(d))
				{
					bounds[vi].has_lo = true;
					bounds[vi].lo     = CheckBigInt::FromI128(VarMinValue(d));
				}
				if (VarHasBoundedMax(d))
				{
					bounds[vi].has_hi = true;
					bounds[vi].hi     = CheckBigInt::FromI128(VarMaxValue(d));
				}
			}

			auto tighten_lo = [&](std::uint32_t vi, const CheckBigInt& v)
			{
				if (!bounds[vi].has_lo || v > bounds[vi].lo)
				{
					bounds[vi].has_lo = true;
					bounds[vi].lo     = v;
				}
			};
			auto tighten_hi = [&](std::uint32_t vi, const CheckBigInt& v)
			{
				if (!bounds[vi].has_hi || v < bounds[vi].hi)
				{
					bounds[vi].has_hi = true;
					bounds[vi].hi     = v;
				}
			};

			// Single bottom-up pass: compute `coeff * var + const` for every DAG node once (O(N),
			// completely immune to premise-order / depth-dependent memoization artifacts!).
			struct SimpleLin
			{
				bool          ok    = false;
				bool          has_v = false;
				std::uint32_t var   = 0;
				SmtInt128     coeff = 0;
				SmtInt128     cnst  = 0;
			};
			std::vector<SimpleLin> lin(n_expr);
			for (std::size_t ni = 0; ni < n_expr; ++ni)
			{
				const SmtExpr& e = q.Exprs()[ni];
				SimpleLin      r;
				if (e.kind == SmtExprKind::IntConst)
				{
					r.ok   = true;
					r.cnst = e.int_value;
				}
				else if (e.kind == SmtExprKind::Var)
				{
					if (e.var < n_vars && VarSortKind(q, e.var) == SmtSortKind::Int)
					{
						r.ok    = true;
						r.has_v = true;
						r.var   = e.var;
						r.coeff = 1;
					}
				}
				else if (e.kind == SmtExprKind::Neg)
				{
					if (e.a < ni && lin[e.a].ok)
					{
						SimpleLin a = lin[e.a];
						if (CheckedNeg128(a.coeff, a.coeff) && CheckedNeg128(a.cnst, a.cnst))
							r = a;
					}
				}
				else if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					if (e.a < ni && e.b < ni && lin[e.a].ok && lin[e.b].ok)
					{
						SimpleLin a = lin[e.a];
						SimpleLin b = lin[e.b];
						bool      ok_b = true;
						if (e.kind == SmtExprKind::Sub)
							ok_b = CheckedNeg128(b.coeff, b.coeff) && CheckedNeg128(b.cnst, b.cnst);
						if (ok_b && !(a.has_v && b.has_v && a.var != b.var))
						{
							SmtInt128 nc = 0, nco = 0;
							if (CheckedAdd128(a.cnst, b.cnst, nc))
							{
								if (a.has_v && b.has_v)
								{
									if (CheckedAdd128(a.coeff, b.coeff, nco))
									{
										r.has_v = (nco != 0);
										r.var   = a.var;
										r.coeff = nco;
										r.cnst  = nc;
										r.ok    = true;
									}
								}
								else if (a.has_v)
								{
									r.has_v = true;
									r.var   = a.var;
									r.coeff = a.coeff;
									r.cnst  = nc;
									r.ok    = true;
								}
								else if (b.has_v)
								{
									r.has_v = true;
									r.var   = b.var;
									r.coeff = b.coeff;
									r.cnst  = nc;
									r.ok    = true;
								}
								else
								{
									r.cnst = nc;
									r.ok   = true;
								}
							}
						}
					}
				}
				else if (e.kind == SmtExprKind::Mul)
				{
					if (e.a < ni && e.b < ni && lin[e.a].ok && lin[e.b].ok
					    && !(lin[e.a].has_v && lin[e.b].has_v))
					{
						SimpleLin a = lin[e.a];
						SimpleLin b = lin[e.b];
						if (!a.has_v)
							std::swap(a, b);
						if (CheckedMul128(a.coeff, b.cnst, r.coeff)
						    && CheckedMul128(a.cnst, b.cnst, r.cnst))
						{
							r.has_v = a.has_v && (r.coeff != 0);
							r.var   = a.var;
							r.ok    = true;
						}
					}
				}
				lin[ni] = r;
			}

			auto apply_le = [&](const SimpleLin& a, const SimpleLin& b, SmtInt128 extra_rhs)
			{
				if (!a.ok || !b.ok)
					return;
				SmtInt128 bcoeff = 0, bcnst = 0;
				if (!CheckedNeg128(b.coeff, bcoeff) || !CheckedNeg128(b.cnst, bcnst))
					return;
				if (a.has_v && b.has_v && a.var != b.var)
					return;
				const std::uint32_t v = a.has_v ? a.var : b.var;
				SmtInt128           c = 0;
				if (a.has_v && b.has_v)
				{
					if (!CheckedAdd128(a.coeff, bcoeff, c))
						return;
				}
				else if (a.has_v)
					c = a.coeff;
				else if (b.has_v)
					c = bcoeff;
				if (c == 0)
					return;
				SmtInt128 dcnst = 0, neg_d = 0, rhs = 0;
				if (!CheckedAdd128(a.cnst, bcnst, dcnst) || !CheckedNeg128(dcnst, neg_d)
				    || !CheckedAdd128(neg_d, extra_rhs, rhs))
					return;
				if (c > 0)
					tighten_hi(v, CheckBigInt::FromI128(FloorDivPos128(rhs, c)));
				else
				{
					SmtInt128 pc = 0, nrhs = 0;
					if (CheckedNeg128(c, pc) && CheckedNeg128(rhs, nrhs))
						tighten_lo(v, CheckBigInt::FromI128(CeilDivPos128(nrhs, pc)));
				}
			};

			// Multi-source FIFO BFS top-level conjunction collector (fixes F06 premise-order bug!).
			// Seeding ALL premises and negated goal at depth 48 guarantees every node is first
			// popped at its maximum remaining depth -> O(V) single visit, 100% order-independent!
			std::vector<std::uint8_t> visited(n_expr * 2u, 0u);
			struct ConjFrame
			{
				SmtExprId eid;
				bool      neg;
				unsigned  depth;
			};
			std::vector<ConjFrame> bfs;
			bfs.reserve(q.Premises().size() + 32u);
			auto enqueue = [&](SmtExprId eid, bool neg, unsigned depth)
			{
				if (depth == 0u || eid >= n_expr)
					return;
				const std::size_t vidx =
					(static_cast<std::size_t>(eid) << 1u) | (neg ? 1u : 0u);
				if (visited[vidx])
					return;
				visited[vidx] = 1u;
				bfs.push_back({eid, neg, depth});
			};
			for (SmtExprId p: q.Premises())
				enqueue(p, false, 48u);
			enqueue(q.Goal(), true, 48u);

			std::uint32_t conj_budget = 65536u;
			for (std::size_t qi = 0; qi < bfs.size() && conj_budget > 0u; ++qi)
			{
				const ConjFrame f = bfs[qi];
				--conj_budget;
				const SmtExpr& e = q.Exprs()[f.eid];
				if (e.kind == SmtExprKind::Not)
				{
					enqueue(e.a, !f.neg, f.depth - 1u);
					continue;
				}
				if (e.kind == SmtExprKind::And && !f.neg)
				{
					enqueue(e.a, false, f.depth - 1u);
					enqueue(e.b, false, f.depth - 1u);
					continue;
				}
				if (e.kind == SmtExprKind::Or && f.neg)
				{
					enqueue(e.a, true, f.depth - 1u);
					enqueue(e.b, true, f.depth - 1u);
					continue;
				}
				if (e.kind == SmtExprKind::Implies && f.neg)
				{
					enqueue(e.a, false, f.depth - 1u);
					enqueue(e.b, true, f.depth - 1u);
					continue;
				}
				if (e.kind == SmtExprKind::Eq || e.kind == SmtExprKind::Ne
				    || e.kind == SmtExprKind::Lt || e.kind == SmtExprKind::Le
				    || e.kind == SmtExprKind::Gt || e.kind == SmtExprKind::Ge)
				{
					if (NodeSortKind(q, e.a) != SmtSortKind::Int)
						continue;
					SmtExprKind eff = e.kind;
					if (f.neg)
					{
						if (eff == SmtExprKind::Eq)
							eff = SmtExprKind::Ne;
						else if (eff == SmtExprKind::Ne)
							eff = SmtExprKind::Eq;
						else if (eff == SmtExprKind::Lt)
							eff = SmtExprKind::Ge;
						else if (eff == SmtExprKind::Le)
							eff = SmtExprKind::Gt;
						else if (eff == SmtExprKind::Gt)
							eff = SmtExprKind::Le;
						else
							eff = SmtExprKind::Lt;
					}
					const SimpleLin& la = lin[e.a];
					const SimpleLin& lb = lin[e.b];
					if (eff == SmtExprKind::Le)
						apply_le(la, lb, 0);
					else if (eff == SmtExprKind::Lt)
						apply_le(la, lb, -1);
					else if (eff == SmtExprKind::Ge)
						apply_le(lb, la, 0);
					else if (eff == SmtExprKind::Gt)
						apply_le(lb, la, -1);
					else if (eff == SmtExprKind::Eq)
					{
						apply_le(la, lb, 0);
						apply_le(lb, la, 0);
					}
				}
			}
		}

		bool VerifyIntViaBvRupOnCanonQuery(
			const SmtQuery&             q,
			std::uint64_t               expected_vc_hash,
			const KernelRupCertificate& rup_cert,
			const SmtProofBinding&      binding,
			std::string&                error_out
		)
		{
			if (binding.kind != SmtProofBindingKind::IntViaBv)
			{
				error_out = "IntViaBv proof checker: expected IntViaBv proof binding";
				return false;
			}
			const std::uint32_t w          = binding.int_bv_width;
			const bool          use_signed = binding.int_bv_signed;
			if (w == 0u || w > 128u || binding.var_sat_vars.size() != q.Vars().size()
			    || binding.int_bv_bounds.size() != q.Vars().size())
			{
				error_out = "IntViaBv proof checker: invalid width or variable binding sizes";
				return false;
			}

			std::vector<IntVarBound> verified_bounds;
			ExtractSoundTopLevelIntBounds(q, verified_bounds);

			std::vector<CheckBigInt> claimed_lo(q.Vars().size());
			std::vector<CheckBigInt> claimed_hi(q.Vars().size());
			CheckBigInt              g_min, g_max;
			bool                     has_any = false;

			auto decode_bound = [&](SmtUInt128 raw) noexcept -> CheckBigInt
			{
				return use_signed ? CheckBigInt::FromI128(static_cast<SmtInt128>(raw))
				                  : CheckBigInt::FromU128(raw);
			};

			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
			{
				const SmtSortKind sk = VarSortKind(q, static_cast<SmtVarId>(vi));
				if (sk == SmtSortKind::Bool)
					continue;
				if (sk != SmtSortKind::Int)
				{
					error_out = "IntViaBv proof checker: non-Bool/Int variable in query";
					return false;
				}
				if (!verified_bounds[vi].has_lo || !verified_bounds[vi].has_hi)
				{
					error_out = "IntViaBv proof checker: unbounded Int variable cannot be bit-blasted soundly";
					return false;
				}
				claimed_lo[vi] = decode_bound(binding.int_bv_bounds[vi].first);
				claimed_hi[vi] = decode_bound(binding.int_bv_bounds[vi].second);
				if (claimed_lo[vi] > claimed_hi[vi])
				{
					error_out = "IntViaBv proof checker: empty claimed variable interval";
					return false;
				}
				if (claimed_lo[vi] > verified_bounds[vi].lo
				    || claimed_hi[vi] < verified_bounds[vi].hi)
				{
					error_out = "IntViaBv proof checker: claimed variable bounds are tighter than query-implied bounds";
					return false;
				}
				if (!has_any || claimed_lo[vi] < g_min)
					g_min = claimed_lo[vi];
				if (!has_any || claimed_hi[vi] > g_max)
					g_max = claimed_hi[vi];
				has_any = true;
			}

			// Propagate exact inline 512-bit `CheckBigInt` intervals across EVERY DAG node!
			const std::size_t        n_expr = q.Exprs().size();
			std::vector<CheckBigInt> n_lo(n_expr), n_hi(n_expr);
			for (std::size_t ni = 0; ni < n_expr; ++ni)
			{
				const SmtExpr&    e  = q.Exprs()[ni];
				const SmtSortKind sk = NodeSortKind(q, static_cast<SmtExprId>(ni));
				if (sk == SmtSortKind::Bool)
					continue;
				if (sk != SmtSortKind::Int)
				{
					error_out = "IntViaBv proof checker: non-Bool/Int node";
					return false;
				}
				CheckBigInt lo, hi;
				if (e.kind == SmtExprKind::IntConst)
				{
					lo = CheckBigInt::FromI128(e.int_value);
					hi = lo;
				}
				else if (e.kind == SmtExprKind::Var)
				{
					lo = claimed_lo[e.var];
					hi = claimed_hi[e.var];
				}
				else if (e.kind == SmtExprKind::Neg)
				{
					if (e.a >= ni)
						return false;
					lo = CheckBigInt::Neg(n_hi[e.a]);
					hi = CheckBigInt::Neg(n_lo[e.a]);
				}
				else if (e.kind == SmtExprKind::Ite)
				{
					if (e.b >= ni || e.c >= ni)
						return false;
					lo = n_lo[e.b] <= n_lo[e.c] ? n_lo[e.b] : n_lo[e.c];
					hi = n_hi[e.b] >= n_hi[e.c] ? n_hi[e.b] : n_hi[e.c];
				}
				else if (e.a < ni && e.b < ni)
				{
					const CheckBigInt& la = n_lo[e.a];
					const CheckBigInt& ha = n_hi[e.a];
					const CheckBigInt& lb = n_lo[e.b];
					const CheckBigInt& hb = n_hi[e.b];
					if (e.kind == SmtExprKind::Add)
					{
						if (!CheckBigInt::Add(la, lb, lo) || !CheckBigInt::Add(ha, hb, hi))
							return false;
					}
					else if (e.kind == SmtExprKind::Sub)
					{
						if (!CheckBigInt::Sub(la, hb, lo) || !CheckBigInt::Sub(ha, lb, hi))
							return false;
					}
					else if (e.kind == SmtExprKind::Mul)
					{
						CheckBigInt p0, p1, p2, p3;
						if (!CheckBigInt::Mul(la, lb, p0) || !CheckBigInt::Mul(la, hb, p1)
						    || !CheckBigInt::Mul(ha, lb, p2) || !CheckBigInt::Mul(ha, hb, p3))
							return false;
						lo = p0;
						hi = p0;
						for (const CheckBigInt* p: {&p1, &p2, &p3})
						{
							if (*p < lo)
								lo = *p;
							if (*p > hi)
								hi = *p;
						}
					}
					else if (e.kind == SmtExprKind::BitAnd)
					{
						if (la.IsNeg() || lb.IsNeg())
							return false;
						lo = {};
						hi = ha <= hb ? ha : hb;
					}
					else if (e.kind == SmtExprKind::BitOr || e.kind == SmtExprKind::BitXor)
					{
						if (la.IsNeg() || lb.IsNeg())
							return false;
						const CheckBigInt&  m  = ha >= hb ? ha : hb;
						const std::uint32_t bl = m.BitLength();
						if (bl > 126u)
							return false;
						lo = {};
						hi = bl == 0u ? CheckBigInt{}
						              : CheckBigInt::FromU128((SmtUInt128{1} << bl) - 1u);
					}
					else if (e.kind == SmtExprKind::Shr)
					{
						SmtInt128 hb128 = 0;
						if (la.IsNeg() || lb.IsNeg() || !hb.ToI128(hb128) || hb128 > 126)
							return false;
						lo = {};
						hi = ha;
					}
					else if (e.kind == SmtExprKind::Shl)
					{
						SmtInt128 hb128 = 0;
						if (la.IsNeg() || lb.IsNeg() || !hb.ToI128(hb128) || hb128 > 63)
							return false;
						lo = {};
						if (!CheckBigInt::Mul(
								ha, CheckBigInt::FromU128(SmtUInt128{1} << hb128), hi
							))
							return false;
					}
					else if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod)
					{
						const CheckBigInt one  = CheckBigInt::FromI128(1);
						const CheckBigInt none = CheckBigInt::FromI128(-1);
						if (lb < one && hb > none)
							return false;
						if (e.kind == SmtExprKind::Div)
						{
							// `trunc(a / b)` is monotonic in `a` (for fixed `b != 0`) and monotonic
							// in `b` on any interval `[lb, hb]` not containing 0, so the exact
							// min/max over `[la, ha] x [lb, hb]` is attained at the 4 corners.
							auto tdiv = [](const CheckBigInt& a, const CheckBigInt& b) noexcept -> CheckBigInt
							{
								CheckBigInt q = CheckBigInt::DivAbs(a, b);
								if (!q.IsZero() && (a.IsNeg() != b.IsNeg()))
									q.neg = true;
								return q;
							};
							const CheckBigInt c0 = tdiv(la, lb);
							const CheckBigInt c1 = tdiv(la, hb);
							const CheckBigInt c2 = tdiv(ha, lb);
							const CheckBigInt c3 = tdiv(ha, hb);
							lo = c0;
							hi = c0;
							for (const CheckBigInt* c: {&c1, &c2, &c3})
							{
								if (*c < lo)
									lo = *c;
								if (*c > hi)
									hi = *c;
							}
						}
						else  // Mod (truncating remainder: sign matches a, |r| <= min(|a|, max|b| - 1))
						{
							const CheckBigInt bmax = (lb >= one) ? hb : CheckBigInt::Abs(lb);
							CheckBigInt       bmax_m1;
							CheckBigInt::SubAbs(bmax, one, bmax_m1);
							if (!la.IsNeg())
							{
								lo = {};
								hi = (ha <= bmax_m1) ? ha : bmax_m1;
							}
							else if (ha <= CheckBigInt{})
							{
								const CheckBigInt lmag = CheckBigInt::Abs(la);
								lo = CheckBigInt::Neg((lmag <= bmax_m1) ? lmag : bmax_m1);
								hi = {};
							}
							else
							{
								const CheckBigInt lmag = CheckBigInt::Abs(la);
								lo = CheckBigInt::Neg((lmag <= bmax_m1) ? lmag : bmax_m1);
								hi = (ha <= bmax_m1) ? ha : bmax_m1;
							}
						}
					}
					else
					{
						error_out = "IntViaBv proof checker: unsupported Int opcode";
						return false;
					}
				}
				else
					return false;
				n_lo[ni] = lo;
				n_hi[ni] = hi;
				if (!has_any || lo < g_min)
					g_min = lo;
				if (!has_any || hi > g_max)
					g_max = hi;
				has_any = true;
			}

			if (!use_signed)
			{
				if (g_min.IsNeg() || g_max.BitLength() > w)
				{
					error_out = "IntViaBv proof checker: unsigned width is NOT wrap-free for query";
					return false;
				}
			}
			else
			{
				if (g_min.IsNeg())
				{
					CheckBigInt abs_m1;
					if (!CheckBigInt::Sub(
							CheckBigInt::Abs(g_min), CheckBigInt::FromI128(1), abs_m1
						)
					    || abs_m1.BitLength() >= w)
					{
						error_out = "IntViaBv proof checker: signed negative range wraps at claimed width";
						return false;
					}
				}
				if (!g_max.IsNeg() && g_max.BitLength() >= w)
				{
					error_out = "IntViaBv proof checker: signed positive range wraps at claimed width";
					return false;
				}
			}

			// Validate SAT variable count BEFORE constructing RefAig (fixes F02 OOM on huge num_vars!).
			if (rup_cert.num_vars == 0u || rup_cert.num_vars > 524288u)
			{
				error_out = "AIG proof checker: invalid RUP num_vars";
				return false;
			}
			const std::size_t aig_hint = std::min<std::size_t>(
				rup_cert.num_vars, rup_cert.initial_clauses.size() + 64u
			);
			RefAig          aig(aig_hint);
			ParsedSolverAig parsed;
			if (!ParseAndVerifySolverAigCnf(rup_cert, aig, parsed, error_out))
				return false;

			const std::uint32_t       n_sat = rup_cert.num_vars;
			std::vector<std::uint8_t> seen_input(n_sat, 0u);
			auto claim_input = [&](std::uint32_t sv, std::uint32_t& out_ref) -> bool
			{
				if (sv == kEmptySlot)
				{
					out_ref = aig.NewInput();
					if (aig.Overflowed())
					{
						error_out = "IntViaBv proof checker: reference AIG node capacity exceeded";
						return false;
					}
					return true;
				}
				if (sv == 0u || sv >= n_sat || parsed.is_gate[sv] || seen_input[sv])
				{
					error_out = "IntViaBv proof checker: invalid, gate-constrained, or aliased input SAT variable";
					return false;
				}
				seen_input[sv] = 1u;
				out_ref        = parsed.sat_to_ref[sv];
				return true;
			};

			BvPool     var_bvs(q.Vars().size());
			FlatU32Set trusted_roots(q.Premises().size() + q.Vars().size() * 2u + 16u);
			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
			{
				const SmtSortKind   sk = VarSortKind(q, static_cast<SmtVarId>(vi));
				const std::uint32_t vw = (sk == SmtSortKind::Bool) ? 1u : w;
				if (binding.var_sat_vars[vi].size() != vw)
				{
					error_out = "IntViaBv proof checker: variable width mismatch in binding";
					return false;
				}
				RefBv vbv;
				vbv.len = vw;
				for (std::uint32_t b = 0; b < vw; ++b)
					if (!claim_input(binding.var_sat_vars[vi][b], vbv[b]))
						return false;
				var_bvs.Set(static_cast<std::uint32_t>(vi), vbv);
				if (sk == SmtSortKind::Int)
				{
					const RefBv lo_bv = RefBvConst(w, binding.int_bv_bounds[vi].first & BvMask(w));
					const RefBv hi_bv = RefBvConst(w, binding.int_bv_bounds[vi].second & BvMask(w));
					trusted_roots.Insert(
						RefBvLt(aig, vbv.bits.data(), lo_bv.bits.data(), w, use_signed) ^ 1u
					);
					trusted_roots.Insert(
						RefBvLt(aig, hi_bv.bits.data(), vbv.bits.data(), w, use_signed) ^ 1u
					);
				}
			}

			std::vector<const SmtBvDivAuxBinding*> div_by_node(n_expr, nullptr);
			for (const SmtBvDivAuxBinding& db: binding.div_aux)
			{
				if (db.node_id >= n_expr || db.width != w || db.is_signed != use_signed
				    || db.uq_sat_vars.size() != w || db.ur_sat_vars.size() != w
				    || div_by_node[db.node_id] != nullptr)
				{
					error_out = "IntViaBv proof checker: invalid div aux binding";
					return false;
				}
				const SmtExprKind k = q.Exprs()[db.node_id].kind;
				if (k != SmtExprKind::Div && k != SmtExprKind::Mod)
				{
					error_out = "IntViaBv proof checker: div aux node is not Div/Mod";
					return false;
				}
				for (std::uint32_t sv: db.uq_sat_vars)
				{
					std::uint32_t tmp = 0;
					if (!claim_input(sv, tmp))
						return false;
				}
				for (std::uint32_t sv: db.ur_sat_vars)
				{
					std::uint32_t tmp = 0;
					if (!claim_input(sv, tmp))
						return false;
				}
				div_by_node[db.node_id] = &db;
			}

			BvPool                     node_bv(n_expr);
			std::vector<std::uint32_t> node_bool(n_expr, RefAig::kFalse);
			for (std::uint32_t ni = 0; ni < n_expr; ++ni)
			{
				const SmtExpr&    e  = q.Exprs()[ni];
				const SmtSortKind sk = NodeSortKind(q, ni);
				if (e.kind == SmtExprKind::BoolConst)
					node_bool[ni] = e.bool_val ? RefAig::kTrue : RefAig::kFalse;
				else if (e.kind == SmtExprKind::IntConst)
					node_bv.Set(ni, RefBvConst(w, static_cast<SmtUInt128>(e.int_value) & BvMask(w)));
				else if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= q.Vars().size())
						return false;
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = var_bvs.Data(e.var)[0];
					else
						node_bv.Set(ni, var_bvs.Load(e.var));
				}
				else if (e.kind == SmtExprKind::Not)
				{
					if (e.a >= ni)
						return false;
					node_bool[ni] = node_bool[e.a] ^ 1u;
				}
				else if (e.kind == SmtExprKind::Neg)
				{
					if (e.a >= ni || node_bv.Width(e.a) != w)
						return false;
					node_bv.Set(ni, RefBvNeg(aig, node_bv.Data(e.a), w));
				}
				else if (e.kind == SmtExprKind::Ite)
				{
					if (e.a >= ni || e.b >= ni || e.c >= ni)
						return false;
					const std::uint32_t c = node_bool[e.a];
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = aig.Ite(c, node_bool[e.b], node_bool[e.c]);
					else
					{
						if (node_bv.Width(e.b) != w || node_bv.Width(e.c) != w)
							return false;
						const std::uint32_t* tb = node_bv.Data(e.b);
						const std::uint32_t* fb = node_bv.Data(e.c);
						RefBv                out_bv;
						out_bv.len = w;
						for (std::uint32_t i = 0; i < w; ++i)
							out_bv[i] = aig.Ite(c, tb[i], fb[i]);
						node_bv.Set(ni, out_bv);
					}
				}
				else if (e.kind == SmtExprKind::And || e.kind == SmtExprKind::Or
				         || e.kind == SmtExprKind::Xor || e.kind == SmtExprKind::Implies)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					if (e.kind == SmtExprKind::And)
						node_bool[ni] = aig.And(node_bool[e.a], node_bool[e.b]);
					else if (e.kind == SmtExprKind::Or)
						node_bool[ni] = aig.Or(node_bool[e.a], node_bool[e.b]);
					else if (e.kind == SmtExprKind::Xor)
						node_bool[ni] = aig.Xor(node_bool[e.a], node_bool[e.b]);
					else
						node_bool[ni] = aig.Or(node_bool[e.a] ^ 1u, node_bool[e.b]);
				}
				else if (e.kind == SmtExprKind::Eq || e.kind == SmtExprKind::Ne)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const bool is_b = (NodeSortKind(q, e.a) == SmtSortKind::Bool);
					if (!is_b && (node_bv.Width(e.a) != w || node_bv.Width(e.b) != w))
						return false;
					const std::uint32_t eq =
						is_b ? aig.Iff(node_bool[e.a], node_bool[e.b])
						     : RefBvEq(aig, node_bv.Data(e.a), node_bv.Data(e.b), w);
					node_bool[ni] = (e.kind == SmtExprKind::Eq) ? eq : (eq ^ 1u);
				}
				else if (e.kind == SmtExprKind::Lt || e.kind == SmtExprKind::Le
				         || e.kind == SmtExprKind::Gt || e.kind == SmtExprKind::Ge)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					if (e.kind == SmtExprKind::Lt)
						node_bool[ni] = RefBvLt(aig, node_bv.Data(e.a), node_bv.Data(e.b), w, use_signed);
					else if (e.kind == SmtExprKind::Le)
						node_bool[ni] =
							RefBvLt(aig, node_bv.Data(e.b), node_bv.Data(e.a), w, use_signed) ^ 1u;
					else if (e.kind == SmtExprKind::Gt)
						node_bool[ni] = RefBvLt(aig, node_bv.Data(e.b), node_bv.Data(e.a), w, use_signed);
					else
						node_bool[ni] =
							RefBvLt(aig, node_bv.Data(e.a), node_bv.Data(e.b), w, use_signed) ^ 1u;
				}
				else if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					const bool    is_sub = (e.kind == SmtExprKind::Sub);
					std::uint32_t co = 0, cm = 0;
					node_bv.Set(
						ni,
						RefBvAdd(
							aig, node_bv.Data(e.a), node_bv.Data(e.b), w, is_sub,
							is_sub ? RefAig::kTrue : RefAig::kFalse, co, cm
						)
					);
				}
				else if (e.kind == SmtExprKind::Mul)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					node_bv.Set(ni, RefBvMul(aig, node_bv.Data(e.a), node_bv.Data(e.b), w));
				}
				else if (e.kind == SmtExprKind::BitAnd || e.kind == SmtExprKind::BitOr
				         || e.kind == SmtExprKind::BitXor)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					const std::uint32_t* a = node_bv.Data(e.a);
					const std::uint32_t* b = node_bv.Data(e.b);
					RefBv                out_bv;
					out_bv.len = w;
					for (std::uint32_t i = 0; i < w; ++i)
					{
						if (e.kind == SmtExprKind::BitAnd)
							out_bv[i] = aig.And(a[i], b[i]);
						else if (e.kind == SmtExprKind::BitOr)
							out_bv[i] = aig.Or(a[i], b[i]);
						else
							out_bv[i] = aig.Xor(a[i], b[i]);
					}
					node_bv.Set(ni, out_bv);
				}
				else if (e.kind == SmtExprKind::Shl || e.kind == SmtExprKind::Shr)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					node_bv.Set(
						ni,
						RefBvShift(
							aig, node_bv.Data(e.a), w, node_bv.Data(e.b), w,
							e.kind == SmtExprKind::Shl ? 0u : 1u
						)
					);
				}
				else if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod)
				{
					if (e.a >= ni || e.b >= ni || node_bv.Width(e.a) != w
					    || node_bv.Width(e.b) != w)
						return false;
					RefBv qv, rv;
					if (!BuildRefUdivOrSdiv(
							aig, ni, use_signed, node_bv.Data(e.a), node_bv.Data(e.b), w,
							div_by_node, parsed.sat_to_ref, trusted_roots, qv, rv, error_out
						))
						return false;
					node_bv.Set(ni, (e.kind == SmtExprKind::Div) ? qv : rv);
				}
				else
					return false;
				if (aig.Overflowed())
				{
					error_out = "IntViaBv proof checker: reference AIG node capacity exceeded";
					return false;
				}
			}
			if (aig.Overflowed())
			{
				error_out = "IntViaBv proof checker: reference AIG node capacity exceeded";
				return false;
			}

			for (SmtExprId p: q.Premises())
			{
				if (p >= q.Exprs().size() || NodeSortKind(q, p) != SmtSortKind::Bool)
					return false;
				trusted_roots.Insert(node_bool[p]);
			}
			if (q.Goal() >= q.Exprs().size() || NodeSortKind(q, q.Goal()) != SmtSortKind::Bool)
				return false;
			trusted_roots.Insert(node_bool[q.Goal()] ^ 1u);

			for (std::uint32_t ur: parsed.unit_roots)
			{
				if (ur == RefAig::kTrue)
					continue;
				if (!trusted_roots.Contains(ur))
				{
					error_out = "IntViaBv proof checker: RUP unit root not in trusted query roots";
					return false;
				}
			}
			return VerifyRupCertificateBound(rup_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 4. Query-Bound QF_LIA / Restricted QF_NIA Farkas Verifier (BIND_LIA_FARKAS)
		//    - Bottom-up O(N) memoized flat `SmallAffine` (eliminates exponential DAG blowup!)
		//    - Intrusive hash-chained scoped entailment table (O(1) lookup, O(Delta) LIFO undo!)
		//    - Trail-based mutable `LiaTrailCtx` (ZERO per-split container deep copies!)
		// =====================================================================

		// Small-buffer linear term vector (<= 4 terms inline on stack/array, ZERO heap allocs!).
		struct SmallTermVec
		{
			static constexpr std::size_t kInline = 4u;
			using Term                           = std::pair<std::uint32_t, KernelInt128>;
			std::array<Term, kInline> inline_buf{};
			std::vector<Term>         heap_buf;
			std::uint32_t             len = 0u;

			SmallTermVec() = default;
			SmallTermVec(std::initializer_list<Term> il)
			{
				for (const Term& t: il)
					push_back(t);
			}
			SmallTermVec& operator=(std::initializer_list<Term> il)
			{
				clear();
				for (const Term& t: il)
					push_back(t);
				return *this;
			}

			bool        empty() const noexcept { return len == 0u; }
			std::size_t size() const noexcept { return len; }
			Term*       data() noexcept { return len <= kInline ? inline_buf.data() : heap_buf.data(); }
			const Term* data() const noexcept
			{
				return len <= kInline ? inline_buf.data() : heap_buf.data();
			}
			Term*       begin() noexcept { return data(); }
			Term*       end() noexcept { return data() + len; }
			const Term* begin() const noexcept { return data(); }
			const Term* end() const noexcept { return data() + len; }
			Term&       operator[](std::size_t i) noexcept { return data()[i]; }
			const Term& operator[](std::size_t i) const noexcept { return data()[i]; }
			void        clear() noexcept
			{
				len = 0u;
				heap_buf.clear();
			}
			void reserve(std::size_t cap)
			{
				if (cap > kInline)
					heap_buf.reserve(cap);
			}
			void push_back(const Term& t)
			{
				if (len < kInline)
				{
					inline_buf[len++] = t;
					return;
				}
				if (len == kInline)
					heap_buf.assign(inline_buf.begin(), inline_buf.end());
				heap_buf.push_back(t);
				++len;
			}
			void emplace_back(std::uint32_t v, KernelInt128 c) { push_back(Term{v, c}); }
			void resize(std::size_t n)
			{
				if (n <= kInline)
				{
					if (len > kInline)
					{
						for (std::size_t i = 0; i < n; ++i)
							inline_buf[i] = heap_buf[i];
						heap_buf.clear();
					}
					len = static_cast<std::uint32_t>(n);
					return;
				}
				if (len <= kInline)
					heap_buf.assign(inline_buf.begin(), inline_buf.begin() + len);
				heap_buf.resize(n);
				len = static_cast<std::uint32_t>(n);
			}
			bool operator==(const SmallTermVec& o) const noexcept
			{
				if (len != o.len)
					return false;
				const Term* a = data();
				const Term* b = o.data();
				for (std::size_t i = 0; i < len; ++i)
					if (a[i] != b[i])
						return false;
				return true;
			}
		};

		struct CanonLinCon
		{
			SmallTermVec  terms;
			KernelInt128  rhs  = 0;
			std::uint64_t hash = 0;

			void ComputeHash() noexcept
			{
				const SmtUInt128 ur = static_cast<SmtUInt128>(rhs);
				std::uint64_t    h  = SplitMix64(
                    static_cast<std::uint64_t>(ur) ^ SplitMix64(static_cast<std::uint64_t>(ur >> 64u))
                );
				h = SplitMix64(h ^ static_cast<std::uint64_t>(terms.size()));
				for (const auto& [v, c]: terms)
				{
					const SmtUInt128 uc = static_cast<SmtUInt128>(c);
					h = SplitMix64(h ^ (static_cast<std::uint64_t>(v) + 0x517cc1b727220a95ULL));
					h = SplitMix64(h ^ static_cast<std::uint64_t>(uc));
					h = SplitMix64(h ^ static_cast<std::uint64_t>(uc >> 64u));
				}
				hash = h;
			}

			bool operator==(const CanonLinCon& o) const noexcept
			{
				return hash == o.hash && rhs == o.rhs && terms == o.terms;
			}
		};

		bool CanonicalizeLinCon(const KernelLinearConstraint& c, CanonLinCon& out)
		{
			out.terms.clear();
			const std::size_t n = c.terms.size();
			if (n == 0u)
			{
				out.rhs = c.rhs;
				out.ComputeHash();
				return true;
			}
			if (n == 1u)
			{
				if (c.terms[0].second != 0)
					out.terms.push_back(c.terms[0]);
				out.rhs = c.rhs;
				out.ComputeHash();
				return true;
			}
			if (n == 2u)
			{
				const auto [v0, c0] = c.terms[0];
				const auto [v1, c1] = c.terms[1];
				if (v0 == v1)
				{
					SmtInt128 s = 0;
					if (!CheckedAdd128(c0, c1, s))
						return false;
					if (s != 0)
						out.terms.emplace_back(v0, s);
				}
				else if (v0 < v1)
				{
					if (c0 != 0)
						out.terms.emplace_back(v0, c0);
					if (c1 != 0)
						out.terms.emplace_back(v1, c1);
				}
				else
				{
					if (c1 != 0)
						out.terms.emplace_back(v1, c1);
					if (c0 != 0)
						out.terms.emplace_back(v0, c0);
				}
				out.rhs = c.rhs;
				out.ComputeHash();
				return true;
			}
			out.terms.reserve(n);
			for (const auto& [v, coef]: c.terms)
				if (coef != 0)
					out.terms.emplace_back(v, coef);
			std::sort(
				out.terms.begin(),
				out.terms.end(),
				[](const auto& a, const auto& b) { return a.first < b.first; }
			);
			std::size_t dst = 0u;
			for (std::size_t i = 0; i < out.terms.size();)
			{
				const std::uint32_t v   = out.terms[i].first;
				SmtInt128           sum = out.terms[i].second;
				++i;
				while (i < out.terms.size() && out.terms[i].first == v)
				{
					if (!CheckedAdd128(sum, out.terms[i].second, sum))
						return false;
					++i;
				}
				if (sum != 0)
					out.terms[dst++] = {v, sum};
			}
			out.terms.resize(dst);
			out.rhs = c.rhs;
			out.ComputeHash();
			return true;
		}

		// Flat sorted affine form `cnst + sum(terms[i].second * x_{terms[i].first})` (zero std::map,
		// inline <= 4 terms with zero heap allocations!).
		struct SmallAffine
		{
			SmtInt128    cnst = 0;
			SmallTermVec terms;  // sorted by var, nonzero coeffs

			static SmallAffine Const(SmtInt128 c)
			{
				SmallAffine a;
				a.cnst = c;
				return a;
			}

			static SmallAffine Var(std::uint32_t v, SmtInt128 coef = 1)
			{
				SmallAffine a;
				if (coef != 0)
					a.terms.emplace_back(v, coef);
				return a;
			}
		};

		bool SmallAffineAdd(const SmallAffine& a, const SmallAffine& b, bool sub, SmallAffine& out)
		{
			SmtInt128 nc = 0;
			if (sub ? !CheckedSub128(a.cnst, b.cnst, nc) : !CheckedAdd128(a.cnst, b.cnst, nc))
				return false;
			out.cnst = nc;
			out.terms.clear();
			out.terms.reserve(a.terms.size() + b.terms.size());
			std::size_t ia = 0u, ib = 0u;
			while (ia < a.terms.size() && ib < b.terms.size())
			{
				const std::uint32_t va = a.terms[ia].first;
				const std::uint32_t vb = b.terms[ib].first;
				if (va < vb)
				{
					out.terms.push_back(a.terms[ia++]);
				}
				else if (vb < va)
				{
					SmtInt128 cb = b.terms[ib++].second;
					if (sub && !CheckedNeg128(cb, cb))
						return false;
					if (cb != 0)
						out.terms.emplace_back(vb, cb);
				}
				else
				{
					SmtInt128 cb = b.terms[ib++].second;
					if (sub && !CheckedNeg128(cb, cb))
						return false;
					SmtInt128 sum = 0;
					if (!CheckedAdd128(a.terms[ia++].second, cb, sum))
						return false;
					if (sum != 0)
						out.terms.emplace_back(va, sum);
				}
			}
			while (ia < a.terms.size())
				out.terms.push_back(a.terms[ia++]);
			while (ib < b.terms.size())
			{
				const std::uint32_t vb = b.terms[ib].first;
				SmtInt128           cb = b.terms[ib++].second;
				if (sub && !CheckedNeg128(cb, cb))
					return false;
				if (cb != 0)
					out.terms.emplace_back(vb, cb);
			}
			return true;
		}

		bool SmallAffineScale(const SmallAffine& a, SmtInt128 k, SmallAffine& out)
		{
			out.terms.clear();
			if (k == 0)
			{
				out.cnst = 0;
				return true;
			}
			if (!CheckedMul128(a.cnst, k, out.cnst))
				return false;
			out.terms.reserve(a.terms.size());
			for (const auto& [v, coef]: a.terms)
			{
				SmtInt128 p = 0;
				if (!CheckedMul128(coef, k, p))
					return false;
				if (p != 0)
					out.terms.emplace_back(v, p);
			}
			return true;
		}

		bool MakeLinConFromAffineLe(
			const SmallAffine& lhs,
			const SmallAffine& rhs,
			SmtInt128          extra_rhs,
			CanonLinCon&       out
		)
		{
			SmallAffine diff;
			if (!SmallAffineAdd(lhs, rhs, true, diff))
				return false;
			SmtInt128 neg_c = 0, bound = 0;
			if (!CheckedNeg128(diff.cnst, neg_c) || !CheckedAdd128(neg_c, extra_rhs, bound))
				return false;
			out.terms = std::move(diff.terms);
			out.rhs   = bound;
			out.ComputeHash();
			return true;
		}

		// Compute bottom-up structural hash per node in O(N) to accelerate structural equality checks.
		std::vector<std::uint64_t> ComputeExprStructHashes(const SmtQuery& q)
		{
			const std::size_t          n = q.Exprs().size();
			std::vector<std::uint64_t> sh(n, 0u);
			for (std::size_t i = 0; i < n; ++i)
			{
				const SmtExpr& e = q.Exprs()[i];
				std::uint64_t  h = SplitMix64(
                    (static_cast<std::uint64_t>(e.kind) << 32u) | static_cast<std::uint64_t>(e.sort)
                );
				h = SplitMix64(h ^ e.var);
				h = SplitMix64(h ^ (static_cast<std::uint64_t>(e.bit_width) << 1u | (e.bool_val ? 1u : 0u)));
				const SmtUInt128 iv = static_cast<SmtUInt128>(e.int_value);
				h = SplitMix64(h ^ static_cast<std::uint64_t>(iv));
				h = SplitMix64(h ^ static_cast<std::uint64_t>(iv >> 64u));
				h = SplitMix64(h ^ static_cast<std::uint64_t>(e.bv_value));
				h = SplitMix64(h ^ static_cast<std::uint64_t>(e.bv_value >> 64u));
				h = SplitMix64(h ^ ((static_cast<std::uint64_t>(e.hi) << 32u) | e.lo));
				h = SplitMix64(h ^ e.uf_decl);
				if (e.a < i)
					h = SplitMix64(h ^ sh[e.a]);
				if (e.b < i)
					h = SplitMix64(h ^ (sh[e.b] * 0x9e3779b97f4a7c15ULL));
				if (e.c < i)
					h = SplitMix64(h ^ (sh[e.c] * 0xbf58476d1ce4e5b9ULL));
				for (SmtExprId arg: e.args)
					if (arg < i)
						h = SplitMix64(h ^ sh[arg]);
				sh[i] = h;
			}
			return sh;
		}

		bool ExprsStructEqualFast(
			const SmtQuery&                   q,
			const std::vector<std::uint64_t>& sh,
			SmtExprId                         a,
			SmtExprId                         b,
			unsigned                          depth
		)
		{
			if (a == b)
				return true;
			if (depth == 0u || a >= q.Exprs().size() || b >= q.Exprs().size() || sh[a] != sh[b])
				return false;
			const SmtExpr& ea = q.Exprs()[a];
			const SmtExpr& eb = q.Exprs()[b];
			if (ea.kind != eb.kind || ea.sort != eb.sort || ea.var != eb.var
			    || ea.int_value != eb.int_value || ea.bool_val != eb.bool_val
			    || ea.bit_width != eb.bit_width || ea.bv_value != eb.bv_value
			    || ea.hi != eb.hi || ea.lo != eb.lo || ea.uf_decl != eb.uf_decl
			    || ea.args.size() != eb.args.size())
				return false;
			if ((ea.a == kInvalidSmtExpr) != (eb.a == kInvalidSmtExpr)
			    || (ea.b == kInvalidSmtExpr) != (eb.b == kInvalidSmtExpr)
			    || (ea.c == kInvalidSmtExpr) != (eb.c == kInvalidSmtExpr))
				return false;
			if (ea.a != kInvalidSmtExpr && !ExprsStructEqualFast(q, sh, ea.a, eb.a, depth - 1u))
				return false;
			if (ea.b != kInvalidSmtExpr && !ExprsStructEqualFast(q, sh, ea.b, eb.b, depth - 1u))
				return false;
			if (ea.c != kInvalidSmtExpr && !ExprsStructEqualFast(q, sh, ea.c, eb.c, depth - 1u))
				return false;
			for (std::size_t i = 0; i < ea.args.size(); ++i)
				if (!ExprsStructEqualFast(q, sh, ea.args[i], eb.args[i], depth - 1u))
					return false;
			return true;
		}

		struct VarBounds128
		{
			bool      has_lo = false;
			bool      has_hi = false;
			SmtInt128 lo     = 0;
			SmtInt128 hi     = 0;
		};

		// Scoped LIFO-undo context for LIA Farkas proof tree verification:
		// - O(1) entailment insertion & hash lookup via intrusive bucket chains
		// - O(Delta) exact sibling restoration on branch pop (ZERO deep container copies!)
		struct LiaTrailCtx
		{
			struct EntailedEntry
			{
				CanonLinCon   con;
				std::uint32_t bucket = 0u;
				std::uint32_t next   = kEmptySlot;
			};

			struct Checkpoint
			{
				std::size_t formula_sz  = 0u;
				std::size_t entailed_sz = 0u;
				std::size_t bound_sz    = 0u;
				std::size_t def_sz      = 0u;
				bool        has_false   = false;
			};

			static constexpr std::uint32_t kDenseVarCap = 65536u;

			std::vector<std::uint8_t>                              formula_active;
			std::vector<std::uint32_t>                             formula_trail;
			std::vector<EntailedEntry>                             entailed_pool;
			std::vector<std::uint32_t>                             entailed_head;
			std::size_t                                            entailed_mask = 0u;
			std::vector<VarBounds128>                              dense_bounds;
			std::unordered_map<std::uint32_t, VarBounds128>        sparse_bounds;
			std::vector<std::pair<std::uint32_t, VarBounds128>>    bound_trail;
			std::vector<std::uint8_t>                              dense_defined;
			std::unordered_map<std::uint32_t, std::uint8_t>        sparse_defined;
			std::vector<std::uint32_t>                             def_trail;
			bool                                                   has_const_false = false;

			LiaTrailCtx(std::size_t n_expr, std::size_t init_vars, std::size_t est_cons)
			{
				formula_active.assign(n_expr * 2u, 0u);
				const std::size_t bcap = NextPow2(est_cons * 4u + 64u);
				entailed_head.assign(bcap, kEmptySlot);
				entailed_mask = bcap - 1u;
				entailed_pool.reserve(est_cons + 64u);
				const std::size_t vcap =
					std::min<std::size_t>(kDenseVarCap, std::max<std::size_t>(init_vars + 64u, 64u));
				dense_bounds.resize(vcap);
				dense_defined.assign(vcap, 0u);
			}

			Checkpoint Save() const noexcept
			{
				return Checkpoint{
					formula_trail.size(),
					entailed_pool.size(),
					bound_trail.size(),
					def_trail.size(),
					has_const_false,
				};
			}

			void Restore(const Checkpoint& cp) noexcept
			{
				while (formula_trail.size() > cp.formula_sz)
				{
					formula_active[formula_trail.back()] = 0u;
					formula_trail.pop_back();
				}
				while (entailed_pool.size() > cp.entailed_sz)
				{
					const EntailedEntry& e  = entailed_pool.back();
					entailed_head[e.bucket] = e.next;
					entailed_pool.pop_back();
				}
				while (bound_trail.size() > cp.bound_sz)
				{
					const auto [v, old_b] = bound_trail.back();
					bound_trail.pop_back();
					if (v < dense_bounds.size())
						dense_bounds[v] = old_b;
					else
						sparse_bounds[v] = old_b;
				}
				while (def_trail.size() > cp.def_sz)
				{
					const std::uint32_t v = def_trail.back();
					def_trail.pop_back();
					if (v < dense_defined.size())
						dense_defined[v] = 0u;
					else
						sparse_defined.erase(v);
				}
				has_const_false = cp.has_false;
			}

			bool IsFormulaActive(SmtExprId nid, bool neg) const noexcept
			{
				const std::size_t key = (static_cast<std::size_t>(nid) << 1u) | (neg ? 1u : 0u);
				return key < formula_active.size() && formula_active[key] != 0u;
			}

			bool ActivateFormula(SmtExprId nid, bool neg)
			{
				const std::uint32_t key = (nid << 1u) | (neg ? 1u : 0u);
				if (formula_active[key])
					return false;
				formula_active[key] = 1u;
				formula_trail.push_back(key);
				return true;
			}

			void PushEntailed(CanonLinCon&& c)
			{
				const std::uint32_t b =
					static_cast<std::uint32_t>(static_cast<std::size_t>(c.hash) & entailed_mask);
				// Avoid pushing exact duplicate if already at head / in chain.
				for (std::uint32_t idx = entailed_head[b]; idx != kEmptySlot;
				     idx               = entailed_pool[idx].next)
				{
					if (entailed_pool[idx].con == c)
						return;
				}
				const std::uint32_t idx = static_cast<std::uint32_t>(entailed_pool.size());
				entailed_pool.push_back(EntailedEntry{std::move(c), b, entailed_head[b]});
				entailed_head[b] = idx;
			}

			bool HasEntailed(const CanonLinCon& c) const noexcept
			{
				const std::uint32_t b =
					static_cast<std::uint32_t>(static_cast<std::size_t>(c.hash) & entailed_mask);
				for (std::uint32_t idx = entailed_head[b]; idx != kEmptySlot;
				     idx               = entailed_pool[idx].next)
				{
					if (entailed_pool[idx].con == c)
						return true;
				}
				return false;
			}

			bool IsDefined(std::uint32_t v) const noexcept
			{
				if (v < dense_defined.size())
					return dense_defined[v] != 0u;
				auto it = sparse_defined.find(v);
				return it != sparse_defined.end() && it->second != 0u;
			}

			void DefineVar(std::uint32_t v, bool record_undo)
			{
				if (v < kDenseVarCap)
				{
					if (v >= dense_defined.size())
					{
						const std::size_t ns = std::min<std::size_t>(
							kDenseVarCap, std::max<std::size_t>(v + 1u, dense_defined.size() * 2u)
						);
						dense_defined.resize(ns, 0u);
						dense_bounds.resize(ns);
					}
					if (dense_defined[v])
						return;
					dense_defined[v] = 1u;
				}
				else
				{
					auto& slot = sparse_defined[v];
					if (slot)
						return;
					slot = 1u;
				}
				if (record_undo)
					def_trail.push_back(v);
			}

			VarBounds128 GetBounds(std::uint32_t v) const noexcept
			{
				if (v < dense_bounds.size())
					return dense_bounds[v];
				auto it = sparse_bounds.find(v);
				return it != sparse_bounds.end() ? it->second : VarBounds128{};
			}

			void UpdateBoundsFromCon(const CanonLinCon& c, bool record_undo)
			{
				if (c.terms.size() != 1u)
					return;
				const std::uint32_t v    = c.terms[0].first;
				const SmtInt128     coef = c.terms[0].second;
				VarBounds128*       vbp  = nullptr;
				if (v < kDenseVarCap)
				{
					if (v >= dense_bounds.size())
					{
						const std::size_t ns = std::min<std::size_t>(
							kDenseVarCap, std::max<std::size_t>(v + 1u, dense_bounds.size() * 2u)
						);
						dense_bounds.resize(ns);
						dense_defined.resize(ns, 0u);
					}
					vbp = &dense_bounds[v];
				}
				else
					vbp = &sparse_bounds[v];

				const VarBounds128 old_b = *vbp;
				bool               chg   = false;
				if (coef > 0)
				{
					const SmtInt128 hi = FloorDivPos128(c.rhs, coef);
					if (!vbp->has_hi || hi < vbp->hi)
					{
						vbp->has_hi = true;
						vbp->hi     = hi;
						chg         = true;
					}
				}
				else if (coef < 0)
				{
					SmtInt128 pc = 0, nr = 0;
					if (CheckedNeg128(coef, pc) && CheckedNeg128(c.rhs, nr))
					{
						const SmtInt128 lo = CeilDivPos128(nr, pc);
						if (!vbp->has_lo || lo > vbp->lo)
						{
							vbp->has_lo = true;
							vbp->lo     = lo;
							chg         = true;
						}
					}
				}
				if (chg && record_undo)
					bound_trail.emplace_back(v, old_b);
			}
		};

		bool VerifyLiaFarkasOnCanonQuery(
			const SmtQuery&                q,
			std::uint64_t                  expected_vc_hash,
			const KernelFarkasCertificate& farkas_cert,
			const SmtProofBinding&         binding,
			std::string&                   error_out
		)
		{
			if (binding.kind != SmtProofBindingKind::LiaFarkas)
			{
				error_out = "LIA proof checker: expected LiaFarkas proof binding";
				return false;
			}
			if (q.Goal() == kInvalidSmtExpr || q.Goal() >= q.Exprs().size())
			{
				error_out = "LIA proof checker: invalid query goal";
				return false;
			}
			const std::uint32_t orig_v_cnt = static_cast<std::uint32_t>(q.Vars().size());
			const std::uint32_t n_expr     = static_cast<std::uint32_t>(q.Exprs().size());
			for (std::uint32_t vi = 0; vi < orig_v_cnt; ++vi)
			{
				const SmtSortKind sk = VarSortKind(q, vi);
				if (sk != SmtSortKind::Bool && sk != SmtSortKind::Int)
				{
					error_out = "LIA proof checker: query contains non-Bool/Int variable";
					return false;
				}
			}

			// 1. Validate EVERY `lia_aux` binding record (fresh, disjoint, valid query node & op).
			std::unordered_map<std::uint32_t, const SmtLiaAuxBinding*> aux_by_var;
			aux_by_var.reserve(binding.lia_aux.size() * 2u + 4u);
			std::uint32_t max_aux_var = orig_v_cnt;

			for (const SmtLiaAuxBinding& ab: binding.lia_aux)
			{
				if (ab.node_id >= n_expr)
				{
					error_out = "LIA proof checker: lia_aux references out-of-range node_id";
					return false;
				}
				const SmtExpr& e = q.Exprs()[ab.node_id];
				auto reg_var = [&](std::uint32_t v) -> bool
				{
					if (v == 0xFFFFFFFFu || v < orig_v_cnt || aux_by_var.count(v) != 0u)
					{
						error_out = "LIA proof checker: lia_aux variable collides with original or duplicate aux var";
						return false;
					}
					aux_by_var[v] = &ab;
					if (v + 1u > max_aux_var)
						max_aux_var = v + 1u;
					return true;
				};
				if (ab.kind == 1u)  // LIA_AUX_ITE
				{
					if (e.kind != SmtExprKind::Ite || NodeSortKind(q, ab.node_id) != SmtSortKind::Int
					    || !reg_var(ab.v0))
						return false;
				}
				else if (ab.kind == 2u)  // LIA_AUX_DIV_CONST
				{
					const bool ok_op =
						(ab.flag != 0u)
							? (e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
							: (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod);
					if (ab.flag > 1u || NodeSortKind(q, ab.node_id) != SmtSortKind::Int || !ok_op
					    || !reg_var(ab.v0))
						return false;
				}
				else if (ab.kind == 3u)  // LIA_AUX_DIV_SYM
				{
					const bool ok_op =
						(ab.flag != 0u)
							? (e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
							: (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod);
					if (ab.flag > 1u || NodeSortKind(q, ab.node_id) != SmtSortKind::Int || !ok_op
					    || ab.v0 == ab.v1 || ab.v0 == ab.v2 || ab.v1 == ab.v2 || !reg_var(ab.v0)
					    || !reg_var(ab.v1) || !reg_var(ab.v2))
						return false;
				}
				else if (ab.kind == 4u)  // LIA_AUX_MUL
				{
					if (e.kind != SmtExprKind::Mul || NodeSortKind(q, ab.node_id) != SmtSortKind::Int
					    || !reg_var(ab.v0))
						return false;
				}
				else
				{
					error_out = "LIA proof checker: unknown lia_aux kind";
					return false;
				}
			}

			if (binding.lia_disj_origins.size() != farkas_cert.disjunctions.size())
			{
				error_out = "LIA proof checker: disjunction origin count does not match certificate disjunctions";
				return false;
			}

			// 2. O(N) bottom-up canonical structural interning + O(1) indexed `lia_aux` lookup
			//    + O(N) memoized `node_affines` (eliminates recursive structural equality AND linear
			//    scans over `lia_aux` — fixes F12!).
			std::vector<std::uint32_t> struct_id;
			std::unordered_map<std::uint32_t, std::vector<const SmtLiaAuxBinding*>> ite_by_sid;
			std::unordered_map<std::uint64_t, std::vector<const SmtLiaAuxBinding*>> mul_by_pair;
			std::unordered_map<std::uint64_t, std::vector<const SmtLiaAuxBinding*>> div_by_key;
			if (!binding.lia_aux.empty())
			{
				struct_id.assign(n_expr, 0u);
				const std::size_t          ht_cap  = NextPow2(n_expr * 2u + 16u);
				const std::size_t          ht_mask = ht_cap - 1u;
				std::vector<std::uint32_t> sh_ht(ht_cap, kEmptySlot);
				std::vector<std::uint64_t> sh_hash(n_expr, 0u);

				auto same_shallow = [&](SmtExprId a, SmtExprId b) noexcept -> bool
				{
					const SmtExpr& ea = q.Exprs()[a];
					const SmtExpr& eb = q.Exprs()[b];
					if (ea.kind != eb.kind || ea.sort != eb.sort || ea.var != eb.var
					    || ea.int_value != eb.int_value || ea.bool_val != eb.bool_val
					    || ea.bit_width != eb.bit_width || ea.bv_value != eb.bv_value
					    || ea.hi != eb.hi || ea.lo != eb.lo || ea.uf_decl != eb.uf_decl
					    || ea.args.size() != eb.args.size())
						return false;
					if ((ea.a == kInvalidSmtExpr) != (eb.a == kInvalidSmtExpr)
					    || (ea.b == kInvalidSmtExpr) != (eb.b == kInvalidSmtExpr)
					    || (ea.c == kInvalidSmtExpr) != (eb.c == kInvalidSmtExpr))
						return false;
					if (ea.a != kInvalidSmtExpr && struct_id[ea.a] != struct_id[eb.a])
						return false;
					if (ea.b != kInvalidSmtExpr && struct_id[ea.b] != struct_id[eb.b])
						return false;
					if (ea.c != kInvalidSmtExpr && struct_id[ea.c] != struct_id[eb.c])
						return false;
					for (std::size_t k = 0; k < ea.args.size(); ++k)
						if (struct_id[ea.args[k]] != struct_id[eb.args[k]])
							return false;
					return true;
				};

				for (std::uint32_t i = 0; i < n_expr; ++i)
				{
					const SmtExpr& e = q.Exprs()[i];
					std::uint64_t  h = SplitMix64(
                        (static_cast<std::uint64_t>(e.kind) << 32u) | static_cast<std::uint64_t>(e.sort)
                    );
					h = SplitMix64(h ^ e.var);
					h = SplitMix64(h ^ ((static_cast<std::uint64_t>(e.bit_width) << 1u) | (e.bool_val ? 1u : 0u)));
					const SmtUInt128 iv = static_cast<SmtUInt128>(e.int_value);
					h = SplitMix64(h ^ static_cast<std::uint64_t>(iv));
					h = SplitMix64(h ^ static_cast<std::uint64_t>(iv >> 64u));
					h = SplitMix64(h ^ static_cast<std::uint64_t>(e.bv_value));
					h = SplitMix64(h ^ static_cast<std::uint64_t>(e.bv_value >> 64u));
					h = SplitMix64(h ^ ((static_cast<std::uint64_t>(e.hi) << 32u) | e.lo));
					h = SplitMix64(h ^ e.uf_decl);
					if (e.a < i)
						h = SplitMix64(h ^ (static_cast<std::uint64_t>(struct_id[e.a]) + 0x9e3779b97f4a7c15ULL));
					if (e.b < i)
						h = SplitMix64(h ^ (static_cast<std::uint64_t>(struct_id[e.b]) * 0xbf58476d1ce4e5b9ULL));
					if (e.c < i)
						h = SplitMix64(h ^ (static_cast<std::uint64_t>(struct_id[e.c]) * 0x94d049bb133111ebULL));
					for (SmtExprId arg: e.args)
						if (arg < i)
							h = SplitMix64(h ^ struct_id[arg]);
					sh_hash[i] = h;

					std::size_t slot = static_cast<std::size_t>(h) & ht_mask;
					for (;;)
					{
						const std::uint32_t rep = sh_ht[slot];
						if (rep == kEmptySlot)
						{
							sh_ht[slot]  = i;
							struct_id[i] = i;
							break;
						}
						if (sh_hash[rep] == h && same_shallow(rep, i))
						{
							struct_id[i] = rep;
							break;
						}
						slot = (slot + 1u) & ht_mask;
					}
				}

				auto norm_pair = [](std::uint32_t sa, std::uint32_t sb) noexcept -> std::uint64_t
				{
					if (sa > sb)
						std::swap(sa, sb);
					return (static_cast<std::uint64_t>(sa) << 32u) | sb;
				};
				auto div_key_fn = [](std::uint32_t sa, std::uint32_t sb, bool is_euclid) noexcept -> std::uint64_t
				{
					return (static_cast<std::uint64_t>(sa) << 33u)
					     | (static_cast<std::uint64_t>(sb) << 1u) | (is_euclid ? 1u : 0u);
				};

				for (const SmtLiaAuxBinding& ab: binding.lia_aux)
				{
					const SmtExpr& ae = q.Exprs()[ab.node_id];
					if (ab.kind == 1u)
						ite_by_sid[struct_id[ab.node_id]].push_back(&ab);
					else if (ab.kind == 4u && ae.a < n_expr && ae.b < n_expr)
						mul_by_pair[norm_pair(struct_id[ae.a], struct_id[ae.b])].push_back(&ab);
					else if ((ab.kind == 2u || ab.kind == 3u) && ae.a < n_expr && ae.b < n_expr)
						div_by_key[div_key_fn(struct_id[ae.a], struct_id[ae.b], ab.flag != 0u)]
							.push_back(&ab);
				}
			}

			std::vector<std::vector<SmallAffine>> node_affines(n_expr);
			for (std::uint32_t nid = 0; nid < n_expr; ++nid)
			{
				if (NodeSortKind(q, nid) != SmtSortKind::Int)
					continue;
				const SmtExpr&            e   = q.Exprs()[nid];
				std::vector<SmallAffine>& out = node_affines[nid];

				if (e.kind == SmtExprKind::IntConst)
				{
					out.push_back(SmallAffine::Const(e.int_value));
				}
				else if (e.kind == SmtExprKind::Var)
				{
					if (e.var < orig_v_cnt && VarSortKind(q, e.var) == SmtSortKind::Int)
						out.push_back(SmallAffine::Var(e.var, 1));
				}
				else if (e.kind == SmtExprKind::Neg)
				{
					if (e.a < nid)
					{
						for (const SmallAffine& c0: node_affines[e.a])
						{
							SmallAffine neg;
							if (SmallAffineScale(c0, -1, neg) && out.size() < 8u)
								out.push_back(std::move(neg));
						}
					}
				}
				else if (e.kind == SmtExprKind::Ite)
				{
					if (!ite_by_sid.empty())
					{
						if (auto it = ite_by_sid.find(struct_id[nid]); it != ite_by_sid.end())
						{
							for (const SmtLiaAuxBinding* ab: it->second)
								if (out.size() < 8u)
									out.push_back(SmallAffine::Var(ab->v0, 1));
						}
					}
				}
				else if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					if (e.a < nid && e.b < nid)
					{
						const auto& lhs = node_affines[e.a];
						const auto& rhs = node_affines[e.b];
						for (const SmallAffine& l: lhs)
						{
							for (const SmallAffine& r: rhs)
							{
								if (out.size() >= 8u)
									break;
								SmallAffine comb;
								if (SmallAffineAdd(l, r, e.kind == SmtExprKind::Sub, comb))
									out.push_back(std::move(comb));
							}
							if (out.size() >= 8u)
								break;
						}
					}
				}
				else if (e.kind == SmtExprKind::Mul)
				{
					if (e.a < nid && e.b < nid)
					{
						const auto& lhs = node_affines[e.a];
						const auto& rhs = node_affines[e.b];
						for (const SmallAffine& l: lhs)
						{
							for (const SmallAffine& r: rhs)
							{
								if (out.size() >= 8u)
									break;
								if (l.terms.empty())
								{
									SmallAffine sc;
									if (SmallAffineScale(r, l.cnst, sc))
										out.push_back(std::move(sc));
								}
								else if (r.terms.empty())
								{
									SmallAffine sc;
									if (SmallAffineScale(l, r.cnst, sc))
										out.push_back(std::move(sc));
								}
							}
							if (out.size() >= 8u)
								break;
						}
						if (!mul_by_pair.empty())
						{
							std::uint32_t sa = struct_id[e.a], sb = struct_id[e.b];
							if (sa > sb)
								std::swap(sa, sb);
							const std::uint64_t pk = (static_cast<std::uint64_t>(sa) << 32u) | sb;
							if (auto it = mul_by_pair.find(pk); it != mul_by_pair.end())
							{
								for (const SmtLiaAuxBinding* ab: it->second)
								{
									if (out.size() >= 8u)
										break;
									out.push_back(SmallAffine::Var(ab->v0, 1));
								}
							}
						}
					}
				}
				else if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod
				         || e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
				{
					if (e.a < nid && e.b < nid)
					{
						const bool is_euclid =
							(e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid);
						const bool is_div =
							(e.kind == SmtExprKind::Div || e.kind == SmtExprKind::DivEuclid);
						const auto& nums = node_affines[e.a];
						const auto& dens = node_affines[e.b];
						for (const SmallAffine& d: dens)
						{
							if (d.terms.empty() && (d.cnst == 1 || d.cnst == -1))
							{
								if (!is_div)
								{
									if (out.size() < 8u)
										out.push_back(SmallAffine::Const(0));
								}
								else
								{
									for (const SmallAffine& nm: nums)
									{
										SmallAffine r;
										if (SmallAffineScale(nm, d.cnst, r) && out.size() < 8u)
											out.push_back(std::move(r));
									}
								}
							}
						}
						if (!div_by_key.empty())
						{
							const std::uint64_t dk =
								(static_cast<std::uint64_t>(struct_id[e.a]) << 33u)
								| (static_cast<std::uint64_t>(struct_id[e.b]) << 1u)
								| (is_euclid ? 1u : 0u);
							if (auto it = div_by_key.find(dk); it != div_by_key.end())
							{
								for (const SmtLiaAuxBinding* ab: it->second)
								{
									if (out.size() >= 8u)
										break;
									if (ab->kind == 2u)
									{
										if (is_div)
										{
											out.push_back(SmallAffine::Var(ab->v0, 1));
										}
										else
										{
											for (const SmallAffine& nm: nums)
												for (const SmallAffine& d: dens)
													if (d.terms.empty() && d.cnst != 0
													    && out.size() < 8u)
													{
														SmallAffine qterm =
															SmallAffine::Var(ab->v0, d.cnst);
														SmallAffine rem;
														if (SmallAffineAdd(nm, qterm, true, rem))
															out.push_back(std::move(rem));
													}
										}
									}
									else if (ab->kind == 3u)
									{
										out.push_back(SmallAffine::Var(is_div ? ab->v0 : ab->v1, 1));
									}
								}
							}
						}
					}
				}
			}

			auto compute_af_bounds = [&](const SmallAffine& a, const LiaTrailCtx& ctx) -> VarBounds128
			{
				VarBounds128 b;
				b.has_lo = true;
				b.has_hi = true;
				b.lo     = a.cnst;
				b.hi     = a.cnst;
				for (const auto& [v, c]: a.terms)
				{
					const VarBounds128 vb = ctx.GetBounds(v);
					if (!vb.has_lo && !vb.has_hi)
					{
						b.has_lo = false;
						b.has_hi = false;
						return b;
					}
					if (c >= 0)
					{
						SmtInt128 p = 0;
						if (!(b.has_lo && vb.has_lo && CheckedMul128(c, vb.lo, p)
						      && CheckedAdd128(b.lo, p, b.lo)))
							b.has_lo = false;
						if (!(b.has_hi && vb.has_hi && CheckedMul128(c, vb.hi, p)
						      && CheckedAdd128(b.hi, p, b.hi)))
							b.has_hi = false;
					}
					else
					{
						SmtInt128 p = 0;
						if (!(b.has_lo && vb.has_hi && CheckedMul128(c, vb.hi, p)
						      && CheckedAdd128(b.lo, p, b.lo)))
							b.has_lo = false;
						if (!(b.has_hi && vb.has_lo && CheckedMul128(c, vb.lo, p)
						      && CheckedAdd128(b.hi, p, b.hi)))
							b.has_hi = false;
					}
				}
				return b;
			};

			auto materialize_formula_cons = [&](LiaTrailCtx& ctx, SmtExprId nid, bool neg)
			{
				const SmtExpr& e = q.Exprs()[nid];
				if (e.kind == SmtExprKind::Var && e.var < orig_v_cnt
				    && VarSortKind(q, e.var) == SmtSortKind::Bool)
				{
					CanonLinCon bc;
					if (!neg)
					{
						bc.terms = {{e.var, -1}};
						bc.rhs   = -1;
					}
					else
					{
						bc.terms = {{e.var, 1}};
						bc.rhs   = 0;
					}
					bc.ComputeHash();
					ctx.PushEntailed(std::move(bc));
					return;
				}
				if (e.kind == SmtExprKind::Eq || e.kind == SmtExprKind::Ne
				    || e.kind == SmtExprKind::Lt || e.kind == SmtExprKind::Le
				    || e.kind == SmtExprKind::Gt || e.kind == SmtExprKind::Ge)
				{
					if (NodeSortKind(q, e.a) != SmtSortKind::Int)
						return;
					SmtExprKind eff = e.kind;
					if (neg)
					{
						if (eff == SmtExprKind::Eq)
							eff = SmtExprKind::Ne;
						else if (eff == SmtExprKind::Ne)
							eff = SmtExprKind::Eq;
						else if (eff == SmtExprKind::Lt)
							eff = SmtExprKind::Ge;
						else if (eff == SmtExprKind::Le)
							eff = SmtExprKind::Gt;
						else if (eff == SmtExprKind::Gt)
							eff = SmtExprKind::Le;
						else
							eff = SmtExprKind::Lt;
					}
					if (eff == SmtExprKind::Ne)
						return;
					const auto& ls = node_affines[e.a];
					const auto& rs = node_affines[e.b];
					for (const SmallAffine& l: ls)
					{
						for (const SmallAffine& r: rs)
						{
							CanonLinCon cand;
							if (eff == SmtExprKind::Le && MakeLinConFromAffineLe(l, r, 0, cand))
								ctx.PushEntailed(std::move(cand));
							else if (eff == SmtExprKind::Lt
							         && MakeLinConFromAffineLe(l, r, -1, cand))
								ctx.PushEntailed(std::move(cand));
							else if (eff == SmtExprKind::Ge
							         && MakeLinConFromAffineLe(r, l, 0, cand))
								ctx.PushEntailed(std::move(cand));
							else if (eff == SmtExprKind::Gt
							         && MakeLinConFromAffineLe(r, l, -1, cand))
								ctx.PushEntailed(std::move(cand));
							else if (eff == SmtExprKind::Eq)
							{
								if (MakeLinConFromAffineLe(l, r, 0, cand))
									ctx.PushEntailed(std::move(cand));
								if (MakeLinConFromAffineLe(r, l, 0, cand))
									ctx.PushEntailed(std::move(cand));
							}
						}
					}
				}
			};

			// FIFO BFS formula activation (guarantees maximum remaining depth on first visit — F06!).
			std::uint32_t             total_formula_budget = 65536u;
			std::vector<std::uint32_t> visit_epoch(n_expr * 2u, 0u);
			std::uint32_t              cur_visit_epoch = 0u;
			struct AddFrame
			{
				SmtExprId nid;
				bool      neg;
				unsigned  depth;
			};
			std::vector<AddFrame> add_bfs;
			add_bfs.reserve(64u);

			auto add_formula_rec = [&](LiaTrailCtx& ctx, SmtExprId root_nid, bool root_neg,
			                           unsigned max_depth) -> void
			{
				if (++cur_visit_epoch == 0u)
				{
					std::fill(visit_epoch.begin(), visit_epoch.end(), 0u);
					cur_visit_epoch = 1u;
				}
				add_bfs.clear();
				auto enqueue_f = [&](SmtExprId nid, bool neg, unsigned depth)
				{
					if (depth == 0u || nid >= n_expr)
						return;
					const std::uint32_t vkey = (nid << 1u) | (neg ? 1u : 0u);
					if (visit_epoch[vkey] == cur_visit_epoch)
						return;
					visit_epoch[vkey] = cur_visit_epoch;
					add_bfs.push_back({nid, neg, depth});
				};
				enqueue_f(root_nid, root_neg, max_depth);
				for (std::size_t qi = 0; qi < add_bfs.size() && total_formula_budget > 0u; ++qi)
				{
					const AddFrame f = add_bfs[qi];
					--total_formula_budget;
					const SmtExpr& e = q.Exprs()[f.nid];
					if (e.kind == SmtExprKind::Not)
					{
						enqueue_f(e.a, !f.neg, f.depth - 1u);
						continue;
					}
					if (e.kind == SmtExprKind::BoolConst)
					{
						const bool truth = f.neg ? !e.bool_val : e.bool_val;
						if (!truth)
							ctx.has_const_false = true;
						ctx.ActivateFormula(f.nid, f.neg);
						continue;
					}
					if (e.kind == SmtExprKind::And && !f.neg)
					{
						enqueue_f(e.a, false, f.depth - 1u);
						enqueue_f(e.b, false, f.depth - 1u);
						continue;
					}
					if (e.kind == SmtExprKind::Or && f.neg)
					{
						enqueue_f(e.a, true, f.depth - 1u);
						enqueue_f(e.b, true, f.depth - 1u);
						continue;
					}
					if (e.kind == SmtExprKind::Implies && f.neg)
					{
						enqueue_f(e.a, false, f.depth - 1u);
						enqueue_f(e.b, true, f.depth - 1u);
						continue;
					}
					if (ctx.ActivateFormula(f.nid, f.neg))
						materialize_formula_cons(ctx, f.nid, f.neg);
				}
			};

			auto matches_mccormick = [&](const CanonLinCon& c, std::uint32_t z_var,
			                             const SmallAffine& a, const SmallAffine& b,
			                             const LiaTrailCtx& ctx) -> bool
			{
				const VarBounds128 ba      = compute_af_bounds(a, ctx);
				const VarBounds128 bb      = compute_af_bounds(b, ctx);
				const SmallAffine  zv      = SmallAffine::Var(z_var, 1);
				const SmallAffine  zero_af = SmallAffine::Const(0);
				auto               chk     = [&](const SmallAffine& l, const SmallAffine& r,
                               SmtInt128 ex) -> bool
				{
					CanonLinCon cand;
					return MakeLinConFromAffineLe(l, r, ex, cand) && cand == c;
				};
				if (ba.has_lo && ba.lo >= 0 && bb.has_lo && bb.lo >= 0)
				{
					SmtInt128 pl = 0;
					if (CheckedMul128(ba.lo, bb.lo, pl) && chk(SmallAffine::Const(pl), zv, 0))
						return true;
					if (ba.lo >= 1 && chk(b, zv, 0))
						return true;
					if (bb.lo >= 1 && chk(a, zv, 0))
						return true;
				}
				else if (ba.has_hi && ba.hi <= 0 && bb.has_hi && bb.hi <= 0)
				{
					if (chk(zero_af, zv, 0))
						return true;
				}
				else if ((ba.has_lo && ba.lo >= 0 && bb.has_hi && bb.hi <= 0)
				         || (ba.has_hi && ba.hi <= 0 && bb.has_lo && bb.lo >= 0))
				{
					if (chk(zv, zero_af, 0))
						return true;
				}
				if (ba.has_lo && ba.has_hi && bb.has_lo && bb.has_hi)
				{
					auto try_facet = [&](SmtInt128 ca, SmtInt128 cb, SmtInt128 rprod,
					                     bool upper_on_z) -> bool
					{
						SmallAffine sa, sb, sum;
						if (!SmallAffineScale(a, ca, sa) || !SmallAffineScale(b, cb, sb)
						    || !SmallAffineAdd(sa, sb, false, sum))
							return false;
						if (!upper_on_z)
							return chk(sum, zv, rprod);
						SmtInt128 nr = 0;
						return CheckedNeg128(rprod, nr) && chk(zv, sum, nr);
					};
					SmtInt128 p = 0;
					if (CheckedMul128(ba.lo, bb.lo, p) && try_facet(bb.lo, ba.lo, p, false))
						return true;
					if (CheckedMul128(ba.hi, bb.hi, p) && try_facet(bb.hi, ba.hi, p, false))
						return true;
					if (CheckedMul128(ba.lo, bb.hi, p) && try_facet(bb.hi, ba.lo, p, true))
						return true;
					if (CheckedMul128(ba.hi, bb.lo, p) && try_facet(bb.lo, ba.hi, p, true))
						return true;
				}
				return false;
			};

			auto matches_lia_aux_axiom = [&](const CanonLinCon& c, const SmtLiaAuxBinding& ab,
			                                 const LiaTrailCtx& ctx) -> bool
			{
				const SmtExpr& e = q.Exprs()[ab.node_id];
				if (ab.kind == 2u)  // LIA_AUX_DIV_CONST
				{
					const auto& nums = node_affines[e.a];
					const auto& dens = node_affines[e.b];
					for (const SmallAffine& nm: nums)
					{
						const VarBounds128 nb = compute_af_bounds(nm, ctx);
						for (const SmallAffine& d: dens)
						{
							if (!d.terms.empty() || d.cnst == 0 || d.cnst == kI128Min)
								continue;
							const SmtInt128   ac        = d.cnst < 0 ? -d.cnst : d.cnst;
							const SmtInt128   acm1      = ac - 1;
							const SmallAffine cq        = SmallAffine::Var(ab.v0, d.cnst);
							const bool        is_euclid = (ab.flag != 0u);
							CanonLinCon       cand;
							if (is_euclid || (nb.has_lo && nb.lo >= 0))
							{
								if (MakeLinConFromAffineLe(cq, nm, 0, cand) && cand == c)
									return true;
								if (MakeLinConFromAffineLe(nm, cq, acm1, cand) && cand == c)
									return true;
							}
							if (!is_euclid && nb.has_hi && nb.hi <= 0)
							{
								if (MakeLinConFromAffineLe(cq, nm, acm1, cand) && cand == c)
									return true;
								if (MakeLinConFromAffineLe(nm, cq, 0, cand) && cand == c)
									return true;
							}
						}
					}
				}
				else if (ab.kind == 3u)  // LIA_AUX_DIV_SYM
				{
					const auto&       nums = node_affines[e.a];
					const auto&       dens = node_affines[e.b];
					const SmallAffine qv   = SmallAffine::Var(ab.v0, 1);
					const SmallAffine rv   = SmallAffine::Var(ab.v1, 1);
					const SmallAffine zaf  = SmallAffine::Const(0);
					SmallAffine       pr;
					if (ab.v1 < ab.v2)
						pr.terms = {{ab.v1, 1}, {ab.v2, 1}};
					else
						pr.terms = {{ab.v2, 1}, {ab.v1, 1}};
					for (const SmallAffine& nm: nums)
					{
						const VarBounds128 nb = compute_af_bounds(nm, ctx);
						if (!nb.has_lo || nb.lo < 0)
							continue;
						for (const SmallAffine& d: dens)
						{
							const VarBounds128 db = compute_af_bounds(d, ctx);
							if (!db.has_lo || db.lo < 1)
								continue;
							CanonLinCon cand;
							if (MakeLinConFromAffineLe(zaf, qv, 0, cand) && cand == c)
								return true;
							if (MakeLinConFromAffineLe(qv, nm, 0, cand) && cand == c)
								return true;
							if (MakeLinConFromAffineLe(zaf, rv, 0, cand) && cand == c)
								return true;
							if (MakeLinConFromAffineLe(rv, d, -1, cand) && cand == c)
								return true;
							if (MakeLinConFromAffineLe(pr, nm, 0, cand) && cand == c)
								return true;
							if (MakeLinConFromAffineLe(nm, pr, 0, cand) && cand == c)
								return true;
							if (matches_mccormick(c, ab.v2, qv, d, ctx))
								return true;
						}
					}
				}
				else if (ab.kind == 4u)  // LIA_AUX_MUL
				{
					const auto& ls = node_affines[e.a];
					const auto& rs = node_affines[e.b];
					for (const SmallAffine& l: ls)
						for (const SmallAffine& r: rs)
							if (matches_mccormick(c, ab.v0, l, r, ctx))
								return true;
				}
				return false;
			};

			auto is_sound_constraint = [&](const CanonLinCon& c, const LiaTrailCtx& ctx) -> bool
			{
				// 0. Trivial tautology `0 <= k` with `k >= 0`.
				if (c.terms.empty() && c.rhs >= 0)
					return true;
				// 1. Direct contradiction `0 <= -1` ONLY when an active BoolConst is false!
				if (c.terms.empty() && c.rhs < 0 && ctx.has_const_false)
					return true;
				// 2. Declared variable type bounds (exact `VarMinValue` / `VarMaxValue` ONLY!).
				if (c.terms.size() == 1u)
				{
					const std::uint32_t v  = c.terms[0].first;
					const SmtInt128     co = c.terms[0].second;
					if (v < orig_v_cnt)
					{
						const SmtVarDecl& d = q.Vars()[v];
						if (co == -1 && VarHasBoundedMin(d))
						{
							SmtInt128 neg_min = 0;
							if (CheckedNeg128(VarMinValue(d), neg_min) && c.rhs >= neg_min)
								return true;
						}
						if (co == 1 && VarHasBoundedMax(d) && c.rhs >= VarMaxValue(d))
							return true;
					}
				}
				// 3. O(1) lookup in materialized entailed constraints (active formulas + ITE branch eqs)!
				if (ctx.HasEntailed(c))
					return true;
				// 4. Bound-dependent `lia_aux` axioms (`DIV_CONST`, `DIV_SYM`, `MUL`), indexed strictly
				//    by aux variables actually present in `c.terms`!
				if (!aux_by_var.empty())
				{
					const SmtLiaAuxBinding* checked[8];
					std::size_t             n_checked = 0u;
					for (const auto& [v, _]: c.terms)
					{
						if (v < orig_v_cnt)
							continue;
						auto it = aux_by_var.find(v);
						if (it == aux_by_var.end())
							continue;
						const SmtLiaAuxBinding* ab = it->second;
						if (ab->kind == 1u)
							continue;
						bool dup = false;
						for (std::size_t ci = 0; ci < n_checked; ++ci)
							if (checked[ci] == ab)
							{
								dup = true;
								break;
							}
						if (dup)
							continue;
						if (n_checked < 8u)
							checked[n_checked++] = ab;
						if (matches_lia_aux_axiom(c, *ab, ctx))
							return true;
					}
				}
				return false;
			};

			auto validate_constraint_seq = [&](const std::vector<KernelLinearConstraint>& seq,
			                                   LiaTrailCtx&                               ctx,
			                                   bool allow_gcd_defs,
			                                   bool record_undo) -> bool
			{
				for (std::size_t idx = 0; idx < seq.size(); ++idx)
				{
					CanonLinCon c;
					if (!CanonicalizeLinCon(seq[idx], c))
					{
						error_out = "LIA proof checker: arithmetic overflow canonicalizing constraint";
						return false;
					}
					if (is_sound_constraint(c, ctx))
					{
						for (const auto& [v, _]: c.terms)
						{
							if (v >= orig_v_cnt && !ctx.IsDefined(v))
							{
								error_out = "LIA proof checker: constraint references undefined variable";
								return false;
							}
						}
						ctx.UpdateBoundsFromCon(c, record_undo);
						continue;
					}
					// Conservative fresh integer linear definition pair: `z - L <= 0` and `-z + L <= 0`.
					if (allow_gcd_defs && idx + 1u < seq.size() && c.rhs == 0)
					{
						CanonLinCon c2;
						if (CanonicalizeLinCon(seq[idx + 1u], c2) && c2.rhs == 0
						    && c.terms.size() == c2.terms.size() && c.terms.size() >= 2u)
						{
							bool exact_neg = true;
							for (std::size_t t = 0; t < c.terms.size(); ++t)
							{
								SmtInt128 nc = 0;
								if (c.terms[t].first != c2.terms[t].first
								    || !CheckedNeg128(c.terms[t].second, nc)
								    || nc != c2.terms[t].second)
								{
									exact_neg = false;
									break;
								}
							}
							if (exact_neg)
							{
								std::uint32_t fresh_v = kEmptySlot;
								bool          ok_def  = true;
								for (const auto& [v, coef]: c.terms)
								{
									const bool already = (v < orig_v_cnt) || ctx.IsDefined(v);
									if (!already)
									{
										if (fresh_v != kEmptySlot || (coef != 1 && coef != -1))
										{
											ok_def = false;
											break;
										}
										fresh_v = v;
									}
								}
								if (ok_def && fresh_v != kEmptySlot)
								{
									ctx.DefineVar(fresh_v, record_undo);
									++idx;
									continue;
								}
							}
						}
					}
					error_out = "LIA proof checker: linear constraint is NOT entailed by query or active branch context";
					return false;
				}
				return true;
			};

			// 3. Build root context from `query` (all premises + negated goal) & validate base constraints.
			LiaTrailCtx ctx(
				n_expr,
				max_aux_var,
				q.Premises().size() * 2u + farkas_cert.base_constraints.size() + 32u
			);
			for (std::uint32_t vi = 0; vi < orig_v_cnt; ++vi)
				ctx.DefineVar(vi, false);
			for (const auto& [av, _]: aux_by_var)
				ctx.DefineVar(av, false);
			for (SmtExprId p: q.Premises())
				add_formula_rec(ctx, p, false, 48u);
			add_formula_rec(ctx, q.Goal(), true, 48u);

			if (!validate_constraint_seq(farkas_cert.base_constraints, ctx, true, false))
				return false;

			// 4. Walk proof tree from `farkas_cert.root` using O(Delta) LIFO trail checkpoints!
			//    Depth (64) & visit budget (4096) aligned strictly with `ProofKernel::VerifyFarkasNode`.
			if (farkas_cert.nodes.empty() || farkas_cert.root >= farkas_cert.nodes.size())
			{
				error_out = "LIA proof checker: empty proof tree or invalid root";
				return false;
			}
			std::uint32_t visit_budget = 4096u;
			auto verify_node = [&](const auto& self, std::uint32_t nid, unsigned depth) -> bool
			{
				if (visit_budget == 0u || depth > 64u || nid >= farkas_cert.nodes.size())
				{
					error_out = "LIA proof checker: proof tree budget/depth/node index exceeded";
					return false;
				}
				--visit_budget;
				const KernelProofNode& pn = farkas_cert.nodes[nid];
				if (pn.kind == KernelProofNode::Kind::FarkasLeaf
				    || pn.kind == KernelProofNode::Kind::SmallDomainCheck)
					return true;
				if (pn.kind == KernelProofNode::Kind::IntBoundSplit)
				{
					if (!ctx.IsDefined(pn.split_var))
					{
						error_out = "LIA proof checker: IntBoundSplit on undefined variable";
						return false;
					}
					SmtInt128 fp1 = 0, nfp1 = 0;
					if (!CheckedAdd128(pn.split_floor, 1, fp1) || !CheckedNeg128(fp1, nfp1))
					{
						error_out = "LIA proof checker: IntBoundSplit floor overflows 128-bit";
						return false;
					}
					const auto cp = ctx.Save();
					CanonLinCon lc;
					lc.terms = {{pn.split_var, 1}};
					lc.rhs   = pn.split_floor;
					ctx.UpdateBoundsFromCon(lc, true);
					if (!self(self, pn.left_child, depth + 1u))
					{
						ctx.Restore(cp);
						return false;
					}
					ctx.Restore(cp);
					CanonLinCon rc;
					rc.terms = {{pn.split_var, -1}};
					rc.rhs   = nfp1;
					ctx.UpdateBoundsFromCon(rc, true);
					const bool right_ok = self(self, pn.right_child, depth + 1u);
					ctx.Restore(cp);
					return right_ok;
				}
				if (pn.kind == KernelProofNode::Kind::DisjunctionSplit)
				{
					if (pn.disjunction_index >= farkas_cert.disjunctions.size())
					{
						error_out = "LIA proof checker: DisjunctionSplit index out of range";
						return false;
					}
					const SmtLiaDisjOrigin& dorg = binding.lia_disj_origins[pn.disjunction_index];
					const auto& [lhs_cons, rhs_cons] =
						farkas_cert.disjunctions[pn.disjunction_index];

					const auto cp = ctx.Save();

					if (dorg.kind == 1u)  // DISJ_ORIG_FORMULA
					{
						const SmtExprId     fid     = dorg.a;
						const bool          neg     = (dorg.b & 1u) != 0u;
						const std::uint32_t sub_idx = dorg.b >> 1u;
						if (fid >= n_expr || !ctx.IsFormulaActive(fid, neg))
						{
							error_out = "LIA proof checker: DisjunctionSplit references inactive formula";
							return false;
						}
						const SmtExpr& fe = q.Exprs()[fid];
						if ((fe.kind == SmtExprKind::Ne && !neg)
						    || (fe.kind == SmtExprKind::Eq && neg))
						{
							if (NodeSortKind(q, fe.a) == SmtSortKind::Int)
							{
								const auto& ls = node_affines[fe.a];
								const auto& rs = node_affines[fe.b];
								if (lhs_cons.size() != 1u || rhs_cons.size() != 1u)
								{
									error_out = "LIA proof checker: Int disequality split must have 1 constraint per side";
									return false;
								}
								CanonLinCon cl, cr;
								if (!CanonicalizeLinCon(lhs_cons[0], cl)
								    || !CanonicalizeLinCon(rhs_cons[0], cr))
									return false;
								bool ok_ne = false;
								for (const SmallAffine& l: ls)
									for (const SmallAffine& r: rs)
									{
										CanonLinCon exp_l, exp_r;
										if (MakeLinConFromAffineLe(l, r, -1, exp_l)
										    && MakeLinConFromAffineLe(r, l, -1, exp_r)
										    && ((cl == exp_l && cr == exp_r)
										        || (cl == exp_r && cr == exp_l)))
										{
											ok_ne = true;
											break;
										}
									}
								if (!ok_ne)
								{
									error_out = "LIA proof checker: Int disequality split does not match a != b";
									return false;
								}
								ctx.UpdateBoundsFromCon(cl, true);
								if (!self(self, pn.left_child, depth + 1u))
								{
									ctx.Restore(cp);
									return false;
								}
								ctx.Restore(cp);
								ctx.UpdateBoundsFromCon(cr, true);
								const bool right_ok = self(self, pn.right_child, depth + 1u);
								ctx.Restore(cp);
								return right_ok;
							}
						}

						auto apply_formula_side = [&](bool is_right) -> bool
						{
							if (fe.kind == SmtExprKind::And && neg)
								add_formula_rec(ctx, is_right ? fe.b : fe.a, true, 32u);
							else if (fe.kind == SmtExprKind::Or && !neg)
								add_formula_rec(ctx, is_right ? fe.b : fe.a, false, 32u);
							else if (fe.kind == SmtExprKind::Implies && !neg)
								add_formula_rec(ctx, is_right ? fe.b : fe.a, !is_right, 32u);
							else if (fe.kind == SmtExprKind::Ite
							         && NodeSortKind(q, fid) == SmtSortKind::Bool)
							{
								if (sub_idx == 0u)
								{
									if (!is_right)
										add_formula_rec(ctx, fe.a, true, 32u);
									else
										add_formula_rec(ctx, fe.b, neg, 32u);
								}
								else if (sub_idx == 1u)
								{
									if (!is_right)
										add_formula_rec(ctx, fe.a, false, 32u);
									else
										add_formula_rec(ctx, fe.c, neg, 32u);
								}
								else
									return false;
							}
							else if (fe.kind == SmtExprKind::Xor
							         || ((fe.kind == SmtExprKind::Eq || fe.kind == SmtExprKind::Ne)
							             && NodeSortKind(q, fe.a) == SmtSortKind::Bool))
							{
								const bool want_same =
									(fe.kind == SmtExprKind::Eq) ? !neg : neg;
								if (!is_right)
								{
									add_formula_rec(ctx, fe.a, false, 32u);
									add_formula_rec(ctx, fe.b, !want_same, 32u);
								}
								else
								{
									add_formula_rec(ctx, fe.a, true, 32u);
									add_formula_rec(ctx, fe.b, want_same, 32u);
								}
							}
							else
							{
								error_out = "LIA proof checker: formula is not a valid disjunction";
								return false;
							}
							return true;
						};

						if (!apply_formula_side(false)
						    || !validate_constraint_seq(lhs_cons, ctx, false, true)
						    || !self(self, pn.left_child, depth + 1u))
						{
							ctx.Restore(cp);
							return false;
						}
						ctx.Restore(cp);
						const bool right_ok =
							apply_formula_side(true)
							&& validate_constraint_seq(rhs_cons, ctx, false, true)
							&& self(self, pn.right_child, depth + 1u);
						ctx.Restore(cp);
						return right_ok;
					}
					else if (dorg.kind == 2u)  // DISJ_ORIG_ITE_AUX
					{
						const auto ait = aux_by_var.find(dorg.a);
						if (ait == aux_by_var.end() || ait->second->kind != 1u
						    || ait->second->node_id != dorg.b)
						{
							error_out = "LIA proof checker: ITE_AUX split does not match lia_aux";
							return false;
						}
						const SmtExpr& ie = q.Exprs()[dorg.b];
						auto           materialize_aux_eq = [&](std::uint32_t aux_v,
                                                      SmtExprId     val_nid)
						{
							const SmallAffine av = SmallAffine::Var(aux_v, 1);
							for (const SmallAffine& vf: node_affines[val_nid])
							{
								CanonLinCon cand;
								if (MakeLinConFromAffineLe(av, vf, 0, cand))
									ctx.PushEntailed(std::move(cand));
								if (MakeLinConFromAffineLe(vf, av, 0, cand))
									ctx.PushEntailed(std::move(cand));
							}
						};
						add_formula_rec(ctx, ie.a, false, 32u);
						materialize_aux_eq(dorg.a, ie.b);
						if (!validate_constraint_seq(lhs_cons, ctx, false, true)
						    || !self(self, pn.left_child, depth + 1u))
						{
							ctx.Restore(cp);
							return false;
						}
						ctx.Restore(cp);
						add_formula_rec(ctx, ie.a, true, 32u);
						materialize_aux_eq(dorg.a, ie.c);
						const bool right_ok =
							validate_constraint_seq(rhs_cons, ctx, false, true)
							&& self(self, pn.right_child, depth + 1u);
						ctx.Restore(cp);
						return right_ok;
					}
					else if (dorg.kind == 3u)  // DISJ_ORIG_DIV_SIGN
					{
						const auto ait = aux_by_var.find(dorg.a);
						if (ait == aux_by_var.end() || ait->second->kind != 2u
						    || ait->second->flag != 0u || ait->second->node_id != dorg.b)
						{
							error_out = "LIA proof checker: DIV_SIGN split does not match truncating DIV_CONST aux";
							return false;
						}
						const SmtExpr& de   = q.Exprs()[dorg.b];
						const auto&    nums = node_affines[de.a];
						const auto&    dens = node_affines[de.b];
						if (lhs_cons.size() != 3u || rhs_cons.size() != 3u)
						{
							error_out = "LIA proof checker: DIV_SIGN split must have 3 constraints per branch";
							return false;
						}
						CanonLinCon cl[3], cr[3];
						for (int k = 0; k < 3; ++k)
							if (!CanonicalizeLinCon(lhs_cons[k], cl[k])
							    || !CanonicalizeLinCon(rhs_cons[k], cr[k]))
								return false;
						bool              ok_div  = false;
						const SmallAffine zaf     = SmallAffine::Const(0);
						const SmallAffine none_af = SmallAffine::Const(-1);
						for (const SmallAffine& nm: nums)
						{
							for (const SmallAffine& d: dens)
							{
								if (!d.terms.empty() || d.cnst == 0 || d.cnst == kI128Min)
									continue;
								const SmtInt128   acm1 = (d.cnst < 0 ? -d.cnst : d.cnst) - 1;
								const SmallAffine cq   = SmallAffine::Var(dorg.a, d.cnst);
								CanonLinCon       l0, l1, l2, r0, r1, r2;
								if (MakeLinConFromAffineLe(zaf, nm, 0, l0)
								    && MakeLinConFromAffineLe(cq, nm, 0, l1)
								    && MakeLinConFromAffineLe(nm, cq, acm1, l2)
								    && MakeLinConFromAffineLe(nm, none_af, 0, r0)
								    && MakeLinConFromAffineLe(cq, nm, acm1, r1)
								    && MakeLinConFromAffineLe(nm, cq, 0, r2) && cl[0] == l0
								    && cl[1] == l1 && cl[2] == l2 && cr[0] == r0 && cr[1] == r1
								    && cr[2] == r2)
								{
									ok_div = true;
									break;
								}
							}
							if (ok_div)
								break;
						}
						if (!ok_div)
						{
							error_out = "LIA proof checker: DIV_SIGN split constraints do not match truncating division definition";
							return false;
						}
						for (int k = 0; k < 3; ++k)
							ctx.UpdateBoundsFromCon(cl[k], true);
						if (!self(self, pn.left_child, depth + 1u))
						{
							ctx.Restore(cp);
							return false;
						}
						ctx.Restore(cp);
						for (int k = 0; k < 3; ++k)
							ctx.UpdateBoundsFromCon(cr[k], true);
						const bool right_ok = self(self, pn.right_child, depth + 1u);
						ctx.Restore(cp);
						return right_ok;
					}
					else
					{
						error_out = "LIA proof checker: unknown disjunction origin kind";
						return false;
					}
				}
				return false;
			};

			if (!verify_node(verify_node, farkas_cert.root, 0u))
				return false;

			// 5. Independently verify all Farkas linear combinations, positivity, and tree leaves!
			return VerifyFarkasCertificateBound(farkas_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 5. UF / Array / ForallRange Reduction Checker (PROOF_FLAG_HAS_UF_WRAPPER)
		//    - Pre-indexed sub-query lookup tables (O(1) var/bind/const lookup)
		//    - Epoch-marked O(V + E) acyclicity check (zero per-var hash sets!)
		//    - Full substitution & selection memoization (eliminates exponential DAG blowup!)
		// =====================================================================

		struct I128Key
		{
			std::uint64_t lo = 0u;
			std::uint64_t hi = 0u;
			bool          operator==(const I128Key& o) const noexcept { return lo == o.lo && hi == o.hi; }
			static I128Key From(SmtInt128 v) noexcept
			{
				const SmtUInt128 u = static_cast<SmtUInt128>(v);
				return {static_cast<std::uint64_t>(u), static_cast<std::uint64_t>(u >> 64u)};
			}
		};

		struct I128KeyHash
		{
			std::size_t operator()(const I128Key& k) const noexcept
			{
				return static_cast<std::size_t>(SplitMix64(k.lo ^ SplitMix64(k.hi)));
			}
		};

		bool VerifyUfReductionAgainstQuery(
			const SmtQuery&             orig,
			const SmtQuery&             sub,
			const SmtUfLoweringWrapper& uw,
			std::string&                error_out
		)
		{
			const std::size_t n_orig_vars  = orig.Vars().size();
			const std::size_t n_orig_exprs = orig.Exprs().size();
			const std::size_t n_sub_vars   = sub.Vars().size();
			const std::size_t n_sub_exprs  = sub.Exprs().size();

			if (orig.Goal() == kInvalidSmtExpr || sub.Goal() == kInvalidSmtExpr
			    || uw.lvar_origins.size() != n_sub_vars)
			{
				error_out = "UF reduction checker: invalid goals or lvar origin table size mismatch";
				return false;
			}
			if (!sub.UfDecls().empty())
			{
				error_out = "UF reduction checker: lowered sub-query must have zero UFs";
				return false;
			}

			bool sub_has_bv  = false;
			bool sub_has_int = false;
			for (std::size_t vi = 0; vi < n_sub_vars; ++vi)
			{
				const SmtSortKind sk = VarSortKind(sub, static_cast<SmtVarId>(vi));
				if (sk == SmtSortKind::Array || sk == SmtSortKind::Uninterpreted)
				{
					error_out = "UF reduction checker: lowered sub-query contains Array or Uninterpreted var";
					return false;
				}
				if (sk == SmtSortKind::BitVec)
					sub_has_bv = true;
				if (sk == SmtSortKind::Int)
					sub_has_int = true;
			}

			// Single O(|sub.Exprs()|) pass: forbid uneliminated ops AND build fast O(1) lookup tables!
			std::vector<SmtExprId>                        lvar_to_sub_node(n_sub_vars, kInvalidSmtExpr);
			std::unordered_map<I128Key, SmtExprId, I128KeyHash> int_const_map;
			SmtExprId                                     bool_const_node[2] = {kInvalidSmtExpr, kInvalidSmtExpr};
			std::array<std::array<SmtExprId, 16>, 5>      bv_const_node{};
			for (auto& arr: bv_const_node)
				arr.fill(kInvalidSmtExpr);

			for (std::uint32_t ni = 0; ni < n_sub_exprs; ++ni)
			{
				const SmtExpr& se = sub.Exprs()[ni];
				const SmtExprKind k = se.kind;
				if (k == SmtExprKind::UfApp || k == SmtExprKind::ArraySelect
				    || k == SmtExprKind::ArrayStore || k == SmtExprKind::ArrayConst
				    || k == SmtExprKind::ForallRange)
				{
					error_out = "UF reduction checker: lowered sub-query contains uneliminated UF/Array/Forall op";
					return false;
				}
				if (k == SmtExprKind::Var && se.var < n_sub_vars && lvar_to_sub_node[se.var] == kInvalidSmtExpr)
					lvar_to_sub_node[se.var] = ni;
				else if (k == SmtExprKind::IntConst)
					int_const_map.emplace(I128Key::From(se.int_value), ni);
				else if (k == SmtExprKind::BoolConst)
				{
					const int idx = se.bool_val ? 1 : 0;
					if (bool_const_node[idx] == kInvalidSmtExpr)
						bool_const_node[idx] = ni;
				}
				else if (k == SmtExprKind::BvConst && se.bit_width >= 1u && se.bit_width <= 4u
				         && se.bv_value < 16u)
				{
					auto& slot = bv_const_node[se.bit_width][static_cast<std::size_t>(se.bv_value)];
					if (slot == kInvalidSmtExpr)
						slot = ni;
				}
			}
			if (sub_has_bv && sub_has_int)
			{
				error_out = "UF reduction checker: mixed BV and Int in lowered sub-query";
				return false;
			}

			std::vector<std::uint8_t> orig_is_bound(n_orig_vars, 0u);
			for (const SmtExpr& e: orig.Exprs())
				if (e.kind == SmtExprKind::ForallRange && e.var < n_orig_vars)
					orig_is_bound[e.var] = 1u;

			std::uint32_t                                  uninterp_bw = 0u;
			std::unordered_map<std::uint32_t, std::size_t> uninterp_var_counts;

			auto check_lvar_matches_orig_sort = [&](std::uint32_t lv, SmtSortId orig_sid,
			                                        const SmtVarDecl* orig_vdecl) -> bool
			{
				if (lv >= n_sub_vars || orig_sid >= orig.Sorts().size())
					return false;
				const SmtSort&    os = orig.Sorts()[orig_sid];
				const SmtVarDecl& ld = sub.Vars()[lv];
				const SmtSortKind lk = VarSortKind(sub, lv);
				if (os.kind == SmtSortKind::Bool)
					return lk == SmtSortKind::Bool;
				if (os.kind == SmtSortKind::BitVec)
					return lk == SmtSortKind::BitVec && VarBvWidth(sub, lv) == os.param0;
				if (os.kind == SmtSortKind::Int)
				{
					if (lk != SmtSortKind::Int)
						return false;
					if (orig_vdecl != nullptr)
						return ld.bit_width == orig_vdecl->bit_width
						    && ld.is_signed == orig_vdecl->is_signed;
					return ld.bit_width == 0u && ld.is_signed;
				}
				if (os.kind == SmtSortKind::Uninterpreted)
				{
					++uninterp_var_counts[os.param0];
					if (lk == SmtSortKind::Int)
						return ld.bit_width == 0u && ld.is_signed;
					if (lk == SmtSortKind::BitVec)
					{
						const std::uint32_t bw = VarBvWidth(sub, lv);
						if (bw == 0u || bw > 128u)
							return false;
						if (uninterp_bw == 0u)
							uninterp_bw = bw;
						return bw == uninterp_bw;
					}
					return false;
				}
				return false;
			};

			// 1. Validate EVERY `lvar` origin record (dense `bind_target` array, zero unordered_map!).
			std::vector<std::uint32_t> orig_var_to_lvar(n_orig_vars, kEmptySlot);
			std::vector<std::uint32_t> bind_target(n_sub_vars, kEmptySlot);
			std::uint32_t              skolem_lvar = kEmptySlot;
			SmtVarId                   skolem_bvar = kInvalidSmtVar;

			for (std::uint32_t lv = 0; lv < n_sub_vars; ++lv)
			{
				const SmtUfOriginRec& o = uw.lvar_origins[lv];
				if (o.kind == 1u)  // UF_ORIG_VAR
				{
					if (o.a >= n_orig_vars || orig_is_bound[o.a]
					    || orig_var_to_lvar[o.a] != kEmptySlot
					    || VarSortKind(orig, o.a) == SmtSortKind::Array)
					{
						error_out = "UF reduction checker: invalid or duplicate UF_ORIG_VAR";
						return false;
					}
					const SmtVarDecl& od = orig.Vars()[o.a];
					if (!check_lvar_matches_orig_sort(lv, od.sort, &od))
					{
						error_out = "UF reduction checker: lowered variable sort/bounds violate original variable";
						return false;
					}
					orig_var_to_lvar[o.a] = lv;
				}
				else if (o.kind == 2u)  // UF_ORIG_BIND
				{
					if (o.a >= n_sub_exprs)
					{
						error_out = "UF reduction checker: UF_ORIG_BIND target out of range";
						return false;
					}
					const SmtSortKind lk = VarSortKind(sub, lv);
					const SmtSortKind tk = NodeSortKind(sub, o.a);
					if (lk != tk)
					{
						error_out = "UF reduction checker: UF_ORIG_BIND sort mismatch";
						return false;
					}
					if (lk == SmtSortKind::BitVec && VarBvWidth(sub, lv) != NodeBvWidth(sub, o.a))
						return false;
					if (lk == SmtSortKind::Int
					    && (sub.Vars()[lv].bit_width != 0u || !sub.Vars()[lv].is_signed))
					{
						error_out = "UF reduction checker: Int bind variable illegally bounded";
						return false;
					}
					bind_target[lv] = o.a;
				}
				else if (o.kind == 3u)  // UF_ORIG_BASE_READ
				{
					if (o.a >= uw.base_reads.size() || o.b >= n_orig_vars
					    || uw.base_reads[o.a].val_lvar != lv || uw.base_reads[o.a].arr_var != o.b)
					{
						error_out = "UF reduction checker: invalid UF_ORIG_BASE_READ";
						return false;
					}
					const SmtSortId asid = orig.Vars()[o.b].sort;
					if (asid >= orig.Sorts().size()
					    || orig.Sorts()[asid].kind != SmtSortKind::Array)
						return false;
					if (!check_lvar_matches_orig_sort(lv, orig.Sorts()[asid].param1, nullptr))
					{
						error_out = "UF reduction checker: base-read value var sort/bounds invalid";
						return false;
					}
				}
				else if (o.kind == 4u)  // UF_ORIG_APP
				{
					if (o.a >= uw.uf_apps.size() || o.b >= orig.UfDecls().size()
					    || uw.uf_apps[o.a].res_lvar != lv || uw.uf_apps[o.a].uf_id != o.b)
					{
						error_out = "UF reduction checker: invalid UF_ORIG_APP";
						return false;
					}
					const SmtUfDecl& ufd = orig.UfDecls()[o.b];
					if (uw.uf_apps[o.a].arg_lvars.size() != ufd.param_sorts.size())
						return false;
					if (!check_lvar_matches_orig_sort(lv, ufd.result_sort, nullptr))
					{
						error_out = "UF reduction checker: UF app result var sort/bounds invalid";
						return false;
					}
				}
				else if (o.kind == 5u)  // UF_ORIG_EXT_KEY
				{
					if (o.a >= uw.ext_pairs.size() || uw.ext_pairs[o.a].w_lvar != lv)
					{
						error_out = "UF reduction checker: invalid UF_ORIG_EXT_KEY";
						return false;
					}
					const auto& ep = uw.ext_pairs[o.a];
					auto get_arr_sort = [&](std::uint32_t key) -> SmtSortId
					{
						if ((key & 0x80000000u) != 0u)
						{
							const std::uint32_t vid = key & 0x7FFFFFFFu;
							return vid < n_orig_vars ? orig.Vars()[vid].sort : kInvalidSmtSort;
						}
						return key < n_orig_exprs ? orig.ExprSort(key) : kInvalidSmtSort;
					};
					const SmtSortId ls = get_arr_sort(ep.lhs_orig);
					const SmtSortId rs = get_arr_sort(ep.rhs_orig);
					if (ls == kInvalidSmtSort || ls != rs || ls >= orig.Sorts().size()
					    || orig.Sorts()[ls].kind != SmtSortKind::Array)
					{
						error_out = "UF reduction checker: ext_pair sorts invalid";
						return false;
					}
					if (!check_lvar_matches_orig_sort(lv, orig.Sorts()[ls].param0, nullptr))
					{
						error_out = "UF reduction checker: ext_key var sort/bounds invalid";
						return false;
					}
				}
				else if (o.kind == 6u)  // UF_ORIG_FORALL_SK
				{
					if (skolem_lvar != kEmptySlot || o.a != orig.Goal()
					    || orig.Exprs()[orig.Goal()].kind != SmtExprKind::ForallRange
					    || orig.Exprs()[orig.Goal()].var != o.b)
					{
						error_out = "UF reduction checker: invalid UF_ORIG_FORALL_SK";
						return false;
					}
					if (VarSortKind(sub, lv) != SmtSortKind::Int || sub.Vars()[lv].bit_width != 0u
					    || !sub.Vars()[lv].is_signed)
					{
						error_out = "UF reduction checker: ForallRange Skolem var must be unbounded signed Int";
						return false;
					}
					skolem_lvar = lv;
					skolem_bvar = o.b;
				}
				else
				{
					error_out = "UF reduction checker: unknown lvar origin kind";
					return false;
				}
			}

			// Verify Small Model Property when Uninterpreted sorts were encoded into finite BV(bw).
			if (uninterp_bw != 0u)
			{
				for (const auto& [sym_id, cnt]: uninterp_var_counts)
				{
					(void)sym_id;
					if (uninterp_bw < 32u && cnt > (std::size_t{1} << uninterp_bw))
					{
						error_out = "UF reduction checker: Uninterpreted sort BV width too narrow for term count (unsound finite-domain truncation)";
						return false;
					}
				}
			}

			auto check_sub_sort_matches_orig = [&](SmtSortKind sk, std::uint32_t sbw,
			                                       SmtSortId orig_sid) -> bool
			{
				if (orig_sid >= orig.Sorts().size())
					return false;
				const SmtSort& os = orig.Sorts()[orig_sid];
				if (os.kind == SmtSortKind::Bool)
					return sk == SmtSortKind::Bool;
				if (os.kind == SmtSortKind::BitVec)
					return sk == SmtSortKind::BitVec && sbw == os.param0;
				if (os.kind == SmtSortKind::Int)
					return sk == SmtSortKind::Int;
				if (os.kind == SmtSortKind::Uninterpreted)
				{
					if (sk == SmtSortKind::Int)
						return true;
					if (sk == SmtSortKind::BitVec)
						return sbw > 0u && sbw <= 128u && (uninterp_bw == 0u || sbw == uninterp_bw);
					return false;
				}
				return false;
			};

			for (std::uint32_t bi = 0; bi < uw.base_reads.size(); ++bi)
			{
				const SmtUfBaseReadRec& br = uw.base_reads[bi];
				if (br.arr_var >= n_orig_vars || br.idx_lnode >= n_sub_exprs
				    || br.val_lvar >= n_sub_vars)
				{
					error_out = "UF reduction checker: base_read indices out of range";
					return false;
				}
				const SmtUfOriginRec& vo = uw.lvar_origins[br.val_lvar];
				if (vo.kind != 3u || vo.a != bi || vo.b != br.arr_var)
				{
					error_out = "UF reduction checker: base_read val_lvar does not match exclusive UF_ORIG_BASE_READ origin";
					return false;
				}
				const SmtSortId asid = orig.Vars()[br.arr_var].sort;
				if (asid >= orig.Sorts().size() || orig.Sorts()[asid].kind != SmtSortKind::Array
				    || !check_sub_sort_matches_orig(
						NodeSortKind(sub, br.idx_lnode), NodeBvWidth(sub, br.idx_lnode),
						orig.Sorts()[asid].param0
					))
				{
					error_out = "UF reduction checker: base_read index sort does not match array domain";
					return false;
				}
				if (br.idx_lvar != kEmptySlot)
				{
					if (br.idx_lvar >= n_sub_vars)
						return false;
					const SmtExpr& in     = sub.Exprs()[br.idx_lnode];
					const bool     ok_idx =
						(in.kind == SmtExprKind::Var && in.var == br.idx_lvar)
						|| (bind_target[br.idx_lvar] != kEmptySlot
						    && bind_target[br.idx_lvar] == br.idx_lnode);
					if (!ok_idx)
					{
						error_out = "UF reduction checker: base_read idx_lvar does not bind idx_lnode";
						return false;
					}
				}
			}

			for (std::uint32_t ui = 0; ui < uw.uf_apps.size(); ++ui)
			{
				const SmtUfAppRec& ua = uw.uf_apps[ui];
				if (ua.uf_id >= orig.UfDecls().size() || ua.res_lvar >= n_sub_vars)
				{
					error_out = "UF reduction checker: uf_app indices out of range";
					return false;
				}
				const SmtUfOriginRec& ro = uw.lvar_origins[ua.res_lvar];
				if (ro.kind != 4u || ro.a != ui || ro.b != ua.uf_id)
				{
					error_out = "UF reduction checker: uf_app res_lvar does not match exclusive UF_ORIG_APP origin";
					return false;
				}
				const SmtUfDecl& ufd = orig.UfDecls()[ua.uf_id];
				if (ua.arg_lvars.size() != ufd.param_sorts.size())
				{
					error_out = "UF reduction checker: uf_app arity mismatch";
					return false;
				}
				for (std::size_t p = 0; p < ua.arg_lvars.size(); ++p)
				{
					const std::uint32_t alv = ua.arg_lvars[p];
					if (alv >= n_sub_vars
					    || !check_sub_sort_matches_orig(
							VarSortKind(sub, alv), VarBvWidth(sub, alv), ufd.param_sorts[p]
						))
					{
						error_out = "UF reduction checker: uf_app argument sort mismatch";
						return false;
					}
				}
			}

			// Dense ext_pair witness map (`w_lvar -> norm_pair`, zero std::map!).
			std::vector<std::uint8_t>                              has_ext_pair(n_sub_vars, 0u);
			std::vector<std::pair<std::uint32_t, std::uint32_t>>   ext_pair_by_w(n_sub_vars);
			for (std::uint32_t ei = 0; ei < uw.ext_pairs.size(); ++ei)
			{
				const auto& ep = uw.ext_pairs[ei];
				if (ep.w_lvar >= n_sub_vars)
				{
					error_out = "UF reduction checker: ext_pair witness lvar out of range";
					return false;
				}
				const SmtUfOriginRec& wo = uw.lvar_origins[ep.w_lvar];
				if (wo.kind != 5u || wo.a != ei)
				{
					error_out = "UF reduction checker: ext_pair witness lvar is not a fresh exclusive UF_ORIG_EXT_KEY";
					return false;
				}
				if (has_ext_pair[ep.w_lvar])
				{
					error_out = "UF reduction checker: duplicate ext_pair witness lvar";
					return false;
				}
				has_ext_pair[ep.w_lvar]  = 1u;
				ext_pair_by_w[ep.w_lvar] = ep.lhs_orig <= ep.rhs_orig
				                             ? std::make_pair(ep.lhs_orig, ep.rhs_orig)
				                             : std::make_pair(ep.rhs_orig, ep.lhs_orig);
			}

			// Unified iterative 3-color DFS over combined `(lvar, sub_expr)` dependency graph:
			// O(V + E) total time, ZERO per-var `unordered_set` allocations!
			// Node IDs: `[0, n_sub_vars)` = lvars, `[n_sub_vars, n_sub_vars + n_sub_exprs)` = sub exprs.
			const std::size_t         n_dep_nodes = n_sub_vars + n_sub_exprs;
			std::vector<std::uint8_t> dep_color(n_dep_nodes, 0u);
			struct DepFrame
			{
				std::uint32_t node;
				std::uint32_t step;
			};
			std::vector<DepFrame> dep_stk;
			dep_stk.reserve(64u);

			auto push_dep = [&](std::uint32_t dn) -> bool
			{
				if (dn >= n_dep_nodes)
					return false;
				if (dep_color[dn] == 2u)
					return true;
				if (dep_color[dn] == 1u)
					return false;
				dep_color[dn] = 1u;
				dep_stk.push_back({dn, 0u});
				return true;
			};

			for (std::uint32_t root_lv = 0; root_lv < n_sub_vars; ++root_lv)
			{
				if (dep_color[root_lv] != 0u)
					continue;
				dep_stk.clear();
				if (!push_dep(root_lv))
				{
					error_out = "UF reduction checker: cyclic dependency among lowered variables";
					return false;
				}
				while (!dep_stk.empty())
				{
					DepFrame&           fr = dep_stk.back();
					const std::uint32_t dn = fr.node;
					if (dn < n_sub_vars)
					{
						const SmtUfOriginRec& o = uw.lvar_origins[dn];
						if (o.kind == 1u || o.kind == 5u || o.kind == 6u)
						{
							dep_color[dn] = 2u;
							dep_stk.pop_back();
						}
						else if (o.kind == 2u)  // UF_ORIG_BIND -> expr(bind_target[dn])
						{
							if (fr.step == 0u)
							{
								fr.step = 1u;
								if (!push_dep(static_cast<std::uint32_t>(n_sub_vars) + bind_target[dn]))
								{
									error_out =
										"UF reduction checker: cyclic dependency among lowered variables";
									return false;
								}
							}
							else
							{
								dep_color[dn] = 2u;
								dep_stk.pop_back();
							}
						}
						else if (o.kind == 3u)  // UF_ORIG_BASE_READ -> idx_lnode, idx_lvar
						{
							const SmtUfBaseReadRec& br = uw.base_reads[o.a];
							if (fr.step == 0u)
							{
								fr.step = 1u;
								if (!push_dep(static_cast<std::uint32_t>(n_sub_vars) + br.idx_lnode))
								{
									error_out =
										"UF reduction checker: cyclic dependency among lowered variables";
									return false;
								}
							}
							else if (fr.step == 1u)
							{
								fr.step = 2u;
								if (br.idx_lvar != kEmptySlot && !push_dep(br.idx_lvar))
								{
									error_out =
										"UF reduction checker: cyclic dependency among lowered variables";
									return false;
								}
							}
							else
							{
								dep_color[dn] = 2u;
								dep_stk.pop_back();
							}
						}
						else if (o.kind == 4u)  // UF_ORIG_APP -> arg_lvars
						{
							const SmtUfAppRec& ua = uw.uf_apps[o.a];
							if (fr.step < ua.arg_lvars.size())
							{
								const std::uint32_t alv = ua.arg_lvars[fr.step++];
								if (!push_dep(alv))
								{
									error_out =
										"UF reduction checker: cyclic dependency among lowered variables";
									return false;
								}
							}
							else
							{
								dep_color[dn] = 2u;
								dep_stk.pop_back();
							}
						}
						else
							return false;
					}
					else
					{
						// Sub-expression node `en = dn - n_sub_vars`
						const SmtExprId en = dn - static_cast<std::uint32_t>(n_sub_vars);
						const SmtExpr&  e  = sub.Exprs()[en];
						if (fr.step == 0u)
						{
							fr.step = 1u;
							if (e.kind == SmtExprKind::Var && !push_dep(e.var))
							{
								error_out =
									"UF reduction checker: cyclic dependency among lowered variables";
								return false;
							}
						}
						else if (fr.step == 1u)
						{
							fr.step = 2u;
							if (e.a != kInvalidSmtExpr
							    && !push_dep(static_cast<std::uint32_t>(n_sub_vars) + e.a))
							{
								error_out =
									"UF reduction checker: cyclic dependency among lowered variables";
								return false;
							}
						}
						else if (fr.step == 2u)
						{
							fr.step = 3u;
							if (e.b != kInvalidSmtExpr
							    && !push_dep(static_cast<std::uint32_t>(n_sub_vars) + e.b))
							{
								error_out =
									"UF reduction checker: cyclic dependency among lowered variables";
								return false;
							}
						}
						else if (fr.step == 3u)
						{
							fr.step = 4u;
							if (e.c != kInvalidSmtExpr
							    && !push_dep(static_cast<std::uint32_t>(n_sub_vars) + e.c))
							{
								error_out =
									"UF reduction checker: cyclic dependency among lowered variables";
								return false;
							}
						}
						else
						{
							dep_color[dn] = 2u;
							dep_stk.pop_back();
						}
					}
				}
			}

			// Helper: unwrap acyclic `UF_ORIG_BIND` chains in O(chain len) without consuming recursion depth!
			auto unwrap_bind = [&](SmtExprId nid) noexcept -> SmtExprId
			{
				while (nid < n_sub_exprs && sub.Exprs()[nid].kind == SmtExprKind::Var)
				{
					const std::uint32_t bt = bind_target[sub.Exprs()[nid].var];
					if (bt == kEmptySlot)
						break;
					nid = bt;
				}
				return nid;
			};

			// Flat open-addressed memo table for structural equivalence in `sub` (ZERO per-entry mallocs!).
			struct EquivSlot
			{
				std::uint64_t key = 0u;
				std::uint8_t  val = 0u;  // 0 = empty, 1 = false, 2 = true
			};
			std::vector<EquivSlot> equiv_tbl(256u);
			std::size_t            equiv_mask  = 255u;
			std::size_t            equiv_count = 0u;
			auto                   equiv_find  = [&](std::uint64_t key, bool& out) noexcept -> bool
			{
				std::size_t h = static_cast<std::size_t>(SplitMix64(key)) & equiv_mask;
				for (;;)
				{
					const EquivSlot& s = equiv_tbl[h];
					if (s.val == 0u)
						return false;
					if (s.key == key)
					{
						out = (s.val == 2u);
						return true;
					}
					h = (h + 1u) & equiv_mask;
				}
			};
			auto equiv_insert = [&](std::uint64_t key, bool val)
			{
				if (equiv_count >= 262144u)
					return;
				if ((equiv_count + 1u) * 10u >= equiv_tbl.size() * 7u)
				{
					const std::size_t      nc = equiv_tbl.size() * 2u;
					std::vector<EquivSlot> next(nc);
					const std::size_t      nm = nc - 1u;
					for (const EquivSlot& s: equiv_tbl)
					{
						if (s.val == 0u)
							continue;
						std::size_t h = static_cast<std::size_t>(SplitMix64(s.key)) & nm;
						while (next[h].val != 0u)
							h = (h + 1u) & nm;
						next[h] = s;
					}
					equiv_tbl.swap(next);
					equiv_mask = nm;
				}
				std::size_t h = static_cast<std::size_t>(SplitMix64(key)) & equiv_mask;
				while (equiv_tbl[h].val != 0u)
				{
					if (equiv_tbl[h].key == key)
						return;
					h = (h + 1u) & equiv_mask;
				}
				equiv_tbl[h] = EquivSlot{key, static_cast<std::uint8_t>(val ? 2u : 1u)};
				++equiv_count;
			};

			auto sub_nodes_equiv = [&](const auto& self, SmtExprId a, SmtExprId b, unsigned depth,
			                           bool& hit_depth) -> bool
			{
				a = unwrap_bind(a);
				b = unwrap_bind(b);
				if (a == b)
					return true;
				if (a >= n_sub_exprs || b >= n_sub_exprs)
					return false;
				if (depth == 0u)
				{
					hit_depth = true;
					return false;
				}
				const std::uint32_t lo = a < b ? a : b;
				const std::uint32_t hi = a < b ? b : a;
				const std::uint64_t ek = (static_cast<std::uint64_t>(lo) << 32u) | hi;
				bool                cached = false;
				if (equiv_find(ek, cached))
					return cached;

				const SmtExpr& ea = sub.Exprs()[a];
				const SmtExpr& eb = sub.Exprs()[b];
				bool           hd = false;
				bool           ok = false;
				if (ea.kind == eb.kind && ea.var == eb.var && ea.int_value == eb.int_value
				    && ea.bool_val == eb.bool_val && ea.bit_width == eb.bit_width
				    && ea.bv_value == eb.bv_value && ea.hi == eb.hi && ea.lo == eb.lo)
				{
					const bool comm =
						(ea.kind == SmtExprKind::Eq || ea.kind == SmtExprKind::Ne
						 || ea.kind == SmtExprKind::And || ea.kind == SmtExprKind::Or
						 || ea.kind == SmtExprKind::Xor || ea.kind == SmtExprKind::BvAdd
						 || ea.kind == SmtExprKind::BvAnd || ea.kind == SmtExprKind::BvOr
						 || ea.kind == SmtExprKind::BvXor);
					if (ea.a != kInvalidSmtExpr && ea.b != kInvalidSmtExpr && ea.c == kInvalidSmtExpr
					    && comm)
					{
						ok = (self(self, ea.a, eb.a, depth - 1u, hd)
						      && self(self, ea.b, eb.b, depth - 1u, hd))
						  || (self(self, ea.a, eb.b, depth - 1u, hd)
						      && self(self, ea.b, eb.a, depth - 1u, hd));
					}
					else
					{
						ok = true;
						if (ea.a != kInvalidSmtExpr && !self(self, ea.a, eb.a, depth - 1u, hd))
							ok = false;
						if (ok && ea.b != kInvalidSmtExpr && !self(self, ea.b, eb.b, depth - 1u, hd))
							ok = false;
						if (ok && ea.c != kInvalidSmtExpr && !self(self, ea.c, eb.c, depth - 1u, hd))
							ok = false;
					}
				}
				if (hd)
					hit_depth = true;
				else
					equiv_insert(ek, ok);
				return ok;
			};
			auto sub_equiv = [&](SmtExprId a, SmtExprId b) -> bool
			{
				bool hd = false;
				return sub_nodes_equiv(sub_nodes_equiv, a, b, 32u, hd);
			};

			// Structural hash for `orig` (used for ArrayConst == ArrayConst shortcut).
			const std::vector<std::uint64_t> orig_shash = ComputeExprStructHashes(orig);

			// Inline stack-allocated substitution env (<= 8 bound vars inline, zero heap allocs!)
			// + flat open-addressed memo table for `match_expr` (ZERO per-entry mallocs!).
			struct SubstMap
			{
				enum : std::size_t
				{
					kInline = 8u
				};
				using Pair = std::pair<SmtVarId, SmtExprId>;
				std::array<Pair, kInline> inline_buf{};
				std::vector<Pair>         heap_buf;
				std::uint32_t             len = 0u;

				SubstMap() = default;
				SubstMap(std::initializer_list<Pair> il)
				{
					for (const Pair& p: il)
						emplace_back(p.first, p.second);
				}
				bool        empty() const noexcept { return len == 0u; }
				std::size_t size() const noexcept { return len; }
				const Pair& operator[](std::size_t i) const noexcept
				{
					return len <= kInline ? inline_buf[i] : heap_buf[i];
				}
				void emplace_back(SmtVarId v, SmtExprId e)
				{
					if (len < kInline)
					{
						inline_buf[len++] = Pair{v, e};
						return;
					}
					if (len == kInline)
						heap_buf.assign(inline_buf.begin(), inline_buf.end());
					heap_buf.emplace_back(v, e);
					++len;
				}
			};

			struct MatchSlot
			{
				std::uint64_t k0  = 0u;  // (orig_nid << 32) | sub_nid
				std::uint64_t k1  = 0u;  // (subst_id << 32) | sel_tag
				std::uint8_t  val = 0u;  // 0 = empty, 1 = false, 2 = true
			};
			std::vector<MatchSlot> match_tbl(512u);
			std::size_t            match_mask  = 511u;
			std::size_t            match_count = 0u;
			auto                   match_hash  = [](std::uint64_t k0, std::uint64_t k1) noexcept -> std::size_t
			{ return static_cast<std::size_t>(SplitMix64(k0 ^ SplitMix64(k1))); };
			auto match_find = [&](std::uint64_t k0, std::uint64_t k1, bool& out) noexcept -> bool
			{
				std::size_t h = match_hash(k0, k1) & match_mask;
				for (;;)
				{
					const MatchSlot& s = match_tbl[h];
					if (s.val == 0u)
						return false;
					if (s.k0 == k0 && s.k1 == k1)
					{
						out = (s.val == 2u);
						return true;
					}
					h = (h + 1u) & match_mask;
				}
			};
			auto match_insert = [&](std::uint64_t k0, std::uint64_t k1, bool val)
			{
				if (match_count >= 262144u)
					return;
				if ((match_count + 1u) * 10u >= match_tbl.size() * 7u)
				{
					const std::size_t      nc = match_tbl.size() * 2u;
					std::vector<MatchSlot> next(nc);
					const std::size_t      nm = nc - 1u;
					for (const MatchSlot& s: match_tbl)
					{
						if (s.val == 0u)
							continue;
						std::size_t h = match_hash(s.k0, s.k1) & nm;
						while (next[h].val != 0u)
							h = (h + 1u) & nm;
						next[h] = s;
					}
					match_tbl.swap(next);
					match_mask = nm;
				}
				std::size_t h = match_hash(k0, k1) & match_mask;
				while (match_tbl[h].val != 0u)
				{
					if (match_tbl[h].k0 == k0 && match_tbl[h].k1 == k1)
						return;
					h = (h + 1u) & match_mask;
				}
				match_tbl[h] = MatchSlot{k0, k1, static_cast<std::uint8_t>(val ? 2u : 1u)};
				++match_count;
			};

			// Canonical substitution-ID interning `(parent_sid, var, repl_node) -> subst_id` so
			// repeated `ForallRange` instantiations reuse `match_tbl` entries cleanly!
			std::uint32_t next_subst_id = 1u;
			struct SubstInternSlot
			{
				std::uint64_t k0  = 0u;  // (parent_sid << 32) | var
				std::uint32_t k1  = 0u;  // repl_node
				std::uint32_t sid = 0u;  // 0 = empty
			};
			std::vector<SubstInternSlot> subst_intern(128u);
			std::size_t                  subst_intern_mask  = 127u;
			std::size_t                  subst_intern_count = 0u;
			auto intern_subst = [&](std::uint32_t parent_sid, SmtVarId var, SmtExprId repl) -> std::uint32_t
			{
				const std::uint64_t k0 = (static_cast<std::uint64_t>(parent_sid) << 32u) | var;
				if ((subst_intern_count + 1u) * 10u >= subst_intern.size() * 7u)
				{
					const std::size_t            nc = subst_intern.size() * 2u;
					std::vector<SubstInternSlot> next(nc);
					const std::size_t            nm = nc - 1u;
					for (const SubstInternSlot& s: subst_intern)
					{
						if (s.sid == 0u)
							continue;
						std::size_t h = static_cast<std::size_t>(SplitMix64(s.k0 ^ SplitMix64(s.k1))) & nm;
						while (next[h].sid != 0u)
							h = (h + 1u) & nm;
						next[h] = s;
					}
					subst_intern.swap(next);
					subst_intern_mask = nm;
				}
				std::size_t h = static_cast<std::size_t>(SplitMix64(k0 ^ SplitMix64(repl))) & subst_intern_mask;
				while (subst_intern[h].sid != 0u)
				{
					if (subst_intern[h].k0 == k0 && subst_intern[h].k1 == repl)
						return subst_intern[h].sid;
					h = (h + 1u) & subst_intern_mask;
				}
				const std::uint32_t sid = next_subst_id++;
				subst_intern[h]         = SubstInternSlot{k0, repl, sid};
				++subst_intern_count;
				return sid;
			};

			// Reusable epoch array for conjunction flattening inside `match_expr`.
			std::vector<std::uint32_t> flat_epoch(std::max(n_orig_exprs, n_sub_exprs), 0u);
			std::uint32_t              cur_flat_epoch = 0u;
			auto next_flat_epoch = [&]() -> std::uint32_t
			{
				if (++cur_flat_epoch == 0u)
				{
					std::fill(flat_epoch.begin(), flat_epoch.end(), 0u);
					cur_flat_epoch = 1u;
				}
				return cur_flat_epoch;
			};

			auto match_expr = [&](const auto& self, SmtExprId orig_nid, SmtExprId sub_nid,
			                      const SubstMap& subst, std::uint32_t subst_id, bool is_select,
			                      SmtExprId sel_idx, unsigned depth, bool& hit_depth) -> bool
			{
				if (orig_nid >= n_orig_exprs || sub_nid >= n_sub_exprs)
					return false;
				sub_nid = unwrap_bind(sub_nid);
				if (depth == 0u)
				{
					hit_depth = true;
					return false;
				}

				const std::uint64_t mk0 =
					(static_cast<std::uint64_t>(orig_nid) << 32u) | static_cast<std::uint64_t>(sub_nid);
				const std::uint64_t mk1 =
					(static_cast<std::uint64_t>(subst_id) << 32u)
					| static_cast<std::uint64_t>(is_select ? (sel_idx + 1u) : 0u);
				bool cached = false;
				if (match_find(mk0, mk1, cached))
					return cached;

				bool local_hd = false;
				auto finish   = [&](bool ok) -> bool
				{
					if (local_hd)
						hit_depth = true;
					else
						match_insert(mk0, mk1, ok);
					return ok;
				};

				const SmtExpr& oe = orig.Exprs()[orig_nid];
				const SmtExpr& se = sub.Exprs()[sub_nid];

				// ---- Mode A: Array select evaluation `select(orig_nid, sel_idx)` ----
				if (is_select)
				{
					if (oe.kind == SmtExprKind::ArrayConst)
						return finish(
							self(self, oe.a, sub_nid, subst, subst_id, false, 0u, depth - 1u, local_hd)
						);
					if (oe.kind == SmtExprKind::ArrayStore)
					{
						if (se.kind == SmtExprKind::Ite)
						{
							const SmtExpr& ce      = sub.Exprs()[se.a];
							bool           cond_ok = false;
							if (ce.kind == SmtExprKind::BoolConst && ce.bool_val)
							{
								cond_ok = self(
									self, oe.b, sel_idx, subst, subst_id, false, 0u, depth - 1u,
									local_hd
								);
							}
							else if (ce.kind == SmtExprKind::Eq)
							{
								const bool match_k0 =
									sub_equiv(ce.a, sel_idx)
									&& self(
										self, oe.b, ce.b, subst, subst_id, false, 0u, depth - 1u,
										local_hd
									);
								const bool match_k1 =
									!match_k0 && sub_equiv(ce.b, sel_idx)
									&& self(
										self, oe.b, ce.a, subst, subst_id, false, 0u, depth - 1u,
										local_hd
									);
								cond_ok = match_k0 || match_k1;
							}
							if (cond_ok
							    && self(
									self, oe.c, se.b, subst, subst_id, false, 0u, depth - 1u, local_hd
								)
							    && self(
									self, oe.a, se.c, subst, subst_id, true, sel_idx, depth - 1u,
									local_hd
								))
								return finish(true);
						}
						return finish(
							self(self, oe.c, sub_nid, subst, subst_id, false, 0u, depth - 1u, local_hd)
							&& self(
								self, oe.a, sub_nid, subst, subst_id, true, sel_idx, depth - 1u,
								local_hd
							)
						);
					}
					if (oe.kind == SmtExprKind::Ite)
					{
						if (se.kind == SmtExprKind::Ite)
						{
							if (self(self, oe.a, se.a, subst, subst_id, false, 0u, depth - 1u, local_hd)
							    && self(
									self, oe.b, se.b, subst, subst_id, true, sel_idx, depth - 1u,
									local_hd
								)
							    && self(
									self, oe.c, se.c, subst, subst_id, true, sel_idx, depth - 1u,
									local_hd
								))
								return finish(true);
						}
						return finish(
							self(
								self, oe.b, sub_nid, subst, subst_id, true, sel_idx, depth - 1u,
								local_hd
							)
							&& self(
								self, oe.c, sub_nid, subst, subst_id, true, sel_idx, depth - 1u,
								local_hd
							)
						);
					}
					if (oe.kind == SmtExprKind::Var)
					{
						if (se.kind != SmtExprKind::Var)
							return finish(false);
						const SmtUfOriginRec& o = uw.lvar_origins[se.var];
						if (o.kind != 3u || o.b != oe.var)
							return finish(false);
						const SmtUfBaseReadRec& br = uw.base_reads[o.a];
						return finish(sub_equiv(br.idx_lnode, sel_idx));
					}
					return finish(false);
				}

				// ---- Mode B: Scalar node matching ----
				if (oe.kind == SmtExprKind::Var)
				{
					for (std::size_t i = subst.size(); i > 0u; --i)
					{
						if (subst[i - 1u].first == oe.var)
							return finish(sub_equiv(subst[i - 1u].second, sub_nid));
					}
					return finish(
						se.kind == SmtExprKind::Var && oe.var < n_orig_vars
						&& se.var == orig_var_to_lvar[oe.var]
					);
				}
				if (oe.kind == SmtExprKind::BoolConst)
					return finish(se.kind == SmtExprKind::BoolConst && se.bool_val == oe.bool_val);
				if (oe.kind == SmtExprKind::IntConst)
					return finish(se.kind == SmtExprKind::IntConst && se.int_value == oe.int_value);
				if (oe.kind == SmtExprKind::BvConst)
					return finish(
						se.kind == SmtExprKind::BvConst && se.bit_width == oe.bit_width
						&& se.bv_value == oe.bv_value
					);
				if (oe.kind == SmtExprKind::ArraySelect)
				{
					if (orig.Exprs()[oe.a].kind == SmtExprKind::ArrayConst)
						return finish(
							self(
								self, orig.Exprs()[oe.a].a, sub_nid, subst, subst_id, false, 0u,
								depth - 1u, local_hd
							)
						);
					std::array<SmtExprId, 16> cand_idxs{};
					std::size_t               cand_cnt = 0u;
					auto collect_cands = [&](const auto& cself, SmtExprId nid, unsigned cd) -> void
					{
						if (cd == 0u || nid >= n_sub_exprs || cand_cnt >= 16u)
							return;
						nid = unwrap_bind(nid);
						const SmtExpr& n = sub.Exprs()[nid];
						if (n.kind == SmtExprKind::Var)
						{
							const SmtUfOriginRec& o = uw.lvar_origins[n.var];
							if (o.kind == 3u)
								cand_idxs[cand_cnt++] = uw.base_reads[o.a].idx_lnode;
						}
						else if (n.kind == SmtExprKind::Ite)
						{
							const SmtExpr& ce = sub.Exprs()[n.a];
							if (ce.kind == SmtExprKind::Eq)
							{
								cand_idxs[cand_cnt++] = ce.a;
								if (cand_cnt < 16u)
									cand_idxs[cand_cnt++] = ce.b;
							}
							cself(cself, n.c, cd - 1u);
						}
					};
					collect_cands(collect_cands, sub_nid, 24u);
					for (std::size_t ci = 0; ci < cand_cnt; ++ci)
					{
						const SmtExprId cidx = cand_idxs[ci];
						if (self(self, oe.b, cidx, subst, subst_id, false, 0u, depth - 1u, local_hd)
						    && self(
								self, oe.a, sub_nid, subst, subst_id, true, cidx, depth - 1u, local_hd
							))
							return finish(true);
					}
					for (SmtExprId sn = 0; sn < n_sub_exprs; ++sn)
					{
						if (self(self, oe.b, sn, subst, subst_id, false, 0u, depth - 1u, local_hd)
						    && self(
								self, oe.a, sub_nid, subst, subst_id, true, sn, depth - 1u, local_hd
							))
							return finish(true);
					}
					return finish(false);
				}
				if (oe.kind == SmtExprKind::UfApp)
				{
					if (se.kind != SmtExprKind::Var)
						return finish(false);
					const SmtUfOriginRec& o = uw.lvar_origins[se.var];
					if (o.kind != 4u || o.b != oe.uf_decl)
						return finish(false);
					const SmtUfAppRec& ua = uw.uf_apps[o.a];
					if (ua.arg_lvars.size() != oe.args.size())
						return finish(false);
					for (std::size_t p = 0; p < oe.args.size(); ++p)
					{
						const std::uint32_t alv = ua.arg_lvars[p];
						if (bind_target[alv] != kEmptySlot)
						{
							if (!self(
									self, oe.args[p], bind_target[alv], subst, subst_id, false, 0u,
									depth - 1u, local_hd
								))
								return finish(false);
						}
						else
						{
							const SmtExpr& ae = orig.Exprs()[oe.args[p]];
							bool           ok = false;
							if (ae.kind == SmtExprKind::Var)
							{
								for (std::size_t si = subst.size(); si > 0u; --si)
									if (subst[si - 1u].first == ae.var)
									{
										const SmtExpr& sv = sub.Exprs()[unwrap_bind(subst[si - 1u].second)];
										ok = (sv.kind == SmtExprKind::Var && sv.var == alv);
										break;
									}
								if (!ok && ae.var < n_orig_vars && orig_var_to_lvar[ae.var] == alv)
									ok = true;
							}
							if (!ok)
							{
								const SmtExprId sn = lvar_to_sub_node[alv];
								if (sn != kInvalidSmtExpr)
									ok = self(
										self, oe.args[p], sn, subst, subst_id, false, 0u, depth - 1u,
										local_hd
									);
							}
							if (!ok)
								return finish(false);
						}
					}
					return finish(true);
				}
				if (oe.kind == SmtExprKind::ForallRange)
				{
					const SmtExpr& lo_e = orig.Exprs()[oe.a];
					const SmtExpr& hi_e = orig.Exprs()[oe.b];
					if (lo_e.kind != SmtExprKind::IntConst || hi_e.kind != SmtExprKind::IntConst)
						return finish(false);
					if (hi_e.int_value <= lo_e.int_value)
						return finish(se.kind == SmtExprKind::BoolConst && se.bool_val);
					// Exact unsigned distance works even near `INT128_MAX` and `INT128_MIN` (Audit P2!).
					const SmtUInt128 span =
						static_cast<SmtUInt128>(hi_e.int_value)
						- static_cast<SmtUInt128>(lo_e.int_value);
					if (span > 32u)
						return finish(false);

					std::vector<SmtExprId> body_atoms;
					bool                   body_ok = true;
					{
						const std::uint32_t    ep     = next_flat_epoch();
						std::vector<SmtExprId> fstk   = {oe.c};
						std::size_t            visits = 0u;
						while (!fstk.empty())
						{
							const SmtExprId cur = fstk.back();
							fstk.pop_back();
							if (++visits > 512u || cur >= n_orig_exprs)
							{
								body_ok = false;
								break;
							}
							if (flat_epoch[cur] == ep)
								continue;
							flat_epoch[cur]  = ep;
							const SmtExpr& ce = orig.Exprs()[cur];
							if (ce.kind == SmtExprKind::And)
							{
								fstk.push_back(ce.b);
								fstk.push_back(ce.a);
							}
							else if (!(ce.kind == SmtExprKind::BoolConst && ce.bool_val))
								body_atoms.push_back(cur);
						}
					}
					if (!body_ok)
						return finish(false);

					std::vector<SmtExprId> conj_leaves;
					bool                   flat_ok = true;
					{
						const std::uint32_t    ep     = next_flat_epoch();
						std::vector<SmtExprId> fstk   = {sub_nid};
						std::size_t            visits = 0u;
						while (!fstk.empty())
						{
							const SmtExprId cur = fstk.back();
							fstk.pop_back();
							if (++visits > 2048u || cur >= n_sub_exprs)
							{
								flat_ok = false;
								break;
							}
							if (flat_epoch[cur] == ep)
								continue;
							flat_epoch[cur]  = ep;
							const SmtExpr& ce = sub.Exprs()[cur];
							if (ce.kind == SmtExprKind::And)
							{
								fstk.push_back(ce.b);
								fstk.push_back(ce.a);
							}
							else if (!(ce.kind == SmtExprKind::BoolConst && ce.bool_val))
							{
								if (conj_leaves.size() >= 512u)
								{
									flat_ok = false;
									break;
								}
								conj_leaves.push_back(cur);
							}
						}
					}
					if (!flat_ok)
						return finish(false);
					if (body_atoms.empty())
						return finish(conj_leaves.empty());

					std::vector<std::uint8_t> leaf_matched(conj_leaves.size(), 0u);
					const bool                aligned_fast =
						(body_atoms.size() == 1u && conj_leaves.size() == static_cast<std::size_t>(span));
					bool all_aligned_ok = aligned_fast;
					for (SmtUInt128 off = 0u; off < span; ++off)
					{
						const SmtInt128 k = static_cast<SmtInt128>(
							static_cast<SmtUInt128>(lo_e.int_value) + off
						);
						auto kit = int_const_map.find(I128Key::From(k));
						if (kit == int_const_map.end())
							return finish(false);
						SubstMap csubst = subst;
						csubst.emplace_back(oe.var, kit->second);
						const std::uint32_t csid = intern_subst(subst_id, oe.var, kit->second);
						if (aligned_fast)
						{
							const std::size_t off_idx = static_cast<std::size_t>(off);
							if (self(
									self, body_atoms[0], conj_leaves[off_idx], csubst, csid, false,
									0u, depth - 1u, local_hd
								))
							{
								leaf_matched[off_idx] = 1u;
								continue;
							}
							all_aligned_ok = false;
						}
						for (SmtExprId ba: body_atoms)
						{
							bool matched_ba = false;
							for (std::size_t li = 0; li < conj_leaves.size(); ++li)
								if (self(
										self, ba, conj_leaves[li], csubst, csid, false, 0u,
										depth - 1u, local_hd
									))
								{
									matched_ba       = true;
									leaf_matched[li] = 1u;
								}
							if (!matched_ba)
								return finish(false);
						}
					}
					if (!all_aligned_ok)
					{
						// If aligned fast path matched some earlier indices and then failed, make
						// sure any remaining unmatched leaves are still checked against earlier offs.
						bool any_unmatched = false;
						for (std::uint8_t m: leaf_matched)
							if (!m)
							{
								any_unmatched = true;
								break;
							}
						if (any_unmatched && aligned_fast)
						{
							for (SmtUInt128 off = 0u; off < span; ++off)
							{
								const SmtInt128 k = static_cast<SmtInt128>(
									static_cast<SmtUInt128>(lo_e.int_value) + off
								);
								auto     kit    = int_const_map.find(I128Key::From(k));
								SubstMap csubst = subst;
								csubst.emplace_back(oe.var, kit->second);
								const std::uint32_t csid = intern_subst(subst_id, oe.var, kit->second);
								for (std::size_t li = 0; li < conj_leaves.size(); ++li)
									if (!leaf_matched[li]
									    && self(
											self, body_atoms[0], conj_leaves[li], csubst, csid,
											false, 0u, depth - 1u, local_hd
										))
										leaf_matched[li] = 1u;
							}
						}
					}
					for (std::uint8_t m: leaf_matched)
						if (!m)
							return finish(false);
					return finish(true);
				}
				if ((oe.kind == SmtExprKind::Eq || oe.kind == SmtExprKind::Ne)
				    && NodeSortKind(orig, oe.a) == SmtSortKind::Array)
				{
					SmtExprId body = sub_nid;
					if (oe.kind == SmtExprKind::Ne)
					{
						if (oe.a == oe.b)
							return finish(se.kind == SmtExprKind::BoolConst && !se.bool_val);
						if (se.kind != SmtExprKind::Not)
							return finish(false);
						body = unwrap_bind(se.a);
					}
					else if (oe.a == oe.b)
						return finish(se.kind == SmtExprKind::BoolConst && se.bool_val);

					const SmtSortId asid       = orig.ExprSort(oe.a);
					const SmtSortId isid       = orig.Sorts()[asid].param0;
					const SmtSort&  is         = orig.Sorts()[isid];
					const bool      finite_dom =
						(is.kind == SmtSortKind::Bool)
						|| (is.kind == SmtSortKind::BitVec && is.param0 >= 1u && is.param0 <= 4u);

					std::vector<SmtExprId> conjuncts;
					bool                   flat_ok = true;
					{
						const std::uint32_t    ep     = next_flat_epoch();
						std::vector<SmtExprId> fstk   = {body};
						std::size_t            visits = 0u;
						while (!fstk.empty())
						{
							const SmtExprId cur = fstk.back();
							fstk.pop_back();
							if (++visits > 2048u || cur >= n_sub_exprs)
							{
								flat_ok = false;
								break;
							}
							if (flat_epoch[cur] == ep)
								continue;
							flat_epoch[cur] = ep;
							if (sub.Exprs()[cur].kind == SmtExprKind::And)
							{
								fstk.push_back(sub.Exprs()[cur].b);
								fstk.push_back(sub.Exprs()[cur].a);
							}
							else if (!(sub.Exprs()[cur].kind == SmtExprKind::BoolConst
							           && sub.Exprs()[cur].bool_val))
							{
								if (conjuncts.size() >= 512u)
								{
									flat_ok = false;
									break;
								}
								conjuncts.push_back(cur);
							}
						}
					}
					if (!flat_ok)
						return finish(false);

					std::uint32_t       covered_mask          = 0u;
					bool                has_valid_ext_witness = false;
					const SmtExpr&      la                    = orig.Exprs()[oe.a];
					const SmtExpr&      ra                    = orig.Exprs()[oe.b];
					const std::uint32_t lk =
						(la.kind == SmtExprKind::Var) ? (0x80000000u | la.var) : oe.a;
					const std::uint32_t rk =
						(ra.kind == SmtExprKind::Var) ? (0x80000000u | ra.var) : oe.b;
					const auto pair_key =
						lk <= rk ? std::make_pair(lk, rk) : std::make_pair(rk, lk);

					for (SmtExprId cj: conjuncts)
					{
						const SmtExpr& ce = sub.Exprs()[cj];
						if (ce.kind != SmtExprKind::Eq)
							return finish(false);
						std::vector<SmtExprId> k_cands;
						auto gather_k = [&](const auto& gself, SmtExprId sn, unsigned gd) -> void
						{
							if (gd == 0u || sn >= n_sub_exprs || k_cands.size() >= 16u)
								return;
							sn = unwrap_bind(sn);
							const SmtExpr& e = sub.Exprs()[sn];
							if (e.kind == SmtExprKind::Var)
							{
								const SmtUfOriginRec& o = uw.lvar_origins[e.var];
								if (o.kind == 3u)
									k_cands.push_back(uw.base_reads[o.a].idx_lnode);
							}
							else if (e.kind == SmtExprKind::Ite)
							{
								const SmtExpr& ic = sub.Exprs()[e.a];
								if (ic.kind == SmtExprKind::Eq)
								{
									k_cands.push_back(ic.a);
									k_cands.push_back(ic.b);
								}
								gself(gself, e.c, gd - 1u);
							}
						};
						gather_k(gather_k, ce.a, 24u);
						gather_k(gather_k, ce.b, 24u);
						if (finite_dom)
						{
							if (is.kind == SmtSortKind::Bool)
							{
								if (bool_const_node[0] != kInvalidSmtExpr)
									k_cands.push_back(bool_const_node[0]);
								if (bool_const_node[1] != kInvalidSmtExpr)
									k_cands.push_back(bool_const_node[1]);
							}
							else
							{
								const std::size_t dom = std::size_t{1} << is.param0;
								for (std::size_t k = 0; k < dom; ++k)
									if (bv_const_node[is.param0][k] != kInvalidSmtExpr)
										k_cands.push_back(bv_const_node[is.param0][k]);
							}
						}
						if (k_cands.empty())
							k_cands.push_back(0u);
						bool ok_cj = false;
						for (SmtExprId kl: k_cands)
						{
							const bool m0 =
								self(self, oe.a, ce.a, subst, subst_id, true, kl, depth - 1u, local_hd)
								&& self(
									self, oe.b, ce.b, subst, subst_id, true, kl, depth - 1u, local_hd
								);
							const bool m1 =
								!m0
								&& self(
									self, oe.a, ce.b, subst, subst_id, true, kl, depth - 1u, local_hd
								)
								&& self(
									self, oe.b, ce.a, subst, subst_id, true, kl, depth - 1u, local_hd
								);
							if (m0 || m1)
							{
								ok_cj = true;
								if (kl < n_sub_exprs)
								{
									const SmtExpr& ke = sub.Exprs()[kl];
									if (finite_dom)
									{
										if (is.kind == SmtSortKind::Bool
										    && ke.kind == SmtExprKind::BoolConst)
											covered_mask |= (1u << (ke.bool_val ? 1u : 0u));
										else if (is.kind == SmtSortKind::BitVec
										         && ke.kind == SmtExprKind::BvConst
										         && ke.bv_value < 16u)
											covered_mask |=
												(1u << static_cast<std::uint32_t>(ke.bv_value));
									}
									if (subst.empty() && ke.kind == SmtExprKind::Var
									    && has_ext_pair[ke.var]
									    && ext_pair_by_w[ke.var] == pair_key)
										has_valid_ext_witness = true;
								}
								break;
							}
						}
						if (!ok_cj)
							return finish(false);
					}
					if (finite_dom)
					{
						const std::uint32_t dom =
							(is.kind == SmtSortKind::Bool) ? 2u : (1u << is.param0);
						const std::uint32_t full_mask = (1u << dom) - 1u;
						for (std::uint32_t k = 0; k < dom; ++k)
						{
							if ((covered_mask & (1u << k)) != 0u)
								continue;
							const SmtExprId kn = (is.kind == SmtSortKind::Bool)
							                       ? bool_const_node[k]
							                       : bv_const_node[is.param0][k];
							if (kn == kInvalidSmtExpr)
								continue;
							for (SmtExprId valn = 0; valn < n_sub_exprs; ++valn)
								if (self(
										self, oe.a, valn, subst, subst_id, true, kn, depth - 1u,
										local_hd
									)
								    && self(
										self, oe.b, valn, subst, subst_id, true, kn, depth - 1u,
										local_hd
									))
								{
									covered_mask |= (1u << k);
									break;
								}
						}
						if (conjuncts.empty() && orig.Exprs()[oe.a].kind == SmtExprKind::ArrayConst
						    && orig.Exprs()[oe.b].kind == SmtExprKind::ArrayConst
						    && ExprsStructEqualFast(
								orig, orig_shash, orig.Exprs()[oe.a].a, orig.Exprs()[oe.b].a, 12u
							))
							return finish(true);
						if (covered_mask == full_mask)
							return finish(true);
					}
					if (!has_valid_ext_witness && subst.empty())
					{
						for (const auto& ep: uw.ext_pairs)
						{
							if (ext_pair_by_w[ep.w_lvar] != pair_key)
								continue;
							const SmtExprId wn = lvar_to_sub_node[ep.w_lvar];
							if (wn == kInvalidSmtExpr)
								continue;
							for (SmtExprId valn = 0; valn < n_sub_exprs; ++valn)
								if (self(
										self, oe.a, valn, subst, subst_id, true, wn, depth - 1u,
										local_hd
									)
								    && self(
										self, oe.b, valn, subst, subst_id, true, wn, depth - 1u,
										local_hd
									))
								{
									has_valid_ext_witness = true;
									break;
								}
							if (has_valid_ext_witness)
								break;
						}
					}
					return finish(has_valid_ext_witness);
				}

				// Standard scalar operations + `Eq -> true` and `Ite(c, t, t) -> t` folding!
				if (oe.kind == SmtExprKind::Eq && se.kind == SmtExprKind::BoolConst && se.bool_val)
				{
					for (SmtExprId sn = 0; sn < n_sub_exprs; ++sn)
						if (self(self, oe.a, sn, subst, subst_id, false, 0u, depth - 1u, local_hd)
						    && self(
								self, oe.b, sn, subst, subst_id, false, 0u, depth - 1u, local_hd
							))
							return finish(true);
					return finish(false);
				}
				if (oe.kind == SmtExprKind::Ite)
				{
					// First try standard structural ITE match if lowered is also ITE.
					if (se.kind == SmtExprKind::Ite
					    && self(self, oe.a, se.a, subst, subst_id, false, 0u, depth - 1u, local_hd)
					    && self(self, oe.b, se.b, subst, subst_id, false, 0u, depth - 1u, local_hd)
					    && self(self, oe.c, se.c, subst, subst_id, false, 0u, depth - 1u, local_hd))
						return finish(true);
					// Also allow equal-branch folding `ite(c, t, t) -> t` EVEN when `t` is itself an ITE (Audit P2!).
					return finish(
						self(self, oe.b, sub_nid, subst, subst_id, false, 0u, depth - 1u, local_hd)
						&& self(
							self, oe.c, sub_nid, subst, subst_id, false, 0u, depth - 1u, local_hd
						)
					);
				}
				if (oe.kind != se.kind || oe.bit_width != se.bit_width || oe.hi != se.hi
				    || oe.lo != se.lo)
					return finish(false);

				const bool comm =
					(oe.kind == SmtExprKind::Eq || oe.kind == SmtExprKind::Ne
					 || oe.kind == SmtExprKind::And || oe.kind == SmtExprKind::Or
					 || oe.kind == SmtExprKind::Xor || oe.kind == SmtExprKind::BvAdd
					 || oe.kind == SmtExprKind::BvAnd || oe.kind == SmtExprKind::BvOr
					 || oe.kind == SmtExprKind::BvXor);
				if (oe.a != kInvalidSmtExpr && oe.b != kInvalidSmtExpr && oe.c == kInvalidSmtExpr
				    && comm)
				{
					return finish(
						(self(self, oe.a, se.a, subst, subst_id, false, 0u, depth - 1u, local_hd)
						 && self(self, oe.b, se.b, subst, subst_id, false, 0u, depth - 1u, local_hd))
						|| (self(self, oe.a, se.b, subst, subst_id, false, 0u, depth - 1u, local_hd)
						    && self(
								self, oe.b, se.a, subst, subst_id, false, 0u, depth - 1u, local_hd
							))
					);
				}
				if (oe.a != kInvalidSmtExpr
				    && !self(self, oe.a, se.a, subst, subst_id, false, 0u, depth - 1u, local_hd))
					return finish(false);
				if (oe.b != kInvalidSmtExpr
				    && !self(self, oe.b, se.b, subst, subst_id, false, 0u, depth - 1u, local_hd))
					return finish(false);
				if (oe.c != kInvalidSmtExpr
				    && !self(self, oe.c, se.c, subst, subst_id, false, 0u, depth - 1u, local_hd))
					return finish(false);
				return finish(true);
			};

			auto match_top = [&](SmtExprId orig_nid, SmtExprId sub_nid, const SubstMap& subst,
			                     std::uint32_t subst_id) -> bool
			{
				bool hd = false;
				return match_expr(
					match_expr, orig_nid, sub_nid, subst, subst_id, false, 0u, 64u, hd
				);
			};

			// 2. Verify EVERY SINGLE premise in `sub.Premises()` against the 6 sound rules!
			const SubstMap empty_subst;
			auto is_var_eq_node = [&](SmtExprId nid, std::uint32_t v, SmtExprId target) -> bool
			{
				const SmtExpr& e = sub.Exprs()[nid];
				if (e.kind == SmtExprKind::BoolConst && e.bool_val)
					return sub.Exprs()[target].kind == SmtExprKind::Var
					    && sub.Exprs()[target].var == v;
				if (e.kind != SmtExprKind::Eq)
					return false;
				const auto& ea = sub.Exprs()[e.a];
				const auto& eb = sub.Exprs()[e.b];
				return (ea.kind == SmtExprKind::Var && ea.var == v && e.b == target)
				    || (eb.kind == SmtExprKind::Var && eb.var == v && e.a == target);
			};

			auto is_eq_pair = [&](SmtExprId nid, SmtExprId x, SmtExprId y) -> bool
			{
				const SmtExpr& e = sub.Exprs()[nid];
				if (e.kind == SmtExprKind::BoolConst && e.bool_val)
					return sub_equiv(x, y);
				if (e.kind != SmtExprKind::Eq)
					return false;
				return (sub_equiv(e.a, x) && sub_equiv(e.b, y))
				    || (sub_equiv(e.a, y) && sub_equiv(e.b, x));
			};

			auto is_var_pair_eq = [&](SmtExprId nid, std::uint32_t v0, std::uint32_t v1) -> bool
			{
				const SmtExpr& e = sub.Exprs()[nid];
				if (e.kind == SmtExprKind::BoolConst && e.bool_val)
					return v0 == v1;
				if (e.kind != SmtExprKind::Eq)
					return false;
				const SmtExpr& ea = sub.Exprs()[e.a];
				const SmtExpr& eb = sub.Exprs()[e.b];
				if (ea.kind != SmtExprKind::Var || eb.kind != SmtExprKind::Var)
					return false;
				return (ea.var == v0 && eb.var == v1) || (ea.var == v1 && eb.var == v0);
			};

			// Partition original premises into `ForallRange` vs direct premises (indexed by opcode)
			// to avoid O(|sub.Premises()| * |orig.Premises()|) rescans!
			std::vector<SmtExprId> orig_forall_prems;
			std::vector<SmtExprId> orig_direct_prems;
			orig_direct_prems.reserve(orig.Premises().size());
			for (SmtExprId op: orig.Premises())
			{
				if (orig.Exprs()[op].kind == SmtExprKind::ForallRange)
					orig_forall_prems.push_back(op);
				orig_direct_prems.push_back(op);
			}

			for (SmtExprId sp: sub.Premises())
			{
				bool           ok_prem = false;
				const SmtExpr& pe      = sub.Exprs()[sp];

				// Rule 1: `UF_ORIG_BIND` definition `lv == target`
				if (pe.kind == SmtExprKind::Eq)
				{
					const SmtExpr& ea = sub.Exprs()[pe.a];
					const SmtExpr& eb = sub.Exprs()[pe.b];
					if (ea.kind == SmtExprKind::Var && bind_target[ea.var] != kEmptySlot
					    && is_var_eq_node(sp, ea.var, bind_target[ea.var]))
						ok_prem = true;
					if (!ok_prem && eb.kind == SmtExprKind::Var && bind_target[eb.var] != kEmptySlot
					    && is_var_eq_node(sp, eb.var, bind_target[eb.var]))
						ok_prem = true;
				}

				// Rule 2 & 3: Base-read & UF Ackermann congruence
				if (!ok_prem && pe.kind == SmtExprKind::Implies)
				{
					const SmtExpr& cons = sub.Exprs()[pe.b];
					if (cons.kind == SmtExprKind::Eq && sub.Exprs()[cons.a].kind == SmtExprKind::Var
					    && sub.Exprs()[cons.b].kind == SmtExprKind::Var)
					{
						const std::uint32_t v0 = sub.Exprs()[cons.a].var;
						const std::uint32_t v1 = sub.Exprs()[cons.b].var;
						const auto&         o0 = uw.lvar_origins[v0];
						const auto&         o1 = uw.lvar_origins[v1];
						if (o0.kind == 3u && o1.kind == 3u && o0.b == o1.b)
						{
							const auto& br0 = uw.base_reads[o0.a];
							const auto& br1 = uw.base_reads[o1.a];
							if (is_eq_pair(pe.a, br0.idx_lnode, br1.idx_lnode))
								ok_prem = true;
						}
						if (!ok_prem && o0.kind == 4u && o1.kind == 4u && o0.b == o1.b)
						{
							const auto& ua0 = uw.uf_apps[o0.a];
							const auto& ua1 = uw.uf_apps[o1.a];
							if (ua0.arg_lvars.size() == ua1.arg_lvars.size())
							{
								std::vector<SmtExprId> conds;
								{
									const std::uint32_t    ep     = next_flat_epoch();
									std::vector<SmtExprId> fstk   = {pe.a};
									std::size_t            visits = 0u;
									while (!fstk.empty() && visits < 1024u)
									{
										const SmtExprId cur = fstk.back();
										fstk.pop_back();
										++visits;
										if (cur >= n_sub_exprs || flat_epoch[cur] == ep)
											continue;
										flat_epoch[cur] = ep;
										if (sub.Exprs()[cur].kind == SmtExprKind::And)
										{
											fstk.push_back(sub.Exprs()[cur].b);
											fstk.push_back(sub.Exprs()[cur].a);
										}
										else if (conds.size() < 256u)
											conds.push_back(cur);
									}
								}
								bool all_args_eq = true;
								for (std::size_t p = 0; p < ua0.arg_lvars.size(); ++p)
								{
									bool found_p = false;
									for (SmtExprId cn: conds)
										if (is_var_pair_eq(cn, ua0.arg_lvars[p], ua1.arg_lvars[p]))
										{
											found_p = true;
											break;
										}
									if (!found_p)
									{
										all_args_eq = false;
										break;
									}
								}
								if (all_args_eq)
									ok_prem = true;
							}
						}
					}
				}
				// Rule 3b: 0-ary UF congruence `res_i == res_j`
				if (!ok_prem && pe.kind == SmtExprKind::Eq
				    && sub.Exprs()[pe.a].kind == SmtExprKind::Var
				    && sub.Exprs()[pe.b].kind == SmtExprKind::Var)
				{
					const auto& o0 = uw.lvar_origins[sub.Exprs()[pe.a].var];
					const auto& o1 = uw.lvar_origins[sub.Exprs()[pe.b].var];
					if (o0.kind == 4u && o1.kind == 4u && o0.b == o1.b
					    && uw.uf_apps[o0.a].arg_lvars.empty()
					    && uw.uf_apps[o1.a].arg_lvars.empty())
						ok_prem = true;
				}

				// Rule 4: Goal `ForallRange` Skolem range bounds `lo <= sk` / `sk < hi`
				if (!ok_prem && skolem_lvar != kEmptySlot)
				{
					const SmtExpr& ge = orig.Exprs()[orig.Goal()];
					if (pe.kind == SmtExprKind::Le && sub.Exprs()[pe.b].kind == SmtExprKind::Var
					    && sub.Exprs()[pe.b].var == skolem_lvar
					    && match_top(ge.a, pe.a, empty_subst, 0u))
						ok_prem = true;
					else if (pe.kind == SmtExprKind::Lt && sub.Exprs()[pe.a].kind == SmtExprKind::Var
					         && sub.Exprs()[pe.a].var == skolem_lvar
					         && match_top(ge.b, pe.b, empty_subst, 0u))
						ok_prem = true;
				}

				// Rule 5: Direct lowered original premise
				if (!ok_prem)
				{
					const SmtExprKind sp_kind = sub.Exprs()[unwrap_bind(sp)].kind;
					for (SmtExprId op: orig_direct_prems)
					{
						const SmtExprKind ok_k = orig.Exprs()[op].kind;
						// Fast structural pre-filter: skip incompatible scalar opcodes unless
						// folding/array/quantifier/UF/Var lowering could change root opcode!
						const bool may_change_op =
							(ok_k == SmtExprKind::ArraySelect || ok_k == SmtExprKind::UfApp
							 || ok_k == SmtExprKind::ForallRange || ok_k == SmtExprKind::Ite
							 || ok_k == SmtExprKind::Eq || ok_k == SmtExprKind::Ne
							 || ok_k == SmtExprKind::Var);
						if (!may_change_op && ok_k != sp_kind)
							continue;
						if (match_top(op, sp, empty_subst, 0u))
						{
							ok_prem = true;
							break;
						}
					}
				}

				// Rule 6: `ForallRange` premise guarded trigger OR constant-range unroll
				if (!ok_prem)
				{
					for (SmtExprId op: orig_forall_prems)
					{
						const SmtExpr& ope = orig.Exprs()[op];
						// 6a: Guarded trigger `(lo <= tv && tv < hi) => body[tv]`
						if (pe.kind == SmtExprKind::Implies
						    && sub.Exprs()[pe.a].kind == SmtExprKind::And)
						{
							const SmtExpr& ga        = sub.Exprs()[pe.a];
							auto           try_guard = [&](SmtExprId n_lo, SmtExprId n_hi) -> bool
							{
								const SmtExpr& elo = sub.Exprs()[n_lo];
								const SmtExpr& ehi = sub.Exprs()[n_hi];
								if (elo.kind != SmtExprKind::Le || ehi.kind != SmtExprKind::Lt)
									return false;
								if (NodeSortKind(sub, elo.b) != SmtSortKind::Int)
									return false;
								if (!sub_equiv(elo.b, ehi.a))
									return false;
								if (!match_top(ope.a, elo.a, empty_subst, 0u)
								    || !match_top(ope.b, ehi.b, empty_subst, 0u))
									return false;
								const SubstMap      tsub = {{ope.var, elo.b}};
								const std::uint32_t tsid = intern_subst(0u, ope.var, elo.b);
								return match_top(ope.c, pe.b, tsub, tsid);
							};
							if (try_guard(ga.a, ga.b) || try_guard(ga.b, ga.a))
							{
								ok_prem = true;
								break;
							}
						}
						// 6b: Constant-range unroll `body[k]` for constant `lo <= k < hi`
						//     (exact unsigned span check handles near-INT128_MAX safely — Audit P2!).
						const SmtExpr& lo_e = orig.Exprs()[ope.a];
						const SmtExpr& hi_e = orig.Exprs()[ope.b];
						if (lo_e.kind == SmtExprKind::IntConst && hi_e.kind == SmtExprKind::IntConst
						    && hi_e.int_value > lo_e.int_value)
						{
							const SmtUInt128 span =
								static_cast<SmtUInt128>(hi_e.int_value)
								- static_cast<SmtUInt128>(lo_e.int_value);
							if (span <= 64u)
							{
								for (SmtUInt128 off = 0u; off < span; ++off)
								{
									const SmtInt128 k = static_cast<SmtInt128>(
										static_cast<SmtUInt128>(lo_e.int_value) + off
									);
									auto kit = int_const_map.find(I128Key::From(k));
									if (kit != int_const_map.end())
									{
										const SubstMap      usub = {{ope.var, kit->second}};
										const std::uint32_t usid = intern_subst(0u, ope.var, kit->second);
										if (match_top(ope.c, sp, usub, usid))
										{
											ok_prem = true;
											break;
										}
									}
								}
								if (ok_prem)
									break;
							}
						}
					}
				}

				if (!ok_prem)
				{
					error_out = "UF reduction checker: lowered sub-query contains unverified premise not entailed by original query";
					return false;
				}
			}

			// 3. Verify `sub.Goal()` matches `orig.Goal()` (or its exact Skolemized `ForallRange` body)!
			bool ok_goal = false;
			if (skolem_lvar != kEmptySlot)
			{
				const SmtExprId sk_node = lvar_to_sub_node[skolem_lvar];
				if (sk_node != kInvalidSmtExpr)
				{
					const SubstMap      gsub = {{skolem_bvar, sk_node}};
					const std::uint32_t gsid = intern_subst(0u, skolem_bvar, sk_node);
					ok_goal = match_top(orig.Exprs()[orig.Goal()].c, sub.Goal(), gsub, gsid);
				}
			}
			else
			{
				ok_goal = match_top(orig.Goal(), sub.Goal(), empty_subst, 0u);
			}
			if (!ok_goal)
			{
				error_out = "UF reduction checker: lowered sub-query goal does not match original query goal";
				return false;
			}
			return true;
		}
	}  // namespace

	bool VerifyBoolRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		std::string&                 error_out
	)
	{
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeQueryDirect(query, canonical_vars, canon, cv, error_out))
			return false;
		return VerifyBoolRupOnCanonQuery(canon, expected_vc_hash, rup_cert, error_out);
	}

	bool VerifyBvRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		const SmtProofBinding&       binding,
		std::string&                 error_out
	)
	{
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeQueryDirect(query, canonical_vars, canon, cv, error_out))
			return false;
		return VerifyBvRupOnCanonQuery(canon, expected_vc_hash, rup_cert, binding, error_out);
	}

	bool VerifyIntViaBvRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		const SmtProofBinding&       binding,
		std::string&                 error_out
	)
	{
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeQueryDirect(query, canonical_vars, canon, cv, error_out))
			return false;
		return VerifyIntViaBvRupOnCanonQuery(canon, expected_vc_hash, rup_cert, binding, error_out);
	}

	bool VerifyLiaFarkasProofAgainstQuery(
		const SmtQuery&                query,
		const std::vector<SmtVarId>&   canonical_vars,
		std::uint64_t                  expected_vc_hash,
		const KernelFarkasCertificate& farkas_cert,
		const SmtProofBinding&         binding,
		std::string&                   error_out
	)
	{
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeQueryDirect(query, canonical_vars, canon, cv, error_out))
			return false;
		return VerifyLiaFarkasOnCanonQuery(canon, expected_vc_hash, farkas_cert, binding, error_out);
	}

	bool VerifySmtProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const DecodedSmtReply&       reply,
		std::string&                 error_out
	)
	{
		if (reply.verdict != SmtWireVerdict::Unsat)
		{
			error_out = "SMT proof checker: reply verdict is not Unsat";
			return false;
		}
		if (reply.rup_proof.has_value() && reply.farkas_proof.has_value())
		{
			error_out = "SMT proof checker: reply carries simultaneous RUP and Farkas payloads";
			return false;
		}

		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeQueryDirect(query, canonical_vars, canon, cv, error_out))
			return false;

		const SmtQuery* target_query = &canon;
		SmtQuery        decoded_sub;
		if (reply.uf_wrapper.has_value())
		{
			std::vector<SmtVarId> sub_cv;
			std::uint64_t         sub_hash     = 0;
			std::size_t           sub_consumed = 0;
			if (!DecodeSmtQueryWire(
					reply.uf_wrapper->sub_query_bytes.data(),
					reply.uf_wrapper->sub_query_bytes.size(),
					decoded_sub,
					sub_cv,
					sub_hash,
					error_out,
					&sub_consumed
				))
				return false;
			if (sub_consumed != reply.uf_wrapper->sub_query_bytes.size())
			{
				error_out = "UF reduction checker: trailing unconsumed bytes in sub_query_bytes";
				return false;
			}
			if (expected_vc_hash != 0u && sub_hash != expected_vc_hash)
			{
				error_out = "UF reduction checker: lowered sub-query vc_hash does not match query";
				return false;
			}
			if (!VerifyUfReductionAgainstQuery(canon, decoded_sub, *reply.uf_wrapper, error_out))
				return false;
			target_query = &decoded_sub;
		}

		if (reply.proof_binding.kind == SmtProofBindingKind::TrivialConst)
		{
			if (!reply.rup_proof.has_value() || reply.farkas_proof.has_value())
			{
				error_out = "SMT proof checker: TrivialConst binding requires an exclusive RUP certificate";
				return false;
			}
			if (target_query->Goal() == kInvalidSmtExpr
			    || target_query->Goal() >= target_query->Exprs().size())
			{
				error_out = "SMT proof checker: invalid target query goal";
				return false;
			}
			bool           trivially_unsat = false;
			const SmtExpr& ge              = target_query->Exprs()[target_query->Goal()];
			if (ge.kind == SmtExprKind::BoolConst && ge.bool_val)
				trivially_unsat = true;
			for (SmtExprId p: target_query->Premises())
			{
				const SmtExpr& pe = target_query->Exprs()[p];
				if (pe.kind == SmtExprKind::BoolConst && !pe.bool_val)
					trivially_unsat = true;
			}
			if (!trivially_unsat)
			{
				error_out = "SMT proof checker: TrivialConst claimed for query without false premise or true goal";
				return false;
			}
			return VerifyRupCertificateBound(*reply.rup_proof, expected_vc_hash, error_out);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::BoolTseitin)
		{
			if (!reply.rup_proof.has_value() || reply.farkas_proof.has_value())
			{
				error_out = "SMT proof checker: BoolTseitin binding requires an exclusive RUP certificate";
				return false;
			}
			return VerifyBoolRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::BvAig)
		{
			if (!reply.rup_proof.has_value() || reply.farkas_proof.has_value())
			{
				error_out = "SMT proof checker: BvAig binding requires an exclusive RUP certificate";
				return false;
			}
			return VerifyBvRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, reply.proof_binding, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::IntViaBv)
		{
			if (!reply.rup_proof.has_value() || reply.farkas_proof.has_value())
			{
				error_out = "SMT proof checker: IntViaBv binding requires an exclusive RUP certificate";
				return false;
			}
			return VerifyIntViaBvRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, reply.proof_binding, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::LiaFarkas)
		{
			if (!reply.farkas_proof.has_value() || reply.rup_proof.has_value())
			{
				error_out = "SMT proof checker: LiaFarkas binding requires an exclusive Farkas certificate";
				return false;
			}
			return VerifyLiaFarkasOnCanonQuery(
				*target_query, expected_vc_hash, *reply.farkas_proof, reply.proof_binding, error_out
			);
		}

		error_out = "SMT proof checker: missing query-binding proof trailer (fail closed)";
		return false;
	}
}  // namespace Rhenium
