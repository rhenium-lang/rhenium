#include "SmtSolver.h"

#include <algorithm>
#include <cstdint>
#include <sstream>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr SmtInt128 kInt128Max = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
		constexpr SmtInt128 kInt128Min = -kInt128Max - 1;

		std::uint64_t Fnv1a64(std::string_view data)
		{
			std::uint64_t hash = 14695981039346656037ULL;
			for (char c: data)
			{
				hash ^= static_cast<std::uint64_t>(static_cast<unsigned char>(c));
				hash *= 1099511628211ULL;
			}
			return hash;
		}

		bool VarHasBoundedMin(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return true;
			return decl.bit_width > 0 && decl.bit_width <= 127;
		}

		bool VarHasBoundedMax(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return decl.bit_width > 0 && decl.bit_width <= 126;
			return decl.bit_width > 0 && decl.bit_width <= 127;
		}

		SmtInt128 VarMinValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool || !decl.is_signed)
				return 0;
			if (decl.bit_width == 0 || decl.bit_width > 127)
				return kInt128Min;
			return -(SmtInt128{1} << (decl.bit_width - 1));
		}

		SmtInt128 VarMaxValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return 1;
			if (!decl.is_signed)
			{
				if (decl.bit_width == 0 || decl.bit_width >= 127)
					return kInt128Max;
				return (SmtInt128{1} << decl.bit_width) - 1;
			}
			if (decl.bit_width == 0 || decl.bit_width > 127)
				return kInt128Max;
			return (SmtInt128{1} << (decl.bit_width - 1)) - 1;
		}

		SmtUInt128 BvMask(std::uint32_t width)
		{
			if (width == 0)
				return 0;
			if (width >= 128)
				return ~SmtUInt128{0};
			return (SmtUInt128{1} << width) - 1u;
		}

		std::string FormatSmtLibInt(SmtInt128 value)
		{
			if (value >= 0)
				return FormatSmtInt128(value);
			const SmtUInt128 mag = SmtUInt128{0} - static_cast<SmtUInt128>(value);
			return "(- " + FormatSmtUInt128(mag) + ")";
		}

		std::string FormatSmtLibBv(std::uint32_t width, SmtUInt128 val)
		{
			if (width == 0)
				width = 1;
			const SmtUInt128 masked = val & BvMask(width);
			return "(_ bv" + FormatSmtUInt128(masked) + " " + std::to_string(width) + ")";
		}

		// Iterative, memoized, cycle-safe sort analyzer & formatter (fixes F01 stack overflow &
		// exponential `S_{i+1} = Array(S_i, S_i)` expansion).
		struct SortGraphInfo
		{
			bool                       has_cycle = false;
			std::vector<std::uint64_t> hash;
			std::vector<std::string>   str;
		};

		SortGraphInfo AnalyzeQuerySorts(const SmtQuery& query)
		{
			const auto&       sorts   = query.Sorts();
			const std::size_t n_sorts = sorts.size();
			SortGraphInfo     info;
			info.hash.assign(n_sorts, 0u);
			info.str.resize(n_sorts);

			constexpr std::size_t     kMaxSortStrBytes = 4096u;
			std::vector<std::uint8_t> state(n_sorts, 0u);  // 0=unvisited, 1=visiting, 2=done
			struct Frame
			{
				SmtSortId sid;
				bool      post;
			};
			std::vector<Frame> stk;
			stk.reserve(n_sorts);

			auto mix64 = [](std::uint64_t& h, std::uint64_t v) noexcept
			{
				for (unsigned b = 0; b < 8u; ++b)
				{
					h ^= (v >> (b * 8u)) & 0xFFu;
					h *= 1099511628211ULL;
				}
			};

			for (SmtSortId root = 0; root < n_sorts; ++root)
			{
				if (state[root] != 0u)
					continue;
				stk.clear();
				stk.push_back({root, false});
				while (!stk.empty())
				{
					const Frame fr = stk.back();
					stk.pop_back();
					const SmtSortId sid = fr.sid;
					if (fr.post)
					{
						if (state[sid] != 1u)
							continue;
						state[sid]       = 2u;
						const SmtSort& s = sorts[sid];
						std::uint64_t  h = 14695981039346656037ULL;
						mix64(h, static_cast<std::uint64_t>(s.kind));
						switch (s.kind)
						{
							case SmtSortKind::Bool:
								info.hash[sid] = h;
								info.str[sid]  = "Bool";
								break;
							case SmtSortKind::Int:
								info.hash[sid] = h;
								info.str[sid]  = "Int";
								break;
							case SmtSortKind::BitVec:
								{
									const std::uint32_t w = s.param0 ? s.param0 : 1u;
									mix64(h, w);
									info.hash[sid] = h;
									info.str[sid]  = "(_ BitVec " + std::to_string(w) + ")";
									break;
								}
							case SmtSortKind::Uninterpreted:
								mix64(h, s.param0);
								info.hash[sid] = h;
								info.str[sid]  = "U" + std::to_string(s.param0);
								break;
							case SmtSortKind::Array:
								{
									const std::uint64_t h0 =
										s.param0 < n_sorts ? info.hash[s.param0] : 0u;
									const std::uint64_t h1 =
										s.param1 < n_sorts ? info.hash[s.param1] : 0u;
									mix64(h, h0);
									mix64(h, h1);
									info.hash[sid]       = h;
									const std::string& a = s.param0 < n_sorts ? info.str[s.param0]
									                                          : std::string("Int");
									const std::string& b = s.param1 < n_sorts ? info.str[s.param1]
									                                          : std::string("Int");
									if (a.size() + b.size() + 10u <= kMaxSortStrBytes)
										info.str[sid] = "(Array " + a + " " + b + ")";
									else
										info.str[sid] = "S#" + std::to_string(h);
									break;
								}
						}
						continue;
					}
					if (state[sid] == 2u)
						continue;
					if (state[sid] == 1u)
					{
						info.has_cycle = true;
						continue;
					}
					state[sid] = 1u;
					stk.push_back({sid, true});
					const SmtSort& s = sorts[sid];
					if (s.kind == SmtSortKind::Array)
					{
						for (SmtSortId child: {s.param1, s.param0})
						{
							if (child >= n_sorts)
								continue;
							if (state[child] == 1u)
								info.has_cycle = true;
							else if (state[child] == 0u)
								stk.push_back({child, false});
						}
					}
				}
			}
			return info;
		}

		std::string FormatSmtLibSortCached(const SortGraphInfo& info, SmtSortId sid)
		{
			if (sid >= info.str.size() || info.str[sid].empty())
				return "Int";
			return info.str[sid];
		}

		std::uint32_t ExprBitWidth(const SmtQuery& query, SmtExprId id)
		{
			if (id >= query.Exprs().size())
				return 0;
			const SmtExpr& e = query.Exprs()[id];
			if (e.bit_width > 0)
				return e.bit_width;
			if (e.sort < query.Sorts().size()
			    && query.Sorts()[e.sort].kind == SmtSortKind::BitVec)
				return query.Sorts()[e.sort].param0;
			if (e.kind == SmtExprKind::Var && e.var < query.Vars().size())
				return query.Vars()[e.var].bit_width;
			return 0;
		}

		// Iterative, stack-safe, byte- and op-bounded SMT-LIB2 expression renderer (fixes F01!).
		bool EmitSmtExprIter(
			const SmtQuery&                   query,
			const SortGraphInfo&              sort_info,
			SmtExprId                         root_id,
			const std::vector<std::uint32_t>& canon_idx,
			std::string&                      out,
			CanonicalSmtVC&                   flags,
			std::size_t&                      ops_remaining,
			std::size_t                       max_bytes
		)
		{
			struct RenderItem
			{
				bool        is_expr = false;
				SmtExprId   expr_id = kInvalidSmtExpr;
				const char* lit     = nullptr;
				std::string str;
			};
			std::vector<RenderItem> stk;
			stk.reserve(64u);
			stk.push_back(RenderItem{true, root_id, nullptr, {}});

			auto push_expr = [&](SmtExprId eid) { stk.push_back(RenderItem{true, eid, nullptr, {}}); };
			auto push_lit  = [&](const char* s) { stk.push_back(RenderItem{false, 0u, s, {}}); };
			auto push_str  = [&](std::string s) { stk.push_back(RenderItem{false, 0u, nullptr, std::move(s)}); };

			while (!stk.empty())
			{
				if (ops_remaining == 0u || out.size() > max_bytes)
					return false;
				--ops_remaining;

				RenderItem it = std::move(stk.back());
				stk.pop_back();
				if (!it.is_expr)
				{
					if (it.lit != nullptr)
						out.append(it.lit);
					else
						out.append(it.str);
					if (out.size() > max_bytes)
						return false;
					continue;
				}
				const SmtExprId id = it.expr_id;
				if (id >= query.Exprs().size())
				{
					out.append("false");
					continue;
				}
				const SmtExpr&    e    = query.Exprs()[id];
				const std::size_t base = stk.size();
				bool              handled = true;
				switch (e.kind)
				{
					case SmtExprKind::Var:
						out.push_back('v');
						out.append(std::to_string(e.var < canon_idx.size() ? canon_idx[e.var] : e.var));
						break;
					case SmtExprKind::IntConst:
						out.append(FormatSmtLibInt(e.int_value));
						break;
					case SmtExprKind::BoolConst:
						out.append(e.bool_val ? "true" : "false");
						break;
					case SmtExprKind::BvConst:
						flags.uses_bv = true;
						out.append(FormatSmtLibBv(e.bit_width, e.bv_value));
						break;
					case SmtExprKind::Neg:
						push_lit("(- ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::Not:
						push_lit("(not ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::BvNeg:
						flags.uses_bv = true;
						push_lit("(bvneg ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::BvNot:
						flags.uses_bv = true;
						push_lit("(bvnot ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::BvExtract:
						flags.uses_bv = true;
						push_str("((_ extract " + std::to_string(e.hi) + " " + std::to_string(e.lo) + ") ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::BvZExt:
						{
							flags.uses_bv = true;
							const std::uint32_t src_w = ExprBitWidth(query, e.a);
							const std::uint32_t ext   = e.bit_width > src_w ? (e.bit_width - src_w) : 0u;
							push_str("((_ zero_extend " + std::to_string(ext) + ") ");
							push_expr(e.a);
							push_lit(")");
							break;
						}
					case SmtExprKind::BvSExt:
						{
							flags.uses_bv = true;
							const std::uint32_t src_w = ExprBitWidth(query, e.a);
							const std::uint32_t ext   = e.bit_width > src_w ? (e.bit_width - src_w) : 0u;
							push_str("((_ sign_extend " + std::to_string(ext) + ") ");
							push_expr(e.a);
							push_lit(")");
							break;
						}
					case SmtExprKind::BvTrunc:
						{
							flags.uses_bv = true;
							const std::uint32_t hi = e.bit_width > 0 ? (e.bit_width - 1u) : 0u;
							push_str("((_ extract " + std::to_string(hi) + " 0) ");
							push_expr(e.a);
							push_lit(")");
							break;
						}
					case SmtExprKind::BvToUInt:
						flags.uses_bv = true;
						push_lit("(bv2nat ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::BvToSInt:
						{
							flags.uses_bv = true;
							const std::uint32_t w = ExprBitWidth(query, e.a);
							const std::string   pow2 =
								w >= 128u ? std::string("340282366920938463463374607431768211456")
								          : FormatSmtUInt128(SmtUInt128{1} << w);
							push_lit("(ite (bvslt ");
							push_expr(e.a);
							push_str(" " + FormatSmtLibBv(w, 0) + ") (- (bv2nat ");
							push_expr(e.a);
							push_str(") " + pow2 + ") (bv2nat ");
							push_expr(e.a);
							push_lit("))");
							break;
						}
					case SmtExprKind::IntToBv:
						flags.uses_bv = true;
						push_str("((_ int2bv " + std::to_string(e.bit_width ? e.bit_width : 1u) + ") ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::Ite:
						push_lit("(ite ");
						push_expr(e.a);
						push_lit(" ");
						push_expr(e.b);
						push_lit(" ");
						push_expr(e.c);
						push_lit(")");
						break;
					case SmtExprKind::Ne:
						push_lit("(not (= ");
						push_expr(e.a);
						push_lit(" ");
						push_expr(e.b);
						push_lit("))");
						break;
					case SmtExprKind::UfApp:
						flags.uses_uf = true;
						if (e.args.empty())
						{
							out.append("uf");
							out.append(std::to_string(e.uf_decl));
						}
						else
						{
							push_str("(uf" + std::to_string(e.uf_decl));
							for (SmtExprId arg: e.args)
							{
								push_lit(" ");
								push_expr(arg);
							}
							push_lit(")");
						}
						break;
					case SmtExprKind::ArraySelect:
						flags.uses_array = true;
						push_lit("(select ");
						push_expr(e.a);
						push_lit(" ");
						push_expr(e.b);
						push_lit(")");
						break;
					case SmtExprKind::ArrayStore:
						flags.uses_array = true;
						push_lit("(store ");
						push_expr(e.a);
						push_lit(" ");
						push_expr(e.b);
						push_lit(" ");
						push_expr(e.c);
						push_lit(")");
						break;
					case SmtExprKind::ArrayConst:
						flags.uses_array = true;
						push_str("((as const " + FormatSmtLibSortCached(sort_info, e.sort) + ") ");
						push_expr(e.a);
						push_lit(")");
						break;
					case SmtExprKind::ForallRange:
						{
							flags.uses_quant = true;
							const std::uint32_t bv =
								e.var < canon_idx.size() ? canon_idx[e.var] : e.var;
							const std::string bvs = std::to_string(bv);
							push_str("(forall ((v" + bvs + " Int)) (=> (and (<= ");
							push_expr(e.a);
							push_str(" v" + bvs + ") (< v" + bvs + " ");
							push_expr(e.b);
							push_lit(")) ");
							push_expr(e.c);
							push_lit("))");
							break;
						}
					case SmtExprKind::BvUAddOvf:
					case SmtExprKind::BvSAddOvf:
					case SmtExprKind::BvUSubOvf:
					case SmtExprKind::BvSSubOvf:
					case SmtExprKind::BvUMulOvf:
					case SmtExprKind::BvSMulOvf:
						{
							flags.uses_bv = true;
							const std::uint32_t w = ExprBitWidth(query, e.a);
							if (e.kind == SmtExprKind::BvUAddOvf)
							{
								push_lit("(bvult (bvadd ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_lit(") ");
								push_expr(e.a);
								push_lit(")");
							}
							else if (e.kind == SmtExprKind::BvUSubOvf)
							{
								push_lit("(bvult ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_lit(")");
							}
							else if (e.kind == SmtExprKind::BvSAddOvf)
							{
								push_lit("(not (= ((_ sign_extend 1) (bvadd ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_lit(")) (bvadd ((_ sign_extend 1) ");
								push_expr(e.a);
								push_lit(") ((_ sign_extend 1) ");
								push_expr(e.b);
								push_lit("))))");
							}
							else if (e.kind == SmtExprKind::BvSSubOvf)
							{
								push_lit("(not (= ((_ sign_extend 1) (bvsub ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_lit(")) (bvsub ((_ sign_extend 1) ");
								push_expr(e.a);
								push_lit(") ((_ sign_extend 1) ");
								push_expr(e.b);
								push_lit("))))");
							}
							else if (e.kind == SmtExprKind::BvUMulOvf)
							{
								const std::string ws = std::to_string(w);
								push_str("(not (= ((_ zero_extend " + ws + ") (bvmul ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_str(")) (bvmul ((_ zero_extend " + ws + ") ");
								push_expr(e.a);
								push_str(") ((_ zero_extend " + ws + ") ");
								push_expr(e.b);
								push_lit("))))");
							}
							else
							{
								const std::string ws = std::to_string(w);
								push_str("(not (= ((_ sign_extend " + ws + ") (bvmul ");
								push_expr(e.a);
								push_lit(" ");
								push_expr(e.b);
								push_str(")) (bvmul ((_ sign_extend " + ws + ") ");
								push_expr(e.a);
								push_str(") ((_ sign_extend " + ws + ") ");
								push_expr(e.b);
								push_lit("))))");
							}
							break;
						}
					case SmtExprKind::BvPopcount:
					case SmtExprKind::BvBswap:
					case SmtExprKind::BvCtlz:
					case SmtExprKind::BvCttz:
						{
							flags.uses_bv = true;
							const std::uint32_t w = ExprBitWidth(query, e.a);
							if (w == 0)
							{
								out.append("#b0");
								break;
							}
							if (e.kind == SmtExprKind::BvBswap)
							{
								if ((w & 7u) != 0u || w <= 8u)
								{
									push_expr(e.a);
									break;
								}
								const std::uint32_t nb = w / 8u;
								const std::string   v  = "_bs_" + std::to_string(id);
								std::string         tail = ")) ";
								for (std::uint32_t b = 0; b + 1u < nb; ++b)
									tail += "(concat ((_ extract " + std::to_string(b * 8u + 7u) + " "
									      + std::to_string(b * 8u) + ") " + v + ") ";
								tail += "((_ extract " + std::to_string(w - 1u) + " "
								      + std::to_string(w - 8u) + ") " + v + ")";
								for (std::uint32_t b = 0; b + 1u < nb; ++b)
									tail.push_back(')');
								tail.push_back(')');
								push_str("(let ((" + v + " ");
								push_expr(e.a);
								push_str(std::move(tail));
								break;
							}
							if (e.kind == SmtExprKind::BvPopcount)
							{
								if (w == 1u)
								{
									push_expr(e.a);
									break;
								}
								const std::string v    = "_pc_" + std::to_string(id);
								std::string       tail = ")) ";
								for (std::uint32_t b = 0; b + 1u < w; ++b)
									tail += "(bvadd ((_ zero_extend " + std::to_string(w - 1u)
									      + ") ((_ extract " + std::to_string(b) + " "
									      + std::to_string(b) + ") " + v + ")) ";
								tail += "((_ zero_extend " + std::to_string(w - 1u)
								      + ") ((_ extract " + std::to_string(w - 1u) + " "
								      + std::to_string(w - 1u) + ") " + v + "))";
								for (std::uint32_t b = 0; b + 1u < w; ++b)
									tail.push_back(')');
								tail.push_back(')');
								push_str("(let ((" + v + " ");
								push_expr(e.a);
								push_str(std::move(tail));
								break;
							}
							const bool        is_lz = (e.kind == SmtExprKind::BvCtlz);
							const std::string v =
								(is_lz ? "_lz_" : "_tz_") + std::to_string(id);
							std::string tail = ")) ";
							for (std::uint32_t i = 0; i < w; ++i)
							{
								const std::uint32_t bit = is_lz ? (w - 1u - i) : i;
								tail += "(ite (= ((_ extract " + std::to_string(bit) + " "
								      + std::to_string(bit) + ") " + v + ") #b1) "
								      + FormatSmtLibBv(w, i) + " ";
							}
							tail += FormatSmtLibBv(w, w);
							for (std::uint32_t i = 0; i < w; ++i)
								tail.push_back(')');
							tail.push_back(')');
							push_str("(let ((" + v + " ");
							push_expr(e.a);
							push_str(std::move(tail));
							break;
						}
					default:
						handled = false;
						break;
				}
				if (!handled)
				{
					const char* op = "=";
					switch (e.kind)
					{
						case SmtExprKind::Add: op = "+"; break;
						case SmtExprKind::Sub: op = "-"; break;
						case SmtExprKind::Mul:
							op = "*";
							if (e.a < query.Exprs().size() && e.b < query.Exprs().size()
							    && query.Exprs()[e.a].kind != SmtExprKind::IntConst
							    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
								flags.uses_nia = true;
							break;
						case SmtExprKind::Div:
							op = "rhn_tdiv";
							if (e.b < query.Exprs().size()
							    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
								flags.uses_nia = true;
							break;
						case SmtExprKind::Mod:
							op = "rhn_tmod";
							if (e.b < query.Exprs().size()
							    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
								flags.uses_nia = true;
							break;
						case SmtExprKind::DivEuclid:
							op = "div";
							if (e.b < query.Exprs().size()
							    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
								flags.uses_nia = true;
							break;
						case SmtExprKind::ModEuclid:
							op = "mod";
							if (e.b < query.Exprs().size()
							    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
								flags.uses_nia = true;
							break;
						case SmtExprKind::BitAnd:
							op                  = "bvand";
							flags.uses_bv       = true;
							flags.legacy_int_bv = true;
							break;
						case SmtExprKind::BitOr:
							op                  = "bvor";
							flags.uses_bv       = true;
							flags.legacy_int_bv = true;
							break;
						case SmtExprKind::BitXor:
							op                  = "bvxor";
							flags.uses_bv       = true;
							flags.legacy_int_bv = true;
							break;
						case SmtExprKind::Shl:
							op                  = "bvshl";
							flags.uses_bv       = true;
							flags.legacy_int_bv = true;
							break;
						case SmtExprKind::Shr:
							op                  = "bvlshr";
							flags.uses_bv       = true;
							flags.legacy_int_bv = true;
							break;
						case SmtExprKind::BvAdd: flags.uses_bv = true; op = "bvadd"; break;
						case SmtExprKind::BvSub: flags.uses_bv = true; op = "bvsub"; break;
						case SmtExprKind::BvMul: flags.uses_bv = true; op = "bvmul"; break;
						case SmtExprKind::BvUDiv: flags.uses_bv = true; op = "bvudiv"; break;
						case SmtExprKind::BvURem: flags.uses_bv = true; op = "bvurem"; break;
						case SmtExprKind::BvSDiv: flags.uses_bv = true; op = "bvsdiv"; break;
						case SmtExprKind::BvSRem: flags.uses_bv = true; op = "bvsrem"; break;
						case SmtExprKind::BvAnd: flags.uses_bv = true; op = "bvand"; break;
						case SmtExprKind::BvOr: flags.uses_bv = true; op = "bvor"; break;
						case SmtExprKind::BvXor: flags.uses_bv = true; op = "bvxor"; break;
						case SmtExprKind::BvShl: flags.uses_bv = true; op = "bvshl"; break;
						case SmtExprKind::BvLShr: flags.uses_bv = true; op = "bvlshr"; break;
						case SmtExprKind::BvAShr: flags.uses_bv = true; op = "bvashr"; break;
						case SmtExprKind::BvULt: flags.uses_bv = true; op = "bvult"; break;
						case SmtExprKind::BvULe: flags.uses_bv = true; op = "bvule"; break;
						case SmtExprKind::BvSLt: flags.uses_bv = true; op = "bvslt"; break;
						case SmtExprKind::BvSLe: flags.uses_bv = true; op = "bvsle"; break;
						case SmtExprKind::BvConcat: flags.uses_bv = true; op = "concat"; break;
						case SmtExprKind::Eq: op = "="; break;
						case SmtExprKind::Lt: op = "<"; break;
						case SmtExprKind::Le: op = "<="; break;
						case SmtExprKind::Gt: op = ">"; break;
						case SmtExprKind::Ge: op = ">="; break;
						case SmtExprKind::And: op = "and"; break;
						case SmtExprKind::Or: op = "or"; break;
						case SmtExprKind::Xor: op = "xor"; break;
						case SmtExprKind::Implies: op = "=>"; break;
						default: break;
					}
					push_lit("(");
					push_lit(op);
					push_lit(" ");
					push_expr(e.a);
					push_lit(" ");
					push_expr(e.b);
					push_lit(")");
				}
				if (stk.size() > base)
					std::reverse(stk.begin() + static_cast<std::ptrdiff_t>(base), stk.end());
			}
			return out.size() <= max_bytes;
		}
	}  // namespace

	std::string FormatSmtUInt128(SmtUInt128 value)
	{
		if (value == 0)
			return "0";
		std::string out;
		while (value > 0)
		{
			out.push_back(static_cast<char>('0' + static_cast<int>(value % 10)));
			value /= 10;
		}
		std::reverse(out.begin(), out.end());
		return out;
	}

	std::string FormatSmtInt128(SmtInt128 value)
	{
		if (value == 0)
			return "0";
		const bool neg = value < 0;
		SmtUInt128 mag = neg ? (SmtUInt128{0} - static_cast<SmtUInt128>(value))
		                     : static_cast<SmtUInt128>(value);
		std::string out = FormatSmtUInt128(mag);
		if (neg)
			out.insert(out.begin(), '-');
		return out;
	}

	SmtSortId SmtQuery::InternSort(SmtSort sort)
	{
		for (std::size_t i = 0; i < m_sorts.size(); ++i)
			if (m_sorts[i] == sort)
				return static_cast<SmtSortId>(i);
		const SmtSortId id = static_cast<SmtSortId>(m_sorts.size());
		m_sorts.push_back(sort);
		return id;
	}

	SmtSortId SmtQuery::BoolSort() { return InternSort(SmtSort{SmtSortKind::Bool, 0, 0}); }
	SmtSortId SmtQuery::IntSort() { return InternSort(SmtSort{SmtSortKind::Int, 0, 0}); }
	SmtSortId SmtQuery::BitVecSort(std::uint32_t width)
	{
		return InternSort(SmtSort{SmtSortKind::BitVec, width ? width : 1u, 0});
	}
	SmtSortId SmtQuery::ArraySort(SmtSortId index_sort, SmtSortId elem_sort)
	{
		// Reject forward/self-referential or out-of-range component sort IDs (fixes F01/F09!).
		if (index_sort >= m_sorts.size() || elem_sort >= m_sorts.size())
			return kInvalidSmtSort;
		return InternSort(SmtSort{SmtSortKind::Array, index_sort, elem_sort});
	}
	SmtSortId SmtQuery::UninterpretedSort(std::uint32_t symbol_id)
	{
		return InternSort(SmtSort{SmtSortKind::Uninterpreted, symbol_id, 0});
	}

	SmtVarId SmtQuery::AddVar(
		std::string   name,
		std::uint32_t bit_width,
		bool          is_signed,
		bool          is_bool
	)
	{
		const SmtSortId sort = is_bool ? BoolSort() : IntSort();
		const SmtVarId  id   = static_cast<SmtVarId>(m_vars.size());
		m_vars.push_back(SmtVarDecl{id, std::move(name), bit_width, is_signed, is_bool, sort});
		return id;
	}

	SmtVarId SmtQuery::AddBvVar(std::string name, std::uint32_t bit_width)
	{
		const std::uint32_t w    = bit_width ? bit_width : 1u;
		const SmtSortId     sort = BitVecSort(w);
		const SmtVarId      id   = static_cast<SmtVarId>(m_vars.size());
		m_vars.push_back(SmtVarDecl{id, std::move(name), w, false, false, sort});
		return id;
	}

	SmtVarId SmtQuery::AddArrayVar(std::string name, SmtSortId index_sort, SmtSortId elem_sort)
	{
		const SmtSortId sort = ArraySort(index_sort, elem_sort);
		const SmtVarId  id   = static_cast<SmtVarId>(m_vars.size());
		m_vars.push_back(SmtVarDecl{id, std::move(name), 0, false, false, sort});
		return id;
	}

	SmtVarId SmtQuery::AddSortedVar(std::string name, SmtSortId sort)
	{
		const SmtVarId id = static_cast<SmtVarId>(m_vars.size());
		std::uint32_t  bw = 0;
		bool           is = false;
		bool           ib = false;
		// Forward/invalid sort IDs must remain permanently invalid (kInvalidSmtSort, fixes F09!).
		if (sort >= m_sorts.size())
		{
			m_vars.push_back(SmtVarDecl{id, std::move(name), 0, false, false, kInvalidSmtSort});
			return id;
		}
		if (m_sorts[sort].kind == SmtSortKind::Bool)
		{
			bw = 1;
			ib = true;
		}
		else if (m_sorts[sort].kind == SmtSortKind::Int)
		{
			// Explicit mathematical `Int` sort is full unbounded Z (no unintended >= 0 bound!).
			bw = 0;
			is = true;
		}
		else if (m_sorts[sort].kind == SmtSortKind::BitVec)
			bw = m_sorts[sort].param0;
		m_vars.push_back(SmtVarDecl{id, std::move(name), bw, is, ib, sort});
		return id;
	}

	SmtUfDeclId SmtQuery::AddUfDecl(
		std::string            name,
		std::vector<SmtSortId> param_sorts,
		SmtSortId              result_sort
	)
	{
		const SmtUfDeclId id = static_cast<SmtUfDeclId>(m_uf_decls.size());
		m_uf_decls.push_back(
			SmtUfDecl{id, std::move(name), std::move(param_sorts), result_sort}
		);
		return id;
	}

	SmtSortId SmtQuery::ExprSort(SmtExprId id) const
	{
		if (id >= m_exprs.size())
			return kInvalidSmtSort;
		return m_exprs[id].sort;
	}

	SmtExprId SmtQuery::Var(SmtVarId id)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::Var;
		e.var  = id;
		if (id < m_vars.size())
		{
			e.sort = m_vars[id].sort;
			if (e.sort < m_sorts.size() && m_sorts[e.sort].kind == SmtSortKind::BitVec)
				e.bit_width = m_sorts[e.sort].param0;
		}
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::IntConst(SmtInt128 value)
	{
		const SmtSortId is  = IntSort();
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = SmtExprKind::IntConst;
		e.int_value = value;
		e.sort      = is;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::BoolConst(bool value)
	{
		const SmtSortId bs  = BoolSort();
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind     = SmtExprKind::BoolConst;
		e.bool_val = value;
		e.sort     = bs;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::BvConst(std::uint32_t bit_width, SmtUInt128 value)
	{
		const std::uint32_t w   = bit_width ? bit_width : 1u;
		const SmtSortId     bvs = BitVecSort(w);
		const SmtExprId     eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr             e;
		e.kind      = SmtExprKind::BvConst;
		e.bit_width = w;
		e.bv_value  = value & BvMask(w);
		e.sort      = bvs;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::Unary(SmtExprKind kind, SmtExprId a)
	{
		const SmtSortId as  = ExprSort(a);
		SmtSortId       rs  = as;
		std::uint32_t   rbw = a < m_exprs.size() ? m_exprs[a].bit_width : 0u;
		if (kind == SmtExprKind::Not)
		{
			rs  = BoolSort();
			rbw = 0;
		}
		else if (kind == SmtExprKind::Neg || kind == SmtExprKind::BvToUInt
		         || kind == SmtExprKind::BvToSInt)
		{
			rs  = IntSort();
			rbw = 0;
		}
		else if (kind == SmtExprKind::BvNeg || kind == SmtExprKind::BvNot
		         || kind == SmtExprKind::BvPopcount || kind == SmtExprKind::BvBswap
		         || kind == SmtExprKind::BvCtlz || kind == SmtExprKind::BvCttz)
		{
			if (rbw == 0 && as < m_sorts.size() && m_sorts[as].kind == SmtSortKind::BitVec)
				rbw = m_sorts[as].param0;
			if (rbw > 0)
				rs = BitVecSort(rbw);
		}
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = kind;
		e.a         = a;
		e.sort      = rs;
		e.bit_width = rbw;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::Binary(SmtExprKind kind, SmtExprId a, SmtExprId b)
	{
		const SmtSortId as  = ExprSort(a);
		const SmtSortId bs  = ExprSort(b);
		SmtSortId       rs  = as;
		std::uint32_t   rbw = a < m_exprs.size() ? m_exprs[a].bit_width : 0u;
		switch (kind)
		{
			case SmtExprKind::Eq:
			case SmtExprKind::Ne:
			case SmtExprKind::Lt:
			case SmtExprKind::Le:
			case SmtExprKind::Gt:
			case SmtExprKind::Ge:
			case SmtExprKind::And:
			case SmtExprKind::Or:
			case SmtExprKind::Xor:
			case SmtExprKind::Implies:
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
				rs  = BoolSort();
				rbw = 0;
				break;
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
				rs  = IntSort();
				rbw = 0;
				break;
			case SmtExprKind::BvConcat:
				{
					const std::uint32_t wa =
						rbw ? rbw
						    : (as < m_sorts.size() && m_sorts[as].kind == SmtSortKind::BitVec
						           ? m_sorts[as].param0
						           : 0u);
					const std::uint32_t wb =
						(b < m_exprs.size() && m_exprs[b].bit_width)
							? m_exprs[b].bit_width
							: (bs < m_sorts.size() && m_sorts[bs].kind == SmtSortKind::BitVec
							       ? m_sorts[bs].param0
							       : 0u);
					rbw = wa + wb;
					rs  = BitVecSort(rbw ? rbw : 1u);
					break;
				}
			default:
				if (rbw == 0 && as < m_sorts.size() && m_sorts[as].kind == SmtSortKind::BitVec)
					rbw = m_sorts[as].param0;
				if (rbw > 0)
					rs = BitVecSort(rbw);
				break;
		}
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = kind;
		e.a         = a;
		e.b         = b;
		e.sort      = rs;
		e.bit_width = rbw;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::Ite(SmtExprId cond, SmtExprId then_expr, SmtExprId else_expr)
	{
		const SmtSortId ts  = ExprSort(then_expr);
		std::uint32_t   tbw = then_expr < m_exprs.size() ? m_exprs[then_expr].bit_width : 0u;
		if (tbw == 0 && ts < m_sorts.size() && m_sorts[ts].kind == SmtSortKind::BitVec)
			tbw = m_sorts[ts].param0;
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = SmtExprKind::Ite;
		e.a         = cond;
		e.b         = then_expr;
		e.c         = else_expr;
		e.sort      = ts;
		e.bit_width = tbw;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::BvExtract(SmtExprId expr, std::uint32_t hi, std::uint32_t lo)
	{
		const std::uint32_t w   = hi >= lo ? (hi - lo + 1u) : 1u;
		const SmtSortId     bvs = BitVecSort(w);
		const SmtExprId     eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr             e;
		e.kind      = SmtExprKind::BvExtract;
		e.a         = expr;
		e.hi        = hi;
		e.lo        = lo;
		e.bit_width = w;
		e.sort      = bvs;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::BvResize(SmtExprKind kind, SmtExprId expr, std::uint32_t target_width)
	{
		const std::uint32_t w   = target_width ? target_width : 1u;
		const SmtSortId     bvs = BitVecSort(w);
		const SmtExprId     eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr             e;
		e.kind      = kind;
		e.a         = expr;
		e.bit_width = w;
		e.sort      = bvs;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::IntToBv(SmtExprId expr, std::uint32_t target_width)
	{
		return BvResize(SmtExprKind::IntToBv, expr, target_width);
	}

	SmtExprId SmtQuery::UfApp(SmtUfDeclId decl, std::vector<SmtExprId> args)
	{
		SmtSortId     rs  = kInvalidSmtSort;
		std::uint32_t rbw = 0;
		if (decl < m_uf_decls.size())
		{
			rs = m_uf_decls[decl].result_sort;
			if (rs < m_sorts.size() && m_sorts[rs].kind == SmtSortKind::BitVec)
				rbw = m_sorts[rs].param0;
		}
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = SmtExprKind::UfApp;
		e.uf_decl   = decl;
		e.args      = std::move(args);
		e.sort      = rs;
		e.bit_width = rbw;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::ArraySelect(SmtExprId arr, SmtExprId idx)
	{
		SmtSortId     rs  = kInvalidSmtSort;
		std::uint32_t rbw = 0;
		const SmtSortId as = ExprSort(arr);
		if (as < m_sorts.size() && m_sorts[as].kind == SmtSortKind::Array)
		{
			rs = m_sorts[as].param1;
			if (rs < m_sorts.size() && m_sorts[rs].kind == SmtSortKind::BitVec)
				rbw = m_sorts[rs].param0;
		}
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = SmtExprKind::ArraySelect;
		e.a         = arr;
		e.b         = idx;
		e.sort      = rs;
		e.bit_width = rbw;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::ArrayStore(SmtExprId arr, SmtExprId idx, SmtExprId val)
	{
		const SmtSortId as  = ExprSort(arr);
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::ArrayStore;
		e.a    = arr;
		e.b    = idx;
		e.c    = val;
		e.sort = as;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::ArrayConst(SmtSortId index_sort, SmtSortId elem_sort, SmtExprId default_val)
	{
		const SmtSortId as  = ArraySort(index_sort, elem_sort);
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::ArrayConst;
		e.a    = default_val;
		e.sort = as;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	SmtExprId SmtQuery::ForallRange(
		SmtVarId  bound_var,
		SmtExprId lo_inclusive,
		SmtExprId hi_exclusive,
		SmtExprId body
	)
	{
		const SmtSortId bs  = BoolSort();
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::ForallRange;
		e.var  = bound_var;
		e.a    = lo_inclusive;
		e.b    = hi_exclusive;
		e.c    = body;
		e.sort = bs;
		m_exprs.push_back(std::move(e));
		return eid;
	}

	void SmtQuery::AddPremise(SmtExprId expr)
	{
		if (expr != kInvalidSmtExpr)
			m_premises.push_back(expr);
	}

	void SmtQuery::SetGoal(SmtExprId expr) { m_goal = expr; }

	std::vector<SmtVarId> CanonicalSmtVarOrder(const SmtQuery& query)
	{
		const std::size_t     n_vars  = query.Vars().size();
		const std::size_t     n_exprs = query.Exprs().size();
		std::vector<bool>     seen_var(n_vars, false);
		std::vector<bool>     seen_expr(n_exprs, false);
		std::vector<SmtVarId> order;
		order.reserve(n_vars);

		// Iterative preorder DFS (exact match with recursive visit(a, b, c, args...);
		// never overflows C++ stack on 65,536-node chains).
		std::vector<SmtExprId> stk;
		auto visit_root = [&](SmtExprId root)
		{
			if (root >= n_exprs || seen_expr[root])
				return;
			stk.push_back(root);
			while (!stk.empty())
			{
				const SmtExprId id = stk.back();
				stk.pop_back();
				if (id >= n_exprs || seen_expr[id])
					continue;
				seen_expr[id]    = true;
				const SmtExpr& e = query.Exprs()[id];
				if ((e.kind == SmtExprKind::Var || e.kind == SmtExprKind::ForallRange)
				    && e.var < n_vars && !seen_var[e.var])
				{
					seen_var[e.var] = true;
					order.push_back(e.var);
				}
				// Push children in reverse order so pop order is a, b, c, args[0..k-1].
				for (std::size_t i = e.args.size(); i > 0u; --i)
					if (e.args[i - 1u] != kInvalidSmtExpr && e.args[i - 1u] < n_exprs
					    && !seen_expr[e.args[i - 1u]])
						stk.push_back(e.args[i - 1u]);
				if (e.c != kInvalidSmtExpr && e.c < n_exprs && !seen_expr[e.c])
					stk.push_back(e.c);
				if (e.b != kInvalidSmtExpr && e.b < n_exprs && !seen_expr[e.b])
					stk.push_back(e.b);
				if (e.a != kInvalidSmtExpr && e.a < n_exprs && !seen_expr[e.a])
					stk.push_back(e.a);
			}
		};
		visit_root(query.Goal());
		for (SmtExprId p: query.Premises())
			visit_root(p);
		for (SmtVarId v = 0; v < n_vars; ++v)
			if (!seen_var[v])
				order.push_back(v);
		return order;
	}

	CanonicalSmtVC CanonicalizeSmtQuery(
		const SmtQuery& query,
		std::uint64_t   rlimit,
		bool            emit_smtlib2
	)
	{
		CanonicalSmtVC              result;
		const std::size_t           n_vars = query.Vars().size();
		const std::vector<SmtVarId> order  = CanonicalSmtVarOrder(query);
		std::vector<std::uint32_t>  canon_idx(n_vars, kInvalidSmtVar);
		for (std::size_t ci = 0; ci < order.size(); ++ci)
			canon_idx[order[ci]] = static_cast<std::uint32_t>(ci);

		// Analyze sort graph iteratively (cycle-safe, O(S) memoized — fixes F01!).
		const SortGraphInfo sort_info = AnalyzeQuerySorts(query);

		// Build reachable topological node list iteratively (O(N), stack-safe on 65,536-node chains,
		// detects expression cycles explicitly, ignores unreachable dead quantifiers).
		const std::size_t         n_exprs        = query.Exprs().size();
		bool                      has_expr_cycle = false;
		std::vector<std::uint8_t> rstate(n_exprs, 0u);
		std::vector<SmtExprId>    topo;
		topo.reserve(n_exprs);
		struct TopoFrame
		{
			SmtExprId id;
			bool      post;
		};
		std::vector<TopoFrame> tstk;
		auto collect_topo = [&](SmtExprId root)
		{
			if (root >= n_exprs || rstate[root] != 0u)
				return;
			tstk.push_back({root, false});
			while (!tstk.empty())
			{
				const TopoFrame fr = tstk.back();
				tstk.pop_back();
				if (fr.post)
				{
					if (rstate[fr.id] == 1u)
					{
						rstate[fr.id] = 2u;
						topo.push_back(fr.id);
					}
					continue;
				}
				if (fr.id >= n_exprs || rstate[fr.id] == 2u)
					continue;
				if (rstate[fr.id] == 1u)
				{
					has_expr_cycle = true;
					continue;
				}
				rstate[fr.id] = 1u;
				tstk.push_back({fr.id, true});
				const SmtExpr& e     = query.Exprs()[fr.id];
				auto           visit = [&](SmtExprId cid)
				{
					if (cid >= n_exprs)
						return;
					if (rstate[cid] == 1u)
						has_expr_cycle = true;
					else if (rstate[cid] == 0u)
						tstk.push_back({cid, false});
				};
				for (std::size_t i = e.args.size(); i > 0u; --i)
					visit(e.args[i - 1u]);
				visit(e.c);
				visit(e.b);
				visit(e.a);
			}
		};
		for (SmtExprId p: query.Premises())
			collect_topo(p);
		if (query.Goal() != kInvalidSmtExpr)
			collect_topo(query.Goal());

		// Track lexical free variable occurrences (distinguishes bound-only vs free+bound — F11!).
		std::vector<bool>          has_free_occ(n_vars, false);
		std::vector<bool>          is_bound_var(n_vars, false);
		for (SmtExprId id: topo)
		{
			const SmtExpr& e = query.Exprs()[id];
			if (e.kind == SmtExprKind::ForallRange && e.var < n_vars)
				is_bound_var[e.var] = true;
		}
		if (!has_expr_cycle)
		{
			// Iterative lexical scope scan (memoized by (nid, any_binder_active) -> O(N) when no
			// binders are active, exact lexical tracking inside ForallRange bodies).
			std::vector<std::uint32_t> bound_depth(n_vars, 0u);
			std::vector<std::uint8_t>  seen_unscoped(n_exprs, 0u);
			std::uint32_t              active_binders = 0u;
			struct ScopeFrame
			{
				SmtExprId id;
				bool      exit_binder;
				SmtVarId  bvar;
			};
			std::vector<ScopeFrame> sstk;
			std::size_t             scope_visits = 0u;
			auto scan_free = [&](SmtExprId root)
			{
				if (root >= n_exprs)
					return;
				sstk.clear();
				sstk.push_back({root, false, kInvalidSmtVar});
				while (!sstk.empty() && scope_visits < 500000u)
				{
					const ScopeFrame sf = sstk.back();
					sstk.pop_back();
					if (sf.exit_binder)
					{
						if (sf.bvar < n_vars && bound_depth[sf.bvar] > 0u)
							--bound_depth[sf.bvar];
						if (active_binders > 0u)
							--active_binders;
						continue;
					}
					if (sf.id >= n_exprs)
						continue;
					if (active_binders == 0u)
					{
						if (seen_unscoped[sf.id])
							continue;
						seen_unscoped[sf.id] = 1u;
					}
					++scope_visits;
					const SmtExpr& e = query.Exprs()[sf.id];
					if (e.kind == SmtExprKind::Var)
					{
						if (e.var < n_vars && bound_depth[e.var] == 0u)
							has_free_occ[e.var] = true;
						continue;
					}
					if (e.kind == SmtExprKind::ForallRange)
					{
						// `e.a` (lo) and `e.b` (hi) are outside the binder; `e.c` (body) is inside!
						if (e.c < n_exprs)
						{
							if (e.var < n_vars)
							{
								sstk.push_back({0u, true, e.var});
								++bound_depth[e.var];
								++active_binders;
							}
							sstk.push_back({e.c, false, kInvalidSmtVar});
						}
						if (e.b < n_exprs)
							sstk.push_back({e.b, false, kInvalidSmtVar});
						if (e.a < n_exprs)
							sstk.push_back({e.a, false, kInvalidSmtVar});
						continue;
					}
					for (std::size_t i = e.args.size(); i > 0u; --i)
						if (e.args[i - 1u] < n_exprs)
							sstk.push_back({e.args[i - 1u], false, kInvalidSmtVar});
					if (e.c < n_exprs)
						sstk.push_back({e.c, false, kInvalidSmtVar});
					if (e.b < n_exprs)
						sstk.push_back({e.b, false, kInvalidSmtVar});
					if (e.a < n_exprs)
						sstk.push_back({e.a, false, kInvalidSmtVar});
				}
			};
			for (SmtExprId p: query.Premises())
				scan_free(p);
			if (query.Goal() != kInvalidSmtExpr)
				scan_free(query.Goal());
			// If budget cut short inside binders, conservatively declare all non-bound vars + free vars.
			if (scope_visits >= 500000u)
				for (std::size_t v = 0; v < n_vars; ++v)
					if (!is_bound_var[v])
						has_free_occ[v] = true;
		}
		else
		{
			for (std::size_t v = 0; v < n_vars; ++v)
				if (!is_bound_var[v])
					has_free_occ[v] = true;
		}

		// Compute O(N) structural DAG hashes per node, accurate rendering cost, and theory flags.
		std::vector<std::uint64_t> node_hash(n_exprs, 0u);
		std::vector<std::uint64_t> tree_cost(n_exprs, 1u);
		for (SmtExprId id: topo)
		{
			const SmtExpr& e = query.Exprs()[id];
			std::uint64_t  h = 14695981039346656037ULL;
			auto mix = [&](std::uint64_t v)
			{
				for (unsigned b = 0; b < 8u; ++b)
				{
					h ^= (v >> (b * 8u)) & 0xFFu;
					h *= 1099511628211ULL;
				}
			};
			mix(static_cast<std::uint64_t>(e.kind));
			mix(e.sort);
			mix(e.bit_width);
			if (e.kind == SmtExprKind::Var)
				mix(e.var < n_vars ? canon_idx[e.var] : e.var);
			else if (e.kind == SmtExprKind::BoolConst)
				mix(e.bool_val ? 1u : 0u);
			else if (e.kind == SmtExprKind::IntConst)
			{
				const SmtUInt128 uv = static_cast<SmtUInt128>(e.int_value);
				mix(static_cast<std::uint64_t>(uv));
				mix(static_cast<std::uint64_t>(uv >> 64));
			}
			else if (e.kind == SmtExprKind::BvConst)
			{
				mix(static_cast<std::uint64_t>(e.bv_value));
				mix(static_cast<std::uint64_t>(e.bv_value >> 64));
			}
			else if (e.kind == SmtExprKind::BvExtract)
			{
				mix(e.hi);
				mix(e.lo);
			}
			else if (e.kind == SmtExprKind::UfApp)
				mix(e.uf_decl);
			else if (e.kind == SmtExprKind::ForallRange)
				mix(e.var < n_vars ? canon_idx[e.var] : e.var);

			std::uint64_t cost = 1u;
			auto add_child = [&](SmtExprId cid, std::uint64_t mult = 1u)
			{
				if (cid < n_exprs)
				{
					mix(node_hash[cid]);
					const std::uint64_t c_add =
						(tree_cost[cid] > 1000000ULL / mult) ? 1000000ULL : (tree_cost[cid] * mult);
					cost = std::min<std::uint64_t>(1000000ULL, cost + c_add);
				}
			};
			// Accurate child emission multiplicities matching `EmitSmtExprIter` (fixes F11!).
			std::uint64_t ma = 1u, mb = 1u;
			if (e.kind == SmtExprKind::BvToSInt)
				ma = 3u;
			else if (e.kind == SmtExprKind::BvUAddOvf)
				ma = 2u;
			else if (e.kind == SmtExprKind::BvSAddOvf || e.kind == SmtExprKind::BvSSubOvf
			         || e.kind == SmtExprKind::BvUMulOvf || e.kind == SmtExprKind::BvSMulOvf)
			{
				ma = 2u;
				mb = 2u;
			}
			else if (e.kind == SmtExprKind::BvPopcount || e.kind == SmtExprKind::BvCtlz
			         || e.kind == SmtExprKind::BvCttz)
			{
				cost = std::min<std::uint64_t>(1000000ULL, cost + ExprBitWidth(query, e.a));
			}
			else if (e.kind == SmtExprKind::BvBswap)
			{
				cost = std::min<std::uint64_t>(1000000ULL, cost + ExprBitWidth(query, e.a) / 8u);
			}
			if (e.a != kInvalidSmtExpr)
				add_child(e.a, ma);
			if (e.b != kInvalidSmtExpr)
				add_child(e.b, mb);
			if (e.c != kInvalidSmtExpr)
				add_child(e.c);
			for (SmtExprId arg: e.args)
				add_child(arg);
			node_hash[id] = h;
			tree_cost[id] = cost;

			// Classify logic flags directly from reachable DAG nodes & sorts (fixes F11!).
			if (e.sort < query.Sorts().size())
			{
				const SmtSortKind esk = query.Sorts()[e.sort].kind;
				if (esk == SmtSortKind::BitVec)
					result.uses_bv = true;
				else if (esk == SmtSortKind::Array)
					result.uses_array = true;
				else if (esk == SmtSortKind::Uninterpreted)
					result.uses_uf = true;
			}
			switch (e.kind)
			{
				case SmtExprKind::ForallRange: result.uses_quant = true; break;
				case SmtExprKind::ArrayConst:
				case SmtExprKind::ArraySelect:
				case SmtExprKind::ArrayStore: result.uses_array = true; break;
				case SmtExprKind::UfApp: result.uses_uf = true; break;
				case SmtExprKind::Mul:
					if (e.a < n_exprs && e.b < n_exprs
					    && query.Exprs()[e.a].kind != SmtExprKind::IntConst
					    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
						result.uses_nia = true;
					break;
				case SmtExprKind::Div:
				case SmtExprKind::Mod:
				case SmtExprKind::DivEuclid:
				case SmtExprKind::ModEuclid:
					if (e.b < n_exprs && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
						result.uses_nia = true;
					break;
				case SmtExprKind::BitAnd:
				case SmtExprKind::BitOr:
				case SmtExprKind::BitXor:
				case SmtExprKind::Shl:
				case SmtExprKind::Shr:
					result.uses_bv       = true;
					result.legacy_int_bv = true;
					break;
				case SmtExprKind::BvPopcount:
				case SmtExprKind::BvBswap:
				case SmtExprKind::BvCtlz:
				case SmtExprKind::BvCttz:
					result.uses_bv = true;
					break;
				default:
					if (e.kind >= SmtExprKind::BvConst && e.kind <= SmtExprKind::IntToBv)
						result.uses_bv = true;
					break;
			}
		}

		// Check variable sorts & UF sorts for logic flags.
		for (const SmtVarDecl& decl: query.Vars())
		{
			if (decl.sort < query.Sorts().size())
			{
				const SmtSortKind k = query.Sorts()[decl.sort].kind;
				if (k == SmtSortKind::BitVec)
					result.uses_bv = true;
				else if (k == SmtSortKind::Array)
					result.uses_array = true;
				else if (k == SmtSortKind::Uninterpreted)
					result.uses_uf = true;
			}
		}
		if (!query.UfDecls().empty())
		{
			result.uses_uf = true;
			for (const SmtUfDecl& ufd: query.UfDecls())
			{
				auto check_sid = [&](SmtSortId sid)
				{
					if (sid < query.Sorts().size())
					{
						const SmtSortKind k = query.Sorts()[sid].kind;
						if (k == SmtSortKind::BitVec)
							result.uses_bv = true;
						else if (k == SmtSortKind::Array)
							result.uses_array = true;
					}
				};
				check_sid(ufd.result_sort);
				for (SmtSortId ps: ufd.param_sorts)
					check_sid(ps);
			}
		}

		const char* logic = "QF_LIA";
		if (result.uses_quant && result.uses_bv)
			logic = "ALL";
		else if (result.uses_quant)
			logic = "AUFLIA";
		else if (result.uses_bv && result.uses_nia)
			logic = "ALL";
		else if (result.uses_bv && (result.uses_array || result.uses_uf))
			logic = "QF_AUFBV";
		else if (result.uses_bv)
			logic = "QF_BV";
		else if (result.uses_nia && (result.uses_array || result.uses_uf))
			logic = "QF_AUFNIA";
		else if (result.uses_nia)
			logic = "QF_NIA";
		else if (result.uses_array || result.uses_uf)
			logic = "QF_AUFLIA";

		// O(N) DAG-based canonical hash (invariant to premise order, immune to DAG/sort blowup!).
		std::vector<std::uint64_t> prem_hashes;
		prem_hashes.reserve(query.Premises().size());
		std::uint64_t total_tree_cost =
			query.Goal() < n_exprs ? tree_cost[query.Goal()] : 1u;
		for (SmtExprId p: query.Premises())
		{
			if (p < n_exprs)
			{
				prem_hashes.push_back(node_hash[p]);
				total_tree_cost = std::min<std::uint64_t>(1000000ULL, total_tree_cost + tree_cost[p]);
			}
		}
		std::sort(prem_hashes.begin(), prem_hashes.end());
		prem_hashes.erase(std::unique(prem_hashes.begin(), prem_hashes.end()), prem_hashes.end());

		std::ostringstream hash_body;
		hash_body << logic << '\n';
		for (std::size_t ci = 0; ci < order.size(); ++ci)
		{
			const SmtVarDecl& decl = query.Vars()[order[ci]];
			hash_body << "v" << ci << ":";
			if (decl.sort < query.Sorts().size()
			    && query.Sorts()[decl.sort].kind != SmtSortKind::Int
			    && query.Sorts()[decl.sort].kind != SmtSortKind::Bool)
				hash_body << FormatSmtLibSortCached(sort_info, decl.sort);
			else
				hash_body << (decl.is_bool ? "B" : (decl.is_signed ? "I" : "U")) << decl.bit_width;
			hash_body << '\n';
		}
		for (const SmtUfDecl& ufd: query.UfDecls())
		{
			hash_body << "uf" << ufd.id << ":(";
			for (SmtSortId ps: ufd.param_sorts)
				hash_body << FormatSmtLibSortCached(sort_info, ps) << ",";
			hash_body << ")->" << FormatSmtLibSortCached(sort_info, ufd.result_sort) << '\n';
		}
		for (std::uint64_t ph: prem_hashes)
			hash_body << "P:" << ph << '\n';
		hash_body << "G:" << (query.Goal() < n_exprs ? node_hash[query.Goal()] : 0u) << '\n';
		result.hash = Fnv1a64(hash_body.str());

		// Skip SMT-LIB2 string expansion when not requested, cyclic, or if DAG expansion exceeds cap.
		if (!emit_smtlib2 || has_expr_cycle || sort_info.has_cycle || total_tree_cost >= 200000ULL)
			return result;

		// Render premises iteratively with explicit op & byte bounds (fixes F01!).
		constexpr std::size_t    kMaxRenderBytes = 4u * 1024u * 1024u;
		std::size_t              ops_remaining   = 600000u;
		std::size_t              total_rendered  = 0u;
		std::vector<std::string> premise_strs;
		premise_strs.reserve(query.Premises().size());
		for (SmtExprId p: query.Premises())
		{
			std::string ps;
			if (!EmitSmtExprIter(
					query, sort_info, p, canon_idx, ps, result, ops_remaining,
					kMaxRenderBytes - total_rendered
				))
				return result;
			total_rendered += ps.size();
			premise_strs.push_back(std::move(ps));
		}
		std::sort(premise_strs.begin(), premise_strs.end());
		premise_strs.erase(std::unique(premise_strs.begin(), premise_strs.end()), premise_strs.end());

		std::string goal_str;
		if (!EmitSmtExprIter(
				query, sort_info, query.Goal(), canon_idx, goal_str, result, ops_remaining,
				kMaxRenderBytes - total_rendered
			))
			return result;

		std::ostringstream smt;
		smt << "(set-option :produce-models true)\n";
		if (rlimit > 0)
			smt << "(set-option :rlimit " << rlimit << ")\n";
		smt << "(set-logic " << logic << ")\n";
		bool uses_tdiv_tmod = (goal_str.find("rhn_tdiv") != std::string::npos
		                       || goal_str.find("rhn_tmod") != std::string::npos);
		for (const std::string& ps: premise_strs)
			if (ps.find("rhn_tdiv") != std::string::npos
			    || ps.find("rhn_tmod") != std::string::npos)
				uses_tdiv_tmod = true;
		if (uses_tdiv_tmod)
		{
			smt << "(define-fun rhn_tdiv ((a Int) (b Int)) Int "
			       "(ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) "
			       "(ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))\n";
			smt << "(define-fun rhn_tmod ((a Int) (b Int)) Int (- a (* (rhn_tdiv a b) b)))\n";
		}
		for (const SmtSort& s: query.Sorts())
			if (s.kind == SmtSortKind::Uninterpreted)
				smt << "(declare-sort U" << s.param0 << " 0)\n";
		for (const SmtUfDecl& ufd: query.UfDecls())
		{
			smt << "(declare-fun uf" << ufd.id << " (";
			for (std::size_t i = 0; i < ufd.param_sorts.size(); ++i)
			{
				if (i > 0)
					smt << " ";
				smt << FormatSmtLibSortCached(sort_info, ufd.param_sorts[i]);
			}
			smt << ") " << FormatSmtLibSortCached(sort_info, ufd.result_sort) << ")\n";
		}
		for (std::size_t ci = 0; ci < order.size(); ++ci)
		{
			if (!has_free_occ[order[ci]])
				continue;
			const SmtVarDecl& decl = query.Vars()[order[ci]];
			const SmtSortKind sk =
				decl.sort < query.Sorts().size()
					? query.Sorts()[decl.sort].kind
					: (decl.is_bool ? SmtSortKind::Bool : SmtSortKind::Int);
			smt << "(declare-const v" << ci << " "
			    << (decl.sort < query.Sorts().size() ? FormatSmtLibSortCached(sort_info, decl.sort)
			                                         : (decl.is_bool ? "Bool" : "Int"))
			    << ")\n";
			if (sk == SmtSortKind::Int)
			{
				if (VarHasBoundedMin(decl))
					smt << "(assert (>= v" << ci << " " << FormatSmtLibInt(VarMinValue(decl))
					    << "))\n";
				if (VarHasBoundedMax(decl))
					smt << "(assert (<= v" << ci << " " << FormatSmtLibInt(VarMaxValue(decl))
					    << "))\n";
			}
		}
		for (const std::string& ps: premise_strs)
			smt << "(assert " << ps << ")\n";
		smt << "(assert (not " << goal_str << "))\n";
		smt << "(check-sat)\n";
		smt << "(get-model)\n";
		result.smtlib2 = smt.str();
		return result;
	}
}  // namespace Rhenium
