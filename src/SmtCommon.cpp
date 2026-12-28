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

		std::string FormatSmtLibSort(const SmtQuery& query, SmtSortId sid)
		{
			if (sid >= query.Sorts().size())
				return "Int";
			const SmtSort& s = query.Sorts()[sid];
			switch (s.kind)
			{
				case SmtSortKind::Bool: return "Bool";
				case SmtSortKind::Int: return "Int";
				case SmtSortKind::BitVec:
					return "(_ BitVec " + std::to_string(s.param0 ? s.param0 : 1u) + ")";
				case SmtSortKind::Array:
					return "(Array " + FormatSmtLibSort(query, s.param0) + " "
					     + FormatSmtLibSort(query, s.param1) + ")";
				case SmtSortKind::Uninterpreted:
					return "U" + std::to_string(s.param0);
			}
			return "Int";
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

		void EmitSmtExpr(
			const SmtQuery&                   query,
			SmtExprId                         id,
			const std::vector<std::uint32_t>& canon_idx,
			std::ostringstream&               out,
			CanonicalSmtVC&                   flags
		)
		{
			if (id >= query.Exprs().size())
			{
				out << "false";
				return;
			}
			const SmtExpr& e = query.Exprs()[id];
			switch (e.kind)
			{
				case SmtExprKind::Var:
					out << "v" << (e.var < canon_idx.size() ? canon_idx[e.var] : e.var);
					return;
				case SmtExprKind::IntConst:
					out << FormatSmtLibInt(e.int_value);
					return;
				case SmtExprKind::BoolConst:
					out << (e.bool_val ? "true" : "false");
					return;
				case SmtExprKind::BvConst:
					flags.uses_bv = true;
					out << FormatSmtLibBv(e.bit_width, e.bv_value);
					return;
				case SmtExprKind::Neg:
					out << "(- ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::Not:
					out << "(not ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::BvNeg:
					flags.uses_bv = true;
					out << "(bvneg ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::BvNot:
					flags.uses_bv = true;
					out << "(bvnot ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::BvExtract:
					flags.uses_bv = true;
					out << "((_ extract " << e.hi << " " << e.lo << ") ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::BvZExt:
					{
						flags.uses_bv = true;
						const std::uint32_t src_w = ExprBitWidth(query, e.a);
						const std::uint32_t ext   = e.bit_width > src_w ? (e.bit_width - src_w) : 0u;
						out << "((_ zero_extend " << ext << ") ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << ")";
						return;
					}
				case SmtExprKind::BvSExt:
					{
						flags.uses_bv = true;
						const std::uint32_t src_w = ExprBitWidth(query, e.a);
						const std::uint32_t ext   = e.bit_width > src_w ? (e.bit_width - src_w) : 0u;
						out << "((_ sign_extend " << ext << ") ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << ")";
						return;
					}
				case SmtExprKind::BvTrunc:
					{
						flags.uses_bv = true;
						const std::uint32_t hi = e.bit_width > 0 ? (e.bit_width - 1u) : 0u;
						out << "((_ extract " << hi << " 0) ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << ")";
						return;
					}
				case SmtExprKind::BvToUInt:
					flags.uses_bv = true;
					out << "(bv2nat ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::BvToSInt:
					{
						flags.uses_bv = true;
						const std::uint32_t w = ExprBitWidth(query, e.a);
						out << "(ite (bvslt ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << " " << FormatSmtLibBv(w, 0) << ") (- (bv2nat ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << ") ";
						if (w >= 128u)
							out << "340282366920938463463374607431768211456";
						else
							out << FormatSmtUInt128(SmtUInt128{1} << w);
						out << ") (bv2nat ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << "))";
						return;
					}
				case SmtExprKind::IntToBv:
					flags.uses_bv = true;
					out << "((_ int2bv " << (e.bit_width ? e.bit_width : 1u) << ") ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::Ite:
					out << "(ite ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.c, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::Ne:
					out << "(not (= ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, flags);
					out << "))";
					return;
				case SmtExprKind::UfApp:
					flags.uses_uf = true;
					if (e.args.empty())
						out << "uf" << e.uf_decl;
					else
					{
						out << "(uf" << e.uf_decl;
						for (SmtExprId arg: e.args)
						{
							out << " ";
							EmitSmtExpr(query, arg, canon_idx, out, flags);
						}
						out << ")";
					}
					return;
				case SmtExprKind::ArraySelect:
					flags.uses_array = true;
					out << "(select ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::ArrayStore:
					flags.uses_array = true;
					out << "(store ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, flags);
					out << " ";
					EmitSmtExpr(query, e.c, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::ArrayConst:
					flags.uses_array = true;
					out << "((as const " << FormatSmtLibSort(query, e.sort) << ") ";
					EmitSmtExpr(query, e.a, canon_idx, out, flags);
					out << ")";
					return;
				case SmtExprKind::ForallRange:
					{
						flags.uses_quant = true;
						const std::uint32_t bv =
							e.var < canon_idx.size() ? canon_idx[e.var] : e.var;
						out << "(forall ((v" << bv << " Int)) (=> (and (<= ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << " v" << bv << ") (< v" << bv << " ";
						EmitSmtExpr(query, e.b, canon_idx, out, flags);
						out << ")) ";
						EmitSmtExpr(query, e.c, canon_idx, out, flags);
						out << "))";
						return;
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
							out << "(bvult (bvadd ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ") ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ")";
						}
						else if (e.kind == SmtExprKind::BvUSubOvf)
						{
							out << "(bvult ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ")";
						}
						else if (e.kind == SmtExprKind::BvSAddOvf)
						{
							out << "(not (= ((_ sign_extend 1) (bvadd ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ")) (bvadd ((_ sign_extend 1) ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ") ((_ sign_extend 1) ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << "))))";
						}
						else if (e.kind == SmtExprKind::BvSSubOvf)
						{
							out << "(not (= ((_ sign_extend 1) (bvsub ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ")) (bvsub ((_ sign_extend 1) ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ") ((_ sign_extend 1) ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << "))))";
						}
						else if (e.kind == SmtExprKind::BvUMulOvf)
						{
							out << "(not (= ((_ zero_extend " << w << ") (bvmul ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ")) (bvmul ((_ zero_extend " << w << ") ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ") ((_ zero_extend " << w << ") ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << "))))";
						}
						else
						{
							out << "(not (= ((_ sign_extend " << w << ") (bvmul ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << " ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << ")) (bvmul ((_ sign_extend " << w << ") ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ") ((_ sign_extend " << w << ") ";
							EmitSmtExpr(query, e.b, canon_idx, out, flags);
							out << "))))";
						}
						return;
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
							out << "#b0";
							return;
						}
						if (e.kind == SmtExprKind::BvBswap)
						{
							if ((w & 7u) != 0u || w <= 8u)
							{
								EmitSmtExpr(query, e.a, canon_idx, out, flags);
								return;
							}
							const std::uint32_t nb = w / 8u;
							const std::string   v  = "_bs_" + std::to_string(id);
							out << "(let ((" << v << " ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ")) ";
							for (std::uint32_t b = 0; b + 1u < nb; ++b)
								out << "(concat ((_ extract " << (b * 8u + 7u) << " " << (b * 8u)
								    << ") " << v << ") ";
							out << "((_ extract " << (w - 1u) << " " << (w - 8u) << ") " << v
							    << ")";
							for (std::uint32_t b = 0; b + 1u < nb; ++b)
								out << ")";
							out << ")";
							return;
						}
						if (e.kind == SmtExprKind::BvPopcount)
						{
							if (w == 1u)
							{
								EmitSmtExpr(query, e.a, canon_idx, out, flags);
								return;
							}
							const std::string v = "_pc_" + std::to_string(id);
							out << "(let ((" << v << " ";
							EmitSmtExpr(query, e.a, canon_idx, out, flags);
							out << ")) ";
							for (std::uint32_t b = 0; b + 1u < w; ++b)
								out << "(bvadd ((_ zero_extend " << (w - 1u) << ") ((_ extract "
								    << b << " " << b << ") " << v << ")) ";
							out << "((_ zero_extend " << (w - 1u) << ") ((_ extract " << (w - 1u)
							    << " " << (w - 1u) << ") " << v << "))";
							for (std::uint32_t b = 0; b + 1u < w; ++b)
								out << ")";
							out << ")";
							return;
						}
						const bool        is_lz = (e.kind == SmtExprKind::BvCtlz);
						const std::string v =
							(is_lz ? "_lz_" : "_tz_") + std::to_string(id);
						out << "(let ((" << v << " ";
						EmitSmtExpr(query, e.a, canon_idx, out, flags);
						out << ")) ";
						for (std::uint32_t i = 0; i < w; ++i)
						{
							const std::uint32_t bit = is_lz ? (w - 1u - i) : i;
							out << "(ite (= ((_ extract " << bit << " " << bit << ") " << v
							    << ") #b1) " << FormatSmtLibBv(w, i) << " ";
						}
						out << FormatSmtLibBv(w, w);
						for (std::uint32_t i = 0; i < w; ++i)
							out << ")";
						out << ")";
						return;
					}
				default: break;
			}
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
					op = "tn_tdiv";
					if (e.b < query.Exprs().size()
					    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
						flags.uses_nia = true;
					break;
				case SmtExprKind::Mod:
					op = "tn_tmod";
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
			out << "(" << op << " ";
			EmitSmtExpr(query, e.a, canon_idx, out, flags);
			out << " ";
			EmitSmtExpr(query, e.b, canon_idx, out, flags);
			out << ")";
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
		if (sort < m_sorts.size())
		{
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
		}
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

		auto visit = [&](const auto& self, SmtExprId id) -> void
		{
			if (id >= n_exprs || seen_expr[id])
				return;
			seen_expr[id]    = true;
			const SmtExpr& e = query.Exprs()[id];
			if ((e.kind == SmtExprKind::Var || e.kind == SmtExprKind::ForallRange)
			    && e.var < n_vars && !seen_var[e.var])
			{
				seen_var[e.var] = true;
				order.push_back(e.var);
			}
			if (e.a != kInvalidSmtExpr)
				self(self, e.a);
			if (e.b != kInvalidSmtExpr)
				self(self, e.b);
			if (e.c != kInvalidSmtExpr)
				self(self, e.c);
			for (SmtExprId arg: e.args)
				self(self, arg);
		};
		visit(visit, query.Goal());
		for (SmtExprId p: query.Premises())
			visit(visit, p);
		for (SmtVarId v = 0; v < n_vars; ++v)
			if (!seen_var[v])
				order.push_back(v);
		return order;
	}

	CanonicalSmtVC CanonicalizeSmtQuery(const SmtQuery& query, std::uint64_t rlimit)
	{
		CanonicalSmtVC            result;
		const std::size_t         n_vars = query.Vars().size();
		const std::vector<SmtVarId> order = CanonicalSmtVarOrder(query);
		std::vector<std::uint32_t> canon_idx(n_vars, kInvalidSmtVar);
		for (std::size_t ci = 0; ci < order.size(); ++ci)
			canon_idx[order[ci]] = static_cast<std::uint32_t>(ci);

		// Build reachable topological node list so canonicalization and bound-variable discovery
		// run in O(N) on shared DAGs (never exponentially expanding shared sub-expressions) and
		// ignore unreachable dead quantifiers!
		const std::size_t          n_exprs = query.Exprs().size();
		std::vector<std::uint8_t>  rstate(n_exprs, 0u);
		std::vector<SmtExprId>     topo;
		topo.reserve(n_exprs);
		auto collect_topo = [&](const auto& self, SmtExprId id) -> void
		{
			if (id >= n_exprs || rstate[id] != 0u)
				return;
			rstate[id]       = 1u;
			const SmtExpr& e = query.Exprs()[id];
			if (e.a != kInvalidSmtExpr)
				self(self, e.a);
			if (e.b != kInvalidSmtExpr)
				self(self, e.b);
			if (e.c != kInvalidSmtExpr)
				self(self, e.c);
			for (SmtExprId arg: e.args)
				self(self, arg);
			rstate[id] = 2u;
			topo.push_back(id);
		};
		for (SmtExprId p: query.Premises())
			collect_topo(collect_topo, p);
		if (query.Goal() != kInvalidSmtExpr)
			collect_topo(collect_topo, query.Goal());

		// Track variables bound by REACHABLE ForallRange only.
		std::vector<bool> is_bound_var(n_vars, false);
		for (SmtExprId id: topo)
		{
			const SmtExpr& e = query.Exprs()[id];
			if (e.kind == SmtExprKind::ForallRange && e.var < n_vars)
				is_bound_var[e.var] = true;
		}

		// Compute O(N) structural DAG hashes per node and classify theory flags.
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
			auto add_child = [&](SmtExprId cid)
			{
				if (cid < n_exprs)
				{
					mix(node_hash[cid]);
					cost = std::min<std::uint64_t>(1000000ULL, cost + tree_cost[cid]);
				}
			};
			if (e.a != kInvalidSmtExpr) add_child(e.a);
			if (e.b != kInvalidSmtExpr) add_child(e.b);
			if (e.c != kInvalidSmtExpr) add_child(e.c);
			for (SmtExprId arg: e.args) add_child(arg);
			node_hash[id] = h;
			tree_cost[id] = cost;

			// Classify logic flags directly from reachable DAG nodes.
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
				default:
					if (e.kind >= SmtExprKind::BvConst && e.kind <= SmtExprKind::IntToBv)
						result.uses_bv = true;
					break;
			}
		}

		// Check variable sorts for logic flags.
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
			result.uses_uf = true;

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

		// O(N) DAG-based canonical hash (invariant to premise order, immune to DAG blowup!).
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
				hash_body << FormatSmtLibSort(query, decl.sort);
			else
				hash_body << (decl.is_bool ? "B" : (decl.is_signed ? "I" : "U")) << decl.bit_width;
			hash_body << '\n';
		}
		for (const SmtUfDecl& ufd: query.UfDecls())
		{
			hash_body << "uf" << ufd.id << ":(";
			for (SmtSortId ps: ufd.param_sorts)
				hash_body << FormatSmtLibSort(query, ps) << ",";
			hash_body << ")->" << FormatSmtLibSort(query, ufd.result_sort) << '\n';
		}
		for (std::uint64_t ph: prem_hashes)
			hash_body << "P:" << ph << '\n';
		hash_body << "G:" << (query.Goal() < n_exprs ? node_hash[query.Goal()] : 0u) << '\n';
		result.hash = Fnv1a64(hash_body.str());

		// Skip exponential SMT-LIB2 string expansion if the DAG has huge shared tree expansion;
		// the binary RSMT wire backend never consumes `smtlib2` anyway.
		if (total_tree_cost >= 200000ULL)
			return result;

		// Render premises, sort & deduplicate for deterministic SMT-LIB2 export.
		std::vector<std::string> premise_strs;
		premise_strs.reserve(query.Premises().size());
		for (SmtExprId p: query.Premises())
		{
			std::ostringstream ps;
			EmitSmtExpr(query, p, canon_idx, ps, result);
			premise_strs.push_back(ps.str());
		}
		std::sort(premise_strs.begin(), premise_strs.end());
		premise_strs.erase(std::unique(premise_strs.begin(), premise_strs.end()), premise_strs.end());

		std::ostringstream goal_ss;
		EmitSmtExpr(query, query.Goal(), canon_idx, goal_ss, result);
		const std::string goal_str = goal_ss.str();

		std::ostringstream smt;
		smt << "(set-option :produce-models true)\n";
		if (rlimit > 0)
			smt << "(set-option :rlimit " << rlimit << ")\n";
		smt << "(set-logic " << logic << ")\n";
		bool uses_tdiv_tmod = (goal_str.find("tn_tdiv") != std::string::npos
		                       || goal_str.find("tn_tmod") != std::string::npos);
		for (const std::string& ps: premise_strs)
			if (ps.find("tn_tdiv") != std::string::npos || ps.find("tn_tmod") != std::string::npos)
				uses_tdiv_tmod = true;
		if (uses_tdiv_tmod)
		{
			smt << "(define-fun tn_tdiv ((a Int) (b Int)) Int "
			       "(ite (>= a 0) (ite (> b 0) (div a b) (- (div a (- b)))) "
			       "(ite (> b 0) (- (div (- a) b)) (div (- a) (- b)))))\n";
			smt << "(define-fun tn_tmod ((a Int) (b Int)) Int (- a (* (tn_tdiv a b) b)))\n";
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
				smt << FormatSmtLibSort(query, ufd.param_sorts[i]);
			}
			smt << ") " << FormatSmtLibSort(query, ufd.result_sort) << ")\n";
		}
		for (std::size_t ci = 0; ci < order.size(); ++ci)
		{
			if (is_bound_var[order[ci]])
				continue;
			const SmtVarDecl& decl = query.Vars()[order[ci]];
			const SmtSortKind sk =
				decl.sort < query.Sorts().size()
					? query.Sorts()[decl.sort].kind
					: (decl.is_bool ? SmtSortKind::Bool : SmtSortKind::Int);
			smt << "(declare-const v" << ci << " "
			    << (decl.sort < query.Sorts().size() ? FormatSmtLibSort(query, decl.sort)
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
