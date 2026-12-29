#include "SmtProofChecker.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint32_t kEmptySlot = 0xFFFFFFFFu;
		constexpr SmtInt128     kI128Max   = static_cast<SmtInt128>((~SmtUInt128{0}) >> 1);
		constexpr SmtInt128     kI128Min   = -kI128Max - 1;

		SmtUInt128 BvMask(std::uint32_t w)
		{
			if (w == 0u)
				return 0u;
			if (w >= 128u)
				return ~SmtUInt128{0};
			return (SmtUInt128{1} << w) - 1u;
		}

		bool VarHasBoundedMin(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return true;
			return decl.bit_width > 0u && decl.bit_width <= 127u;
		}

		bool VarHasBoundedMax(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return true;
			if (!decl.is_signed)
				return decl.bit_width > 0u && decl.bit_width <= 126u;
			return decl.bit_width > 0u && decl.bit_width <= 127u;
		}

		SmtInt128 VarMinValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool || !decl.is_signed)
				return 0;
			if (decl.bit_width == 0u || decl.bit_width > 127u)
				return kI128Min;
			return -(SmtInt128{1} << (decl.bit_width - 1u));
		}

		SmtInt128 VarMaxValue(const SmtVarDecl& decl)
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

		bool CheckedAdd128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if ((b > 0 && a > kI128Max - b) || (b < 0 && a < kI128Min - b))
				return false;
			out = a + b;
			return true;
		}

		bool CheckedSub128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if ((b < 0 && a > kI128Max + b) || (b > 0 && a < kI128Min + b))
				return false;
			out = a - b;
			return true;
		}

		bool CheckedNeg128(SmtInt128 a, SmtInt128& out)
		{
			if (a == kI128Min)
				return false;
			out = -a;
			return true;
		}

		bool CheckedMul128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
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

		SmtInt128 FloorDivPos128(SmtInt128 num, SmtInt128 den)
		{
			// den > 0
			SmtInt128 q = num / den;
			SmtInt128 r = num % den;
			if (r < 0)
				--q;
			return q;
		}

		SmtInt128 CeilDivPos128(SmtInt128 num, SmtInt128 den)
		{
			// den > 0
			SmtInt128 q = num / den;
			SmtInt128 r = num % den;
			if (r > 0)
				++q;
			return q;
		}

		SmtSortKind NodeSortKind(const SmtQuery& q, SmtExprId id)
		{
			const SmtSortId sid = q.ExprSort(id);
			if (sid < q.Sorts().size())
				return q.Sorts()[sid].kind;
			return SmtSortKind::Int;
		}

		std::uint32_t NodeBvWidth(const SmtQuery& q, SmtExprId id)
		{
			const SmtSortId sid = q.ExprSort(id);
			if (sid < q.Sorts().size() && q.Sorts()[sid].kind == SmtSortKind::BitVec)
				return q.Sorts()[sid].param0;
			return q.Exprs()[id].bit_width;
		}

		SmtSortKind VarSortKind(const SmtQuery& q, SmtVarId vid)
		{
			const SmtVarDecl& d = q.Vars()[vid];
			if (d.sort < q.Sorts().size())
				return q.Sorts()[d.sort].kind;
			return d.is_bool ? SmtSortKind::Bool : SmtSortKind::Int;
		}

		std::uint32_t VarBvWidth(const SmtQuery& q, SmtVarId vid)
		{
			const SmtVarDecl& d = q.Vars()[vid];
			if (d.sort < q.Sorts().size() && q.Sorts()[d.sort].kind == SmtSortKind::BitVec)
				return q.Sorts()[d.sort].param0;
			return d.bit_width;
		}

		bool CanonicalizeToWireQuery(
			const SmtQuery&        orig,
			std::uint64_t          vc_hash,
			SmtQuery&              out_canon,
			std::vector<SmtVarId>& out_vars,
			std::string&           err
		)
		{
			std::vector<std::uint8_t> bytes;
			std::vector<SmtVarId>     enc_vars;
			if (!EncodeSmtQueryWire(orig, vc_hash, bytes, enc_vars, err))
				return false;
			std::uint64_t decoded_hash = 0;
			if (!DecodeSmtQueryWire(bytes.data(), bytes.size(), out_canon, out_vars, decoded_hash, err))
				return false;
			return true;
		}

		// =====================================================================
		// Exact Arbitrary-Precision Integer for Wrap-Free IntViaBv Width Checks
		// =====================================================================

		struct CheckBigInt
		{
			static constexpr std::size_t kMaxLimbs = 16u;  // 512 bits
			bool                         neg       = false;
			std::vector<std::uint32_t>   limbs;

			void Norm()
			{
				while (!limbs.empty() && limbs.back() == 0u)
					limbs.pop_back();
				if (limbs.empty())
					neg = false;
			}
			bool IsZero() const { return limbs.empty(); }
			bool IsNeg() const { return neg && !limbs.empty(); }

			static CheckBigInt FromU128(SmtUInt128 u)
			{
				CheckBigInt r;
				while (u != 0u)
				{
					r.limbs.push_back(static_cast<std::uint32_t>(u & 0xFFFFFFFFu));
					u >>= 32u;
				}
				return r;
			}

			static CheckBigInt FromI128(SmtInt128 v)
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

			static int CmpAbs(const CheckBigInt& a, const CheckBigInt& b)
			{
				if (a.limbs.size() != b.limbs.size())
					return a.limbs.size() < b.limbs.size() ? -1 : 1;
				for (std::size_t i = a.limbs.size(); i > 0u; --i)
					if (a.limbs[i - 1u] != b.limbs[i - 1u])
						return a.limbs[i - 1u] < b.limbs[i - 1u] ? -1 : 1;
				return 0;
			}

			static int Cmp(const CheckBigInt& a, const CheckBigInt& b)
			{
				const bool an = a.IsNeg();
				const bool bn = b.IsNeg();
				if (an != bn)
					return an ? -1 : 1;
				const int c = CmpAbs(a, b);
				return an ? -c : c;
			}

			bool operator<(const CheckBigInt& o) const { return Cmp(*this, o) < 0; }
			bool operator<=(const CheckBigInt& o) const { return Cmp(*this, o) <= 0; }
			bool operator>(const CheckBigInt& o) const { return Cmp(*this, o) > 0; }
			bool operator>=(const CheckBigInt& o) const { return Cmp(*this, o) >= 0; }

			static CheckBigInt Neg(CheckBigInt a)
			{
				if (!a.limbs.empty())
					a.neg = !a.neg;
				return a;
			}

			static CheckBigInt Abs(CheckBigInt a)
			{
				a.neg = false;
				return a;
			}

			std::uint32_t BitLength() const
			{
				if (limbs.empty())
					return 0u;
				std::uint32_t top  = limbs.back();
				std::uint32_t bits = static_cast<std::uint32_t>((limbs.size() - 1u) * 32u);
				while (top != 0u)
				{
					++bits;
					top >>= 1u;
				}
				return bits;
			}

			static bool AddAbs(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out)
			{
				const std::size_t n = std::max(a.limbs.size(), b.limbs.size());
				out.limbs.assign(n, 0u);
				std::uint64_t carry = 0;
				for (std::size_t i = 0; i < n; ++i)
				{
					const std::uint64_t av = i < a.limbs.size() ? a.limbs[i] : 0u;
					const std::uint64_t bv = i < b.limbs.size() ? b.limbs[i] : 0u;
					const std::uint64_t s  = av + bv + carry;
					out.limbs[i]           = static_cast<std::uint32_t>(s & 0xFFFFFFFFu);
					carry                  = s >> 32u;
				}
				if (carry != 0u)
					out.limbs.push_back(static_cast<std::uint32_t>(carry));
				out.neg = false;
				out.Norm();
				return out.limbs.size() <= kMaxLimbs;
			}

			static void SubAbs(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out)
			{
				out.limbs.assign(a.limbs.size(), 0u);
				std::int64_t borrow = 0;
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					const std::int64_t av = a.limbs[i];
					const std::int64_t bv = i < b.limbs.size() ? b.limbs[i] : 0;
					std::int64_t       d  = av - bv - borrow;
					if (d < 0)
					{
						d += (std::int64_t{1} << 32);
						borrow = 1;
					}
					else
						borrow = 0;
					out.limbs[i] = static_cast<std::uint32_t>(d);
				}
				out.neg = false;
				out.Norm();
			}

			static bool Add(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out)
			{
				if (a.neg == b.neg)
				{
					if (!AddAbs(a, b, out))
						return false;
					out.neg = a.neg && !out.limbs.empty();
					return true;
				}
				const int c = CmpAbs(a, b);
				if (c == 0)
				{
					out = {};
					return true;
				}
				if (c > 0)
				{
					SubAbs(a, b, out);
					out.neg = a.neg && !out.limbs.empty();
				}
				else
				{
					SubAbs(b, a, out);
					out.neg = b.neg && !out.limbs.empty();
				}
				return true;
			}

			static bool Sub(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out)
			{
				return Add(a, Neg(b), out);
			}

			static bool Mul(const CheckBigInt& a, const CheckBigInt& b, CheckBigInt& out)
			{
				if (a.IsZero() || b.IsZero())
				{
					out = {};
					return true;
				}
				if (a.limbs.size() + b.limbs.size() > kMaxLimbs + 1u)
					return false;
				out.limbs.assign(a.limbs.size() + b.limbs.size(), 0u);
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					std::uint64_t carry = 0;
					for (std::size_t j = 0; j < b.limbs.size(); ++j)
					{
						const std::uint64_t prod =
							static_cast<std::uint64_t>(a.limbs[i]) * b.limbs[j]
							+ out.limbs[i + j] + carry;
						out.limbs[i + j] = static_cast<std::uint32_t>(prod & 0xFFFFFFFFu);
						carry            = prod >> 32u;
					}
					out.limbs[i + b.limbs.size()] += static_cast<std::uint32_t>(carry);
				}
				out.neg = (a.neg != b.neg);
				out.Norm();
				return out.limbs.size() <= kMaxLimbs;
			}

			bool ToI128(SmtInt128& out) const
			{
				if (limbs.size() > 4u)
					return false;
				SmtUInt128 mag = 0;
				for (std::size_t i = limbs.size(); i > 0u; --i)
					mag = (mag << 32u) | limbs[i - 1u];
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
		// =====================================================================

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

			const std::uint32_t n_vars = static_cast<std::uint32_t>(q.Vars().size());
			const std::uint32_t n_expr = static_cast<std::uint32_t>(q.Exprs().size());
			std::vector<std::uint32_t> node_lit(n_expr, 0u);
			std::uint32_t              next_var = 1u + n_vars;

			std::set<std::vector<std::uint32_t>> trusted_clauses;
			auto add_cl = [&](std::initializer_list<std::uint32_t> ls)
			{
				std::vector<std::uint32_t> v(ls);
				std::sort(v.begin(), v.end());
				trusted_clauses.insert(std::move(v));
			};

			// Unit clause var 0 = TRUE.
			add_cl({0u});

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
					add_cl({z ^ 1u, a});
					add_cl({z ^ 1u, b});
					add_cl({z, a ^ 1u, b ^ 1u});
				}
				else if (e.kind == SmtExprKind::Or)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					add_cl({z, a ^ 1u});
					add_cl({z, b ^ 1u});
					add_cl({z ^ 1u, a, b});
				}
				else if (e.kind == SmtExprKind::Implies)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a] ^ 1u;
					const std::uint32_t b = node_lit[e.b];
					add_cl({z, a ^ 1u});
					add_cl({z, b ^ 1u});
					add_cl({z ^ 1u, a, b});
				}
				else if (e.kind == SmtExprKind::Xor || e.kind == SmtExprKind::Ne)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					add_cl({z ^ 1u, a, b});
					add_cl({z ^ 1u, a ^ 1u, b ^ 1u});
					add_cl({z, a ^ 1u, b});
					add_cl({z, a, b ^ 1u});
				}
				else if (e.kind == SmtExprKind::Eq)
				{
					if (e.a >= ni || e.b >= ni)
						return false;
					const std::uint32_t a = node_lit[e.a];
					const std::uint32_t b = node_lit[e.b];
					add_cl({z ^ 1u, a ^ 1u, b});
					add_cl({z ^ 1u, a, b ^ 1u});
					add_cl({z, a, b});
					add_cl({z, a ^ 1u, b ^ 1u});
				}
				else if (e.kind == SmtExprKind::Ite)
				{
					if (e.a >= ni || e.b >= ni || e.c >= ni)
						return false;
					const std::uint32_t c = node_lit[e.a];
					const std::uint32_t t = node_lit[e.b];
					const std::uint32_t f = node_lit[e.c];
					add_cl({c ^ 1u, z ^ 1u, t});
					add_cl({c ^ 1u, z, t ^ 1u});
					add_cl({c, z ^ 1u, f});
					add_cl({c, z, f ^ 1u});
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
				add_cl({node_lit[p]});
			}
			add_cl({node_lit[q.Goal()] ^ 1u});

			if (rup_cert.num_vars < next_var)
			{
				error_out = "bool proof checker: RUP num_vars smaller than Tseitin encoding";
				return false;
			}
			for (const KernelRupClause& cl: rup_cert.initial_clauses)
			{
				if (cl.lits.empty())
				{
					error_out = "bool proof checker: RUP initial clause is empty";
					return false;
				}
				std::vector<std::uint32_t> sorted = cl.lits;
				std::sort(sorted.begin(), sorted.end());
				if (trusted_clauses.find(sorted) == trusted_clauses.end())
				{
					error_out = "bool proof checker: RUP contains untrusted initial clause not in query Tseitin CNF";
					return false;
				}
			}
			return VerifyRupCertificateBound(rup_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 2. Shared Structurally-Hashed Reference AIG + Bit-Blasting Verifier
		//    (Covers both BIND_BV_AIG and BIND_INT_VIA_BV!)
		// =====================================================================

		class RefAig
		{
		public:
			static constexpr std::uint32_t kFalse = 0u;
			static constexpr std::uint32_t kTrue  = 1u;

			RefAig() { m_nodes.push_back({kEmptySlot, kEmptySlot}); }

			std::uint32_t NewInput()
			{
				const std::uint32_t id = static_cast<std::uint32_t>(m_nodes.size());
				m_nodes.push_back({kEmptySlot, kEmptySlot});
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
				const std::uint64_t key =
					(static_cast<std::uint64_t>(a) << 32u) | static_cast<std::uint64_t>(b);
				if (auto it = m_hash.find(key); it != m_hash.end())
					return it->second << 1u;
				const std::uint32_t id = static_cast<std::uint32_t>(m_nodes.size());
				m_nodes.push_back({a, b});
				m_hash.emplace(key, id);
				return id << 1u;
			}

			std::uint32_t Or(std::uint32_t a, std::uint32_t b)
			{
				return And(a ^ 1u, b ^ 1u) ^ 1u;
			}

			std::uint32_t Xor(std::uint32_t a, std::uint32_t b)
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

			std::uint32_t Iff(std::uint32_t a, std::uint32_t b) { return Xor(a, b) ^ 1u; }

			std::uint32_t Ite(std::uint32_t c, std::uint32_t t, std::uint32_t e)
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

			void FullAdder(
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
			std::vector<std::pair<std::uint32_t, std::uint32_t>> m_nodes;
			std::unordered_map<std::uint64_t, std::uint32_t>     m_hash;
		};

		using RefBv = std::vector<std::uint32_t>;

		RefBv RefBvConst(std::uint32_t w, SmtUInt128 v)
		{
			RefBv r(w, RefAig::kFalse);
			for (std::uint32_t i = 0; i < w; ++i)
				r[i] = (((v >> i) & 1u) != 0u) ? RefAig::kTrue : RefAig::kFalse;
			return r;
		}

		RefBv RefBvAdd(
			RefAig&        aig,
			const RefBv&   a,
			const RefBv&   b,
			bool           invert_b,
			std::uint32_t  cin_init,
			std::uint32_t& out_cout,
			std::uint32_t& out_c_msb
		)
		{
			const std::uint32_t w = static_cast<std::uint32_t>(a.size());
			RefBv               dst(w, RefAig::kFalse);
			std::uint32_t       carry = cin_init;
			out_c_msb                 = cin_init;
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

		RefBv RefBvNeg(RefAig& aig, const RefBv& a)
		{
			const std::uint32_t w = static_cast<std::uint32_t>(a.size());
			RefBv               dst(w, RefAig::kFalse);
			std::uint32_t       carry = RefAig::kTrue;
			for (std::uint32_t i = 0; i < w; ++i)
			{
				std::uint32_t s = 0, c = 0;
				aig.FullAdder(a[i] ^ 1u, RefAig::kFalse, carry, s, c);
				dst[i] = s;
				carry  = c;
			}
			return dst;
		}

		std::uint32_t RefBvEq(RefAig& aig, const RefBv& a, const RefBv& b)
		{
			std::uint32_t eq = RefAig::kTrue;
			for (std::size_t i = 0; i < a.size(); ++i)
				eq = aig.And(eq, aig.Iff(a[i], b[i]));
			return eq;
		}

		std::uint32_t RefBvLt(RefAig& aig, const RefBv& a, const RefBv& b, bool is_signed)
		{
			const std::size_t w      = a.size();
			std::uint32_t     borrow = RefAig::kFalse;
			for (std::size_t i = 0; i < w; ++i)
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

		RefBv RefBvMul(RefAig& aig, const RefBv& a, const RefBv& b)
		{
			const std::size_t w = a.size();
			RefBv             dst(w, RefAig::kFalse);
			for (std::size_t i = 0; i < w; ++i)
			{
				if (b[i] == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::size_t j = 0; j < w - i; ++j)
				{
					const std::size_t   pos = i + j;
					const std::uint32_t pp  = aig.And(a[j], b[i]);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(dst[pos], pp, carry, s, c);
					dst[pos] = s;
					carry    = c;
				}
			}
			return dst;
		}

		RefBv RefBvMulWithOvf(RefAig& aig, const RefBv& a, const RefBv& b, std::uint32_t& out_ovf)
		{
			const std::size_t w = a.size();
			RefBv             dst(w, RefAig::kFalse);
			out_ovf = RefAig::kFalse;
			for (std::size_t i = 0; i < w; ++i)
			{
				if (b[i] == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::size_t j = 0; j < w - i; ++j)
				{
					const std::size_t   pos = i + j;
					const std::uint32_t pp  = aig.And(a[j], b[i]);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(dst[pos], pp, carry, s, c);
					dst[pos] = s;
					carry    = c;
				}
				out_ovf = aig.Or(out_ovf, carry);
				for (std::size_t j = w - i; j < w; ++j)
					out_ovf = aig.Or(out_ovf, aig.And(a[j], b[i]));
			}
			return dst;
		}

		std::uint32_t RefBvMulOvfFull(
			RefAig&      aig,
			const RefBv& a,
			const RefBv& b,
			bool         is_signed
		)
		{
			const std::size_t          w  = a.size();
			const std::size_t          w2 = w * 2u;
			std::vector<std::uint32_t> acc(w2, RefAig::kFalse);
			const std::uint32_t        sa = a[w - 1u];
			const std::uint32_t        sb = b[w - 1u];
			for (std::size_t i = 0; i < w2; ++i)
			{
				const std::uint32_t bi = i < w ? b[i] : (is_signed ? sb : RefAig::kFalse);
				if (bi == RefAig::kFalse)
					continue;
				std::uint32_t carry = RefAig::kFalse;
				for (std::size_t j = 0; j < w2 - i; ++j)
				{
					const std::uint32_t aj  = j < w ? a[j] : (is_signed ? sa : RefAig::kFalse);
					const std::size_t   pos = i + j;
					const std::uint32_t pp  = aig.And(aj, bi);
					std::uint32_t       s = 0, c = 0;
					aig.FullAdder(acc[pos], pp, carry, s, c);
					acc[pos] = s;
					carry    = c;
				}
			}
			const std::uint32_t expected_hi = is_signed ? acc[w - 1u] : RefAig::kFalse;
			std::uint32_t       ovf         = RefAig::kFalse;
			for (std::size_t k = w; k < w2; ++k)
				ovf = aig.Or(ovf, aig.Xor(acc[k], expected_hi));
			return ovf;
		}

		RefBv RefBvShift(RefAig& aig, const RefBv& a, const RefBv& amt, std::uint32_t mode)
		{
			const std::uint32_t w     = static_cast<std::uint32_t>(a.size());
			const std::uint32_t amt_w = static_cast<std::uint32_t>(amt.size());
			const std::uint32_t fill  = (mode == 2u) ? a[w - 1u] : RefAig::kFalse;
			RefBv               cur   = a;
			for (std::uint32_t k = 0; k < 7u; ++k)
			{
				const std::uint32_t step = 1u << k;
				if (step >= w || k >= amt_w)
					break;
				const std::uint32_t sel = amt[k];
				if (sel == RefAig::kFalse)
					continue;
				RefBv nxt(w, fill);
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
				cur = std::move(nxt);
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
			RefBv dst(w, fill);
			for (std::uint32_t i = 0; i < w; ++i)
				dst[i] = aig.Ite(ge_w, fill, cur[i]);
			return dst;
		}

		RefBv RefBvBitmanip(RefAig& aig, SmtExprKind op, const RefBv& a)
		{
			const std::uint32_t w = static_cast<std::uint32_t>(a.size());
			RefBv               dst(w, RefAig::kFalse);
			if (op == SmtExprKind::BvBswap)
			{
				if ((w & 7u) != 0u)
					return a;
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
		// - Rejects any empty clause or out-of-range literal.
		// - Verifies EVERY non-unit clause belongs to an acyclic, unique 3-clause Tseitin
		//   AND gate `z <=> (a & b)` (`(!z v a), (!z v b), (z v !a v !b)`).
		// - Maps every SAT variable into `ref_aig` and outputs all solver unit roots (in `ref_aig`).
		struct ParsedSolverAig
		{
			std::vector<bool>          is_gate;
			std::vector<std::uint32_t> sat_to_ref;  // indexed by SAT var 1..num_vars-1
			std::vector<std::uint32_t> unit_roots;  // mapped into RefAig literals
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
			struct GateDef
			{
				bool          has = false;
				std::uint32_t a   = 0;
				std::uint32_t b   = 0;
			};
			std::vector<GateDef>       gates(n);
			std::vector<std::uint32_t> raw_units;

			const auto& cls = rup_cert.initial_clauses;
			std::size_t i   = 0;
			// Group non-unit clauses: first accept consecutive Tseitin triples emitted by `aig_lower_to_cnf`,
			// and collect any non-consecutive non-unit clauses into a map for order-independent matching.
			std::vector<std::pair<std::uint32_t, std::uint32_t>>                   bin_clauses;
			std::vector<std::array<std::uint32_t, 3>>                              tri_clauses;

			for (const KernelRupClause& c: cls)
			{
				if (c.lits.empty() || c.lits.size() > 3u)
				{
					error_out = "AIG proof checker: initial clause has invalid length (must be 1..3)";
					return false;
				}
				for (std::uint32_t lit: c.lits)
				{
					if ((lit >> 1u) >= n)
					{
						error_out = "AIG proof checker: initial clause literal out of num_vars range";
						return false;
					}
				}
				if (c.lits.size() == 1u)
				{
					raw_units.push_back(c.lits[0]);
				}
				else if (c.lits.size() == 2u)
				{
					bin_clauses.emplace_back(c.lits[0], c.lits[1]);
				}
				else
				{
					tri_clauses.push_back({c.lits[0], c.lits[1], c.lits[2]});
				}
			}

			// Every 3-literal clause MUST be `{2z, a^1, b^1}` matching two 2-literal clauses
			// `{2z+1, a}` and `{2z+1, b}`!
			if (bin_clauses.size() != tri_clauses.size() * 2u)
			{
				error_out = "AIG proof checker: non-unit initial clauses do not partition cleanly into Tseitin AND gates";
				return false;
			}
			std::map<std::pair<std::uint32_t, std::uint32_t>, std::uint32_t> bin_multiset;
			for (const auto& [l0, l1]: bin_clauses)
			{
				const std::pair<std::uint32_t, std::uint32_t> key =
					l0 <= l1 ? std::make_pair(l0, l1) : std::make_pair(l1, l0);
				++bin_multiset[key];
			}
			auto consume_bin = [&](std::uint32_t x, std::uint32_t y) -> bool
			{
				const std::pair<std::uint32_t, std::uint32_t> key =
					x <= y ? std::make_pair(x, y) : std::make_pair(y, x);
				auto it = bin_multiset.find(key);
				if (it == bin_multiset.end() || it->second == 0u)
					return false;
				--it->second;
				return true;
			};

			for (const auto& tri: tri_clauses)
			{
				bool matched = false;
				for (int zi = 0; zi < 3; ++zi)
				{
					const std::uint32_t zlit = tri[zi];
					if ((zlit & 1u) != 0u)
						continue;  // z must appear positive in (z v !a v !b)
					const std::uint32_t z = zlit >> 1u;
					if (z == 0u || gates[z].has)
						continue;
					const std::uint32_t a = tri[(zi + 1) % 3] ^ 1u;
					const std::uint32_t b = tri[(zi + 2) % 3] ^ 1u;
					// Check that both (!z v a) and (!z v b) exist in bin_multiset!
					const std::uint32_t nz = zlit ^ 1u;
					if (consume_bin(nz, a))
					{
						if (consume_bin(nz, b))
						{
							gates[z] = {true, a, b};
							matched  = true;
							break;
						}
						// Roll back first consumption
						const auto key = nz <= a ? std::make_pair(nz, a) : std::make_pair(a, nz);
						++bin_multiset[key];
					}
				}
				if (!matched)
				{
					error_out = "AIG proof checker: ternary clause is not a valid unique Tseitin AND gate";
					return false;
				}
			}
			for (const auto& [k, cnt]: bin_multiset)
			{
				(void)k;
				if (cnt != 0u)
				{
					error_out = "AIG proof checker: leftover binary clause outside Tseitin AND gates";
					return false;
				}
			}

			// Verify gate graph is strictly acyclic and build `sat_to_ref` in topological order.
			out.is_gate.assign(n, false);
			out.sat_to_ref.assign(n, kEmptySlot);
			for (std::uint32_t v = 1u; v < n; ++v)
			{
				out.is_gate[v] = gates[v].has;
				if (!gates[v].has)
					out.sat_to_ref[v] = ref_aig.NewInput();
			}

			// Iterative 3-color DFS over ALL Tseitin AND gates (bounded heap stack, never
			// overflows call stack even on 524,288-variable valid gate chains).
			std::vector<std::uint8_t> color(n, 0u);  // 0=unvisited, 1=visiting, 2=done
			struct GateFrame
			{
				std::uint32_t v;
				std::uint8_t  stage;
			};
			std::vector<GateFrame> stk;
			for (std::uint32_t root_v = 1u; root_v < n; ++root_v)
			{
				if (!gates[root_v].has || color[root_v] != 0u)
					continue;
				stk.clear();
				stk.push_back({root_v, 0u});
				while (!stk.empty())
				{
					GateFrame& fr = stk.back();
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
						color[sv] = 1u;
						fr.stage  = 1u;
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
						if (va != 0u && gates[va].has)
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
						auto resolve_lit = [&](std::uint32_t slit) -> std::uint32_t
						{
							const std::uint32_t lv  = slit >> 1u;
							const std::uint32_t pol = slit & 1u;
							if (lv == 0u)
								return (pol == 0u) ? RefAig::kTrue : RefAig::kFalse;
							return out.sat_to_ref[lv] ^ pol;
						};
						out.sat_to_ref[sv] =
							ref_aig.And(resolve_lit(gates[sv].a), resolve_lit(gates[sv].b));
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
					continue;  // Constant TRUE assertion `{0}` is always valid!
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
			(void)i;
			return true;
		}

		void BuildRefUdivAxioms(
			RefAig&                            aig,
			const RefBv&                       a,
			const RefBv&                       b,
			const RefBv&                       q,
			const RefBv&                       r,
			std::unordered_set<std::uint32_t>& trusted_roots
		)
		{
			const std::size_t w    = a.size();
			std::uint32_t     b_nz = RefAig::kFalse;
			for (std::size_t i = 0; i < w; ++i)
				b_nz = aig.Or(b_nz, b[i]);
			const std::uint32_t b_zero = b_nz ^ 1u;

			std::uint32_t q_ones = RefAig::kTrue;
			for (std::size_t i = 0; i < w; ++i)
				q_ones = aig.And(q_ones, q[i]);
			const std::uint32_t r_eq_a  = RefBvEq(aig, r, a);
			const std::uint32_t ax_zero = aig.Or(b_nz, aig.And(q_ones, r_eq_a));
			const std::uint32_t ax_rem  = aig.Or(b_zero, RefBvLt(aig, r, b, false));

			std::uint32_t       mul_ovf = RefAig::kFalse;
			const RefBv         prod    = RefBvMulWithOvf(aig, q, b, mul_ovf);
			std::uint32_t       cout = 0, cmsb = 0;
			const RefBv         sum    = RefBvAdd(aig, prod, r, false, RefAig::kFalse, cout, cmsb);
			const std::uint32_t no_ovf = aig.And(mul_ovf ^ 1u, cout ^ 1u);
			const std::uint32_t ax_mul = aig.Or(b_zero, aig.And(no_ovf, RefBvEq(aig, sum, a)));

			trusted_roots.insert(ax_zero);
			trusted_roots.insert(ax_rem);
			trusted_roots.insert(ax_mul);
		}

		bool BuildRefUdivOrSdiv(
			RefAig&                            aig,
			std::uint32_t                      ni,
			bool                               is_signed,
			const RefBv&                       a,
			const RefBv&                       b,
			const std::unordered_map<std::uint32_t, const SmtBvDivAuxBinding*>& div_by_node,
			const std::vector<std::uint32_t>&  sat_to_ref,
			std::unordered_set<std::uint32_t>& trusted_roots,
			RefBv&                             quot_out,
			RefBv&                             rem_out,
			std::string&                       error_out
		)
		{
			const std::uint32_t w = static_cast<std::uint32_t>(a.size());
			auto make_aux_bv = [&](const std::vector<std::uint32_t>& svs) -> RefBv
			{
				RefBv v(w, RefAig::kFalse);
				for (std::uint32_t i = 0; i < w; ++i)
					v[i] = (svs[i] == kEmptySlot) ? aig.NewInput() : sat_to_ref[svs[i]];
				return v;
			};

			auto do_udiv = [&](const RefBv& ua, const RefBv& ub, RefBv& uq, RefBv& ur) -> bool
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
				const auto dit = div_by_node.find(ni);
				if (dit == div_by_node.end() || dit->second->width != w
				    || dit->second->is_signed != is_signed)
				{
					error_out = "BV proof checker: missing or mismatched div aux binding for node "
					          + std::to_string(ni);
					return false;
				}
				uq = make_aux_bv(dit->second->uq_sat_vars);
				ur = make_aux_bv(dit->second->ur_sat_vars);
				BuildRefUdivAxioms(aig, ua, ub, uq, ur, trusted_roots);
				return true;
			};

			if (!is_signed)
				return do_udiv(a, b, quot_out, rem_out);

			const std::uint32_t sa    = a[w - 1u];
			const std::uint32_t sb    = b[w - 1u];
			const RefBv         neg_a = RefBvNeg(aig, a);
			const RefBv         neg_b = RefBvNeg(aig, b);
			RefBv               abs_a(w), abs_b(w);
			for (std::uint32_t i = 0; i < w; ++i)
			{
				abs_a[i] = aig.Ite(sa, neg_a[i], a[i]);
				abs_b[i] = aig.Ite(sb, neg_b[i], b[i]);
			}
			RefBv uq, ur;
			if (!do_udiv(abs_a, abs_b, uq, ur))
				return false;
			const std::uint32_t neg_q = aig.Xor(sa, sb);
			const RefBv         nq    = RefBvNeg(aig, uq);
			const RefBv         nr    = RefBvNeg(aig, ur);
			quot_out.resize(w);
			rem_out.resize(w);
			for (std::uint32_t i = 0; i < w; ++i)
			{
				quot_out[i] = aig.Ite(neg_q, nq[i], uq[i]);
				rem_out[i]  = aig.Ite(sa, nr[i], ur[i]);
			}
			std::uint32_t b_nz = RefAig::kFalse;
			for (std::uint32_t i = 0; i < w; ++i)
				b_nz = aig.Or(b_nz, b[i]);
			const RefBv         sprod = RefBvMul(aig, quot_out, b);
			std::uint32_t       co = 0, cm = 0;
			const RefBv         ssum = RefBvAdd(aig, sprod, rem_out, false, RefAig::kFalse, co, cm);
			const std::uint32_t ax_s = aig.Or(b_nz ^ 1u, RefBvEq(aig, ssum, a));
			trusted_roots.insert(ax_s);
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

			RefAig          aig;
			ParsedSolverAig parsed;
			if (!ParseAndVerifySolverAigCnf(rup_cert, aig, parsed, error_out))
				return false;

			const std::uint32_t n_sat = rup_cert.num_vars;
			std::vector<bool>   seen_input(n_sat, false);

			auto claim_input = [&](std::uint32_t sv, std::uint32_t& out_ref) -> bool
			{
				if (sv == kEmptySlot)
				{
					out_ref = aig.NewInput();
					return true;
				}
				if (sv == 0u || sv >= n_sat || parsed.is_gate[sv] || seen_input[sv])
				{
					error_out = "BV proof checker: invalid, gate-constrained, or aliased input SAT variable";
					return false;
				}
				seen_input[sv] = true;
				out_ref        = parsed.sat_to_ref[sv];
				return true;
			};

			std::vector<RefBv> var_bvs(q.Vars().size());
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
				var_bvs[vi].resize(w);
				for (std::uint32_t b = 0; b < w; ++b)
					if (!claim_input(binding.var_sat_vars[vi][b], var_bvs[vi][b]))
						return false;
			}

			// Validate and index all fresh division auxiliary SAT inputs.
			std::unordered_map<std::uint32_t, const SmtBvDivAuxBinding*> div_by_node;
			for (const SmtBvDivAuxBinding& db: binding.div_aux)
			{
				if (db.node_id >= q.Exprs().size() || db.width == 0u || db.width > 128u
				    || db.uq_sat_vars.size() != db.width || db.ur_sat_vars.size() != db.width
				    || div_by_node.count(db.node_id) != 0u)
				{
					error_out = "BV proof checker: invalid or duplicate div aux binding";
					return false;
				}
				const SmtExprKind k = q.Exprs()[db.node_id].kind;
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

			// Independently bit-blast every DAG node in topological order into the SAME `RefAig`.
			const std::size_t                 n_expr = q.Exprs().size();
			std::vector<RefBv>                node_bv(n_expr);
			std::vector<std::uint32_t>        node_bool(n_expr, RefAig::kFalse);
			std::unordered_set<std::uint32_t> trusted_roots;

			struct RefDivCache
			{
				bool  is_signed = false;
				RefBv a;
				RefBv b;
				RefBv q;
				RefBv r;
			};
			std::vector<RefDivCache> div_cache;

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
					node_bv[ni] = RefBvConst(w, e.bv_value & BvMask(w));
					continue;
				}
				if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= q.Vars().size())
						return false;
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = var_bvs[e.var][0];
					else
						node_bv[ni] = var_bvs[e.var];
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
					    && (ask != SmtSortKind::BitVec || node_bv[e.a].empty()
					        || node_bv[e.a].size() != node_bv[e.b].size()))
						return false;
					const std::uint32_t eq =
						(ask == SmtSortKind::Bool)
							? aig.Iff(node_bool[e.a], node_bool[e.b])
							: RefBvEq(aig, node_bv[e.a], node_bv[e.b]);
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
						const std::size_t w = node_bv[e.b].size();
						if (w == 0u || w != node_bv[e.c].size())
							return false;
						node_bv[ni].resize(w);
						for (std::size_t i = 0; i < w; ++i)
							node_bv[ni][i] = aig.Ite(cond, node_bv[e.b][i], node_bv[e.c][i]);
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
					const RefBv&        a = node_bv[e.a];
					const std::uint32_t w = NodeBvWidth(q, ni);
					if (w == 0u || w > 128u || a.empty())
						return false;
					if (e.kind == SmtExprKind::BvNot)
					{
						if (a.size() != w)
							return false;
						node_bv[ni].resize(w);
						for (std::uint32_t i = 0; i < w; ++i)
							node_bv[ni][i] = a[i] ^ 1u;
					}
					else if (e.kind == SmtExprKind::BvNeg)
					{
						if (a.size() != w)
							return false;
						node_bv[ni] = RefBvNeg(aig, a);
					}
					else if (e.kind == SmtExprKind::BvZExt || e.kind == SmtExprKind::BvTrunc)
					{
						if ((e.kind == SmtExprKind::BvZExt && w < a.size())
						    || (e.kind == SmtExprKind::BvTrunc && w > a.size()))
							return false;
						node_bv[ni].resize(w);
						for (std::uint32_t i = 0; i < w; ++i)
							node_bv[ni][i] = i < a.size() ? a[i] : RefAig::kFalse;
					}
					else if (e.kind == SmtExprKind::BvSExt)
					{
						if (w < a.size())
							return false;
						const std::uint32_t sgn = a.back();
						node_bv[ni].resize(w);
						for (std::uint32_t i = 0; i < w; ++i)
							node_bv[ni][i] = i < a.size() ? a[i] : sgn;
					}
					else if (e.kind == SmtExprKind::BvExtract)
					{
						if (e.lo > e.hi || e.hi >= a.size() || (e.hi - e.lo + 1u) != w)
							return false;
						node_bv[ni].resize(w);
						for (std::uint32_t i = 0; i < w; ++i)
							node_bv[ni][i] = a[e.lo + i];
					}
					else
					{
						if (a.size() != w)
							return false;
						node_bv[ni] = RefBvBitmanip(aig, e.kind, a);
					}
					continue;
				}
				// Binary BV ops & predicates
				if (e.a >= ni || e.b >= ni || NodeSortKind(q, e.a) != SmtSortKind::BitVec
				    || NodeSortKind(q, e.b) != SmtSortKind::BitVec)
					return false;
				const RefBv& a = node_bv[e.a];
				const RefBv& b = node_bv[e.b];
				if (a.empty() || b.empty())
					return false;
				if (e.kind != SmtExprKind::BvConcat && a.size() != b.size())
					return false;
				if (sk == SmtSortKind::Bool)
				{
					if (e.kind == SmtExprKind::BvULt || e.kind == SmtExprKind::BvUSubOvf)
						node_bool[ni] = RefBvLt(aig, a, b, false);
					else if (e.kind == SmtExprKind::BvULe)
						node_bool[ni] = RefBvLt(aig, b, a, false) ^ 1u;
					else if (e.kind == SmtExprKind::BvSLt)
						node_bool[ni] = RefBvLt(aig, a, b, true);
					else if (e.kind == SmtExprKind::BvSLe)
						node_bool[ni] = RefBvLt(aig, b, a, true) ^ 1u;
					else if (e.kind == SmtExprKind::BvUAddOvf || e.kind == SmtExprKind::BvSAddOvf
					         || e.kind == SmtExprKind::BvSSubOvf)
					{
						const bool    is_sub = (e.kind == SmtExprKind::BvSSubOvf);
						std::uint32_t cout = 0, cmsb = 0;
						(void)RefBvAdd(
							aig, a, b, is_sub, is_sub ? RefAig::kTrue : RefAig::kFalse, cout, cmsb
						);
						node_bool[ni] = (e.kind == SmtExprKind::BvUAddOvf)
						                  ? cout
						                  : aig.Xor(cout, cmsb);
					}
					else if (e.kind == SmtExprKind::BvUMulOvf)
						node_bool[ni] = RefBvMulOvfFull(aig, a, b, false);
					else if (e.kind == SmtExprKind::BvSMulOvf)
						node_bool[ni] = RefBvMulOvfFull(aig, a, b, true);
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
				if (e.kind != SmtExprKind::BvConcat && a.size() != w)
					return false;
				if (e.kind == SmtExprKind::BvConcat && a.size() + b.size() != w)
					return false;
				if (e.kind == SmtExprKind::BvAnd || e.kind == SmtExprKind::BvOr
				    || e.kind == SmtExprKind::BvXor)
				{
					node_bv[ni].resize(w);
					for (std::uint32_t i = 0; i < w; ++i)
					{
						if (e.kind == SmtExprKind::BvAnd)
							node_bv[ni][i] = aig.And(a[i], b[i]);
						else if (e.kind == SmtExprKind::BvOr)
							node_bv[ni][i] = aig.Or(a[i], b[i]);
						else
							node_bv[ni][i] = aig.Xor(a[i], b[i]);
					}
				}
				else if (e.kind == SmtExprKind::BvAdd || e.kind == SmtExprKind::BvSub)
				{
					const bool    is_sub = (e.kind == SmtExprKind::BvSub);
					std::uint32_t co = 0, cm = 0;
					node_bv[ni] = RefBvAdd(
						aig, a, b, is_sub, is_sub ? RefAig::kTrue : RefAig::kFalse, co, cm
					);
				}
				else if (e.kind == SmtExprKind::BvMul)
					node_bv[ni] = RefBvMul(aig, a, b);
				else if (e.kind == SmtExprKind::BvUDiv || e.kind == SmtExprKind::BvURem
				         || e.kind == SmtExprKind::BvSDiv || e.kind == SmtExprKind::BvSRem)
				{
					const bool is_sgn =
						(e.kind == SmtExprKind::BvSDiv || e.kind == SmtExprKind::BvSRem);
					const bool want_r =
						(e.kind == SmtExprKind::BvURem || e.kind == SmtExprKind::BvSRem);
					bool found = false;
					for (const RefDivCache& dc: div_cache)
					{
						if (dc.is_signed == is_sgn && dc.a == a && dc.b == b)
						{
							node_bv[ni] = want_r ? dc.r : dc.q;
							found       = true;
							break;
						}
					}
					if (!found)
					{
						RefBv qv, rv;
						if (!BuildRefUdivOrSdiv(
								aig, ni, is_sgn, a, b, div_by_node, parsed.sat_to_ref,
								trusted_roots, qv, rv, error_out
							))
							return false;
						div_cache.push_back({is_sgn, a, b, qv, rv});
						node_bv[ni] = want_r ? std::move(rv) : std::move(qv);
					}
				}
				else if (e.kind == SmtExprKind::BvShl)
					node_bv[ni] = RefBvShift(aig, a, b, 0u);
				else if (e.kind == SmtExprKind::BvLShr)
					node_bv[ni] = RefBvShift(aig, a, b, 1u);
				else if (e.kind == SmtExprKind::BvAShr)
					node_bv[ni] = RefBvShift(aig, a, b, 2u);
				else if (e.kind == SmtExprKind::BvConcat)
				{
					node_bv[ni].resize(w);
					for (std::uint32_t i = 0; i < w; ++i)
						node_bv[ni][i] = (i < b.size()) ? b[i] : a[i - b.size()];
				}
				else
				{
					error_out = "BV proof checker: unsupported BV binary opcode";
					return false;
				}
			}

			for (SmtExprId p: q.Premises())
			{
				if (p >= q.Exprs().size() || NodeSortKind(q, p) != SmtSortKind::Bool)
					return false;
				trusted_roots.insert(node_bool[p]);
			}
			if (q.Goal() >= q.Exprs().size() || NodeSortKind(q, q.Goal()) != SmtSortKind::Bool)
				return false;
			trusted_roots.insert(node_bool[q.Goal()] ^ 1u);

			for (std::uint32_t ur: parsed.unit_roots)
			{
				if (ur == RefAig::kTrue)
					continue;
				if (trusted_roots.find(ur) == trusted_roots.end())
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
		void ExtractSoundTopLevelIntBounds(const SmtQuery& q, std::vector<IntVarBound>& bounds)
		{
			bounds.assign(q.Vars().size(), IntVarBound{});
			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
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

			// Try to evaluate `eid` as `coeff * var + const` (single variable or pure constant).
			struct SimpleLin
			{
				bool          ok    = false;
				bool          has_v = false;
				std::uint32_t var   = 0;
				SmtInt128     coeff = 0;
				SmtInt128     cnst  = 0;
			};
			std::unordered_map<SmtExprId, SimpleLin> lin_memo;
			std::uint32_t                            lin_budget = 65536u;
			auto parse_lin_raw = [&](const auto& self, SmtExprId eid, unsigned depth) -> SimpleLin
			{
				SimpleLin r;
				if (depth == 0u || lin_budget == 0u || eid >= q.Exprs().size())
					return r;
				if (auto mit = lin_memo.find(eid); mit != lin_memo.end())
					return mit->second;
				--lin_budget;
				const SmtExpr& e = q.Exprs()[eid];
				if (e.kind == SmtExprKind::IntConst)
				{
					r.ok   = true;
					r.cnst = e.int_value;
					return r;
				}
				if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= q.Vars().size() || VarSortKind(q, e.var) != SmtSortKind::Int)
						return r;
					r.ok    = true;
					r.has_v = true;
					r.var   = e.var;
					r.coeff = 1;
					return r;
				}
				if (e.kind == SmtExprKind::Neg)
				{
					SimpleLin a = self(self, e.a, depth - 1u);
					if (!a.ok || !CheckedNeg128(a.coeff, a.coeff) || !CheckedNeg128(a.cnst, a.cnst))
						return r;
					return a;
				}
				if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					SimpleLin a = self(self, e.a, depth - 1u);
					SimpleLin b = self(self, e.b, depth - 1u);
					if (!a.ok || !b.ok)
						return r;
					if (e.kind == SmtExprKind::Sub)
					{
						if (!CheckedNeg128(b.coeff, b.coeff) || !CheckedNeg128(b.cnst, b.cnst))
							return r;
					}
					if (a.has_v && b.has_v && a.var != b.var)
						return r;
					SmtInt128 nc = 0, nco = 0;
					if (!CheckedAdd128(a.cnst, b.cnst, nc))
						return r;
					if (a.has_v && b.has_v)
					{
						if (!CheckedAdd128(a.coeff, b.coeff, nco))
							return r;
						r.has_v = (nco != 0);
						r.var   = a.var;
						r.coeff = nco;
					}
					else if (a.has_v)
					{
						r.has_v = true;
						r.var   = a.var;
						r.coeff = a.coeff;
					}
					else if (b.has_v)
					{
						r.has_v = true;
						r.var   = b.var;
						r.coeff = b.coeff;
					}
					r.cnst = nc;
					r.ok   = true;
					return r;
				}
				if (e.kind == SmtExprKind::Mul)
				{
					SimpleLin a = self(self, e.a, depth - 1u);
					SimpleLin b = self(self, e.b, depth - 1u);
					if (!a.ok || !b.ok || (a.has_v && b.has_v))
						return r;
					if (!a.has_v)
						std::swap(a, b);
					// b is pure constant
					if (!CheckedMul128(a.coeff, b.cnst, r.coeff)
					    || !CheckedMul128(a.cnst, b.cnst, r.cnst))
						return r;
					r.has_v = a.has_v && (r.coeff != 0);
					r.var   = a.var;
					r.ok    = true;
					return r;
				}
				return r;
			};
			auto parse_lin = [&](const auto& self, SmtExprId eid, unsigned depth) -> SimpleLin
			{
				if (auto mit = lin_memo.find(eid); mit != lin_memo.end())
					return mit->second;
				const SimpleLin res = parse_lin_raw(self, eid, depth);
				if (lin_memo.size() < 65536u)
					lin_memo.emplace(eid, res);
				return res;
			};

			auto apply_le = [&](const SimpleLin& a, const SimpleLin& b, SmtInt128 extra_rhs)
			{
				if (!a.ok || !b.ok)
					return;
				// a - b <= extra_rhs
				SmtInt128 bcoeff = 0, bcnst = 0;
				if (!CheckedNeg128(b.coeff, bcoeff) || !CheckedNeg128(b.cnst, bcnst))
					return;
				if (a.has_v && b.has_v && a.var != b.var)
					return;
				std::uint32_t v = a.has_v ? a.var : b.var;
				SmtInt128     c = 0;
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

			std::unordered_set<std::uint64_t> conj_visited;
			std::uint32_t                     conj_budget = 65536u;
			auto collect_conj = [&](const auto& self, SmtExprId eid, bool neg, unsigned depth) -> void
			{
				if (depth == 0u || conj_budget == 0u || eid >= q.Exprs().size())
					return;
				const std::uint64_t vkey =
					(static_cast<std::uint64_t>(eid) << 1u) | (neg ? 1u : 0u);
				if (!conj_visited.insert(vkey).second)
					return;
				--conj_budget;
				const SmtExpr& e = q.Exprs()[eid];
				if (e.kind == SmtExprKind::Not)
				{
					self(self, e.a, !neg, depth - 1u);
					return;
				}
				if (e.kind == SmtExprKind::And && !neg)
				{
					self(self, e.a, false, depth - 1u);
					self(self, e.b, false, depth - 1u);
					return;
				}
				if (e.kind == SmtExprKind::Or && neg)
				{
					self(self, e.a, true, depth - 1u);
					self(self, e.b, true, depth - 1u);
					return;
				}
				if (e.kind == SmtExprKind::Implies && neg)
				{
					self(self, e.a, false, depth - 1u);
					self(self, e.b, true, depth - 1u);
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
					const SimpleLin la = parse_lin(parse_lin, e.a, 24u);
					const SimpleLin lb = parse_lin(parse_lin, e.b, 24u);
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
			};

			for (SmtExprId p: q.Premises())
				collect_conj(collect_conj, p, false, 48u);
			collect_conj(collect_conj, q.Goal(), true, 48u);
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

			// 1. Independently derive sound top-level variable bounds from `q`, and verify that
			//    every claimed `[lo, hi]` interval is a SOUND SUPERSET of `[verified_lo, verified_hi]`!
			std::vector<IntVarBound> verified_bounds;
			ExtractSoundTopLevelIntBounds(q, verified_bounds);

			std::vector<CheckBigInt> claimed_lo(q.Vars().size());
			std::vector<CheckBigInt> claimed_hi(q.Vars().size());
			CheckBigInt              g_min, g_max;
			bool                     has_any = false;

			auto decode_bound = [&](SmtUInt128 raw) -> CheckBigInt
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
				// Soundness requirement: query => verified_lo <= x <= verified_hi, so asserting
				// `claimed_lo <= x <= claimed_hi` is sound ONLY if `claimed_lo <= verified_lo` and
				// `verified_hi <= claimed_hi`!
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

			// 2. Independently propagate exact `CheckBigInt` intervals across EVERY DAG node to
			//    verify wrap-freedom at `(w, use_signed)`!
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
						const CheckBigInt& m  = ha >= hb ? ha : hb;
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
						const CheckBigInt am0  = CheckBigInt::Abs(la);
						const CheckBigInt am1  = CheckBigInt::Abs(ha);
						const CheckBigInt amax = am0 >= am1 ? am0 : am1;
						if (!la.IsNeg() && lb >= one)
						{
							lo = {};
							hi = ha;
						}
						else
						{
							lo = CheckBigInt::Neg(amax);
							hi = amax;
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

			// Verify `[g_min, g_max]` fits strictly without wrap in `(w, use_signed)`!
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

			// 3. Parse solver's AIG CNF and independently bit-blast `q` at width `w`!
			RefAig          aig;
			ParsedSolverAig parsed;
			if (!ParseAndVerifySolverAigCnf(rup_cert, aig, parsed, error_out))
				return false;

			const std::uint32_t n_sat = rup_cert.num_vars;
			std::vector<bool>   seen_input(n_sat, false);
			auto claim_input = [&](std::uint32_t sv, std::uint32_t& out_ref) -> bool
			{
				if (sv == kEmptySlot)
				{
					out_ref = aig.NewInput();
					return true;
				}
				if (sv == 0u || sv >= n_sat || parsed.is_gate[sv] || seen_input[sv])
				{
					error_out = "IntViaBv proof checker: invalid, gate-constrained, or aliased input SAT variable";
					return false;
				}
				seen_input[sv] = true;
				out_ref        = parsed.sat_to_ref[sv];
				return true;
			};

			std::vector<RefBv>                var_bvs(q.Vars().size());
			std::unordered_set<std::uint32_t> trusted_roots;
			for (std::size_t vi = 0; vi < q.Vars().size(); ++vi)
			{
				const SmtSortKind   sk = VarSortKind(q, static_cast<SmtVarId>(vi));
				const std::uint32_t vw = (sk == SmtSortKind::Bool) ? 1u : w;
				if (binding.var_sat_vars[vi].size() != vw)
				{
					error_out = "IntViaBv proof checker: variable width mismatch in binding";
					return false;
				}
				var_bvs[vi].resize(vw);
				for (std::uint32_t b = 0; b < vw; ++b)
					if (!claim_input(binding.var_sat_vars[vi][b], var_bvs[vi][b]))
						return false;
				if (sk == SmtSortKind::Int)
				{
					const RefBv lo_bv = RefBvConst(w, binding.int_bv_bounds[vi].first & BvMask(w));
					const RefBv hi_bv = RefBvConst(w, binding.int_bv_bounds[vi].second & BvMask(w));
					trusted_roots.insert(RefBvLt(aig, var_bvs[vi], lo_bv, use_signed) ^ 1u);
					trusted_roots.insert(RefBvLt(aig, hi_bv, var_bvs[vi], use_signed) ^ 1u);
				}
			}

			std::unordered_map<std::uint32_t, const SmtBvDivAuxBinding*> div_by_node;
			for (const SmtBvDivAuxBinding& db: binding.div_aux)
			{
				if (db.node_id >= n_expr || db.width != w || db.is_signed != use_signed
				    || db.uq_sat_vars.size() != w || db.ur_sat_vars.size() != w
				    || div_by_node.count(db.node_id) != 0u)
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

			std::vector<RefBv>         node_bv(n_expr);
			std::vector<std::uint32_t> node_bool(n_expr, RefAig::kFalse);
			for (std::uint32_t ni = 0; ni < n_expr; ++ni)
			{
				const SmtExpr&    e  = q.Exprs()[ni];
				const SmtSortKind sk = NodeSortKind(q, ni);
				if (e.kind == SmtExprKind::BoolConst)
					node_bool[ni] = e.bool_val ? RefAig::kTrue : RefAig::kFalse;
				else if (e.kind == SmtExprKind::IntConst)
					node_bv[ni] = RefBvConst(w, static_cast<SmtUInt128>(e.int_value) & BvMask(w));
				else if (e.kind == SmtExprKind::Var)
				{
					if (e.var >= q.Vars().size())
						return false;
					if (sk == SmtSortKind::Bool)
						node_bool[ni] = var_bvs[e.var][0];
					else
						node_bv[ni] = var_bvs[e.var];
				}
				else if (e.kind == SmtExprKind::Not)
				{
					if (e.a >= ni)
						return false;
					node_bool[ni] = node_bool[e.a] ^ 1u;
				}
				else if (e.kind == SmtExprKind::Neg)
				{
					if (e.a >= ni || node_bv[e.a].size() != w)
						return false;
					node_bv[ni] = RefBvNeg(aig, node_bv[e.a]);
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
						if (node_bv[e.b].size() != w || node_bv[e.c].size() != w)
							return false;
						node_bv[ni].resize(w);
						for (std::uint32_t i = 0; i < w; ++i)
							node_bv[ni][i] = aig.Ite(c, node_bv[e.b][i], node_bv[e.c][i]);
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
					if (!is_b && (node_bv[e.a].size() != w || node_bv[e.b].size() != w))
						return false;
					const std::uint32_t eq =
						is_b ? aig.Iff(node_bool[e.a], node_bool[e.b])
						     : RefBvEq(aig, node_bv[e.a], node_bv[e.b]);
					node_bool[ni] = (e.kind == SmtExprKind::Eq) ? eq : (eq ^ 1u);
				}
				else if (e.kind == SmtExprKind::Lt || e.kind == SmtExprKind::Le
				         || e.kind == SmtExprKind::Gt || e.kind == SmtExprKind::Ge)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					if (e.kind == SmtExprKind::Lt)
						node_bool[ni] = RefBvLt(aig, node_bv[e.a], node_bv[e.b], use_signed);
					else if (e.kind == SmtExprKind::Le)
						node_bool[ni] = RefBvLt(aig, node_bv[e.b], node_bv[e.a], use_signed) ^ 1u;
					else if (e.kind == SmtExprKind::Gt)
						node_bool[ni] = RefBvLt(aig, node_bv[e.b], node_bv[e.a], use_signed);
					else
						node_bool[ni] = RefBvLt(aig, node_bv[e.a], node_bv[e.b], use_signed) ^ 1u;
				}
				else if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					const bool    is_sub = (e.kind == SmtExprKind::Sub);
					std::uint32_t co = 0, cm = 0;
					node_bv[ni] = RefBvAdd(
						aig, node_bv[e.a], node_bv[e.b], is_sub,
						is_sub ? RefAig::kTrue : RefAig::kFalse, co, cm
					);
				}
				else if (e.kind == SmtExprKind::Mul)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					node_bv[ni] = RefBvMul(aig, node_bv[e.a], node_bv[e.b]);
				}
				else if (e.kind == SmtExprKind::BitAnd || e.kind == SmtExprKind::BitOr
				         || e.kind == SmtExprKind::BitXor)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					node_bv[ni].resize(w);
					for (std::uint32_t i = 0; i < w; ++i)
					{
						if (e.kind == SmtExprKind::BitAnd)
							node_bv[ni][i] = aig.And(node_bv[e.a][i], node_bv[e.b][i]);
						else if (e.kind == SmtExprKind::BitOr)
							node_bv[ni][i] = aig.Or(node_bv[e.a][i], node_bv[e.b][i]);
						else
							node_bv[ni][i] = aig.Xor(node_bv[e.a][i], node_bv[e.b][i]);
					}
				}
				else if (e.kind == SmtExprKind::Shl || e.kind == SmtExprKind::Shr)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					node_bv[ni] = RefBvShift(
						aig, node_bv[e.a], node_bv[e.b], e.kind == SmtExprKind::Shl ? 0u : 1u
					);
				}
				else if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod)
				{
					if (e.a >= ni || e.b >= ni || node_bv[e.a].size() != w
					    || node_bv[e.b].size() != w)
						return false;
					RefBv qv, rv;
					if (!BuildRefUdivOrSdiv(
							aig, ni, use_signed, node_bv[e.a], node_bv[e.b], div_by_node,
							parsed.sat_to_ref, trusted_roots, qv, rv, error_out
						))
						return false;
					node_bv[ni] = (e.kind == SmtExprKind::Div) ? std::move(qv) : std::move(rv);
				}
				else
					return false;
			}

			for (SmtExprId p: q.Premises())
			{
				if (p >= q.Exprs().size() || NodeSortKind(q, p) != SmtSortKind::Bool)
					return false;
				trusted_roots.insert(node_bool[p]);
			}
			if (q.Goal() >= q.Exprs().size() || NodeSortKind(q, q.Goal()) != SmtSortKind::Bool)
				return false;
			trusted_roots.insert(node_bool[q.Goal()] ^ 1u);

			for (std::uint32_t ur: parsed.unit_roots)
			{
				if (ur == RefAig::kTrue)
					continue;
				if (trusted_roots.find(ur) == trusted_roots.end())
				{
					error_out = "IntViaBv proof checker: RUP unit root not in trusted query roots";
					return false;
				}
			}
			return VerifyRupCertificateBound(rup_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 4. Query-Bound QF_LIA / Restricted QF_NIA Farkas Verifier (BIND_LIA_FARKAS)
		// =====================================================================

		struct CanonLinCon
		{
			std::vector<std::pair<std::uint32_t, KernelInt128>> terms;
			KernelInt128                                        rhs = 0;

			bool operator==(const CanonLinCon& o) const
			{
				return rhs == o.rhs && terms == o.terms;
			}
			bool operator<(const CanonLinCon& o) const
			{
				if (rhs != o.rhs)
					return rhs < o.rhs;
				return terms < o.terms;
			}
		};

		bool CanonicalizeLinCon(const KernelLinearConstraint& c, CanonLinCon& out)
		{
			std::map<std::uint32_t, KernelInt128> acc;
			for (const auto& [v, coef]: c.terms)
			{
				if (coef == 0)
					continue;
				SmtInt128 next = 0;
				if (!CheckedAdd128(acc[v], coef, next))
					return false;
				acc[v] = next;
			}
			out.terms.clear();
			for (const auto& [v, coef]: acc)
				if (coef != 0)
					out.terms.emplace_back(v, coef);
			out.rhs = c.rhs;
			return true;
		}

		struct RefAffine
		{
			bool                                  valid = false;
			SmtInt128                             cnst  = 0;
			std::map<std::uint32_t, SmtInt128>    terms;
		};

		bool RefAffineAdd(const RefAffine& a, const RefAffine& b, bool sub, RefAffine& out)
		{
			if (!a.valid || !b.valid)
				return false;
			out = a;
			SmtInt128 nc = 0;
			if (sub ? !CheckedSub128(a.cnst, b.cnst, nc) : !CheckedAdd128(a.cnst, b.cnst, nc))
				return false;
			out.cnst = nc;
			for (const auto& [v, coef]: b.terms)
			{
				SmtInt128 delta = coef;
				if (sub && !CheckedNeg128(coef, delta))
					return false;
				SmtInt128 sum = 0;
				if (!CheckedAdd128(out.terms[v], delta, sum))
					return false;
				if (sum == 0)
					out.terms.erase(v);
				else
					out.terms[v] = sum;
			}
			out.valid = true;
			return true;
		}

		bool RefAffineScale(const RefAffine& a, SmtInt128 k, RefAffine& out)
		{
			if (!a.valid)
				return false;
			out.valid = true;
			out.terms.clear();
			if (k == 0)
			{
				out.cnst = 0;
				return true;
			}
			if (!CheckedMul128(a.cnst, k, out.cnst))
				return false;
			for (const auto& [v, coef]: a.terms)
			{
				SmtInt128 p = 0;
				if (!CheckedMul128(coef, k, p))
					return false;
				if (p != 0)
					out.terms[v] = p;
			}
			return true;
		}

		bool MakeLinConFromAffineLe(
			const RefAffine& lhs,
			const RefAffine& rhs,
			SmtInt128        extra_rhs,
			CanonLinCon&     out
		)
		{
			RefAffine diff;
			if (!RefAffineAdd(lhs, rhs, true, diff))
				return false;
			SmtInt128 neg_c = 0, bound = 0;
			if (!CheckedNeg128(diff.cnst, neg_c) || !CheckedAdd128(neg_c, extra_rhs, bound))
				return false;
			out.terms.clear();
			for (const auto& [v, c]: diff.terms)
				if (c != 0)
					out.terms.emplace_back(v, c);
			out.rhs = bound;
			return true;
		}

		bool ExprsStructEqual(const SmtQuery& q, SmtExprId a, SmtExprId b, unsigned depth)
		{
			if (a == b)
				return true;
			if (depth == 0u || a >= q.Exprs().size() || b >= q.Exprs().size())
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
			if (ea.a != kInvalidSmtExpr && !ExprsStructEqual(q, ea.a, eb.a, depth - 1u))
				return false;
			if (ea.b != kInvalidSmtExpr && !ExprsStructEqual(q, ea.b, eb.b, depth - 1u))
				return false;
			if (ea.c != kInvalidSmtExpr && !ExprsStructEqual(q, ea.c, eb.c, depth - 1u))
				return false;
			for (std::size_t i = 0; i < ea.args.size(); ++i)
				if (!ExprsStructEqual(q, ea.args[i], eb.args[i], depth - 1u))
					return false;
			return true;
		}

		struct SignedFormula
		{
			SmtExprId node = 0;
			bool      neg  = false;
			bool      operator==(const SignedFormula& o) const { return node == o.node && neg == o.neg; }
			bool      operator<(const SignedFormula& o) const
			{
				return node != o.node ? node < o.node : neg < o.neg;
			}
		};

		struct VarBounds128
		{
			bool      has_lo = false;
			bool      has_hi = false;
			SmtInt128 lo     = 0;
			SmtInt128 hi     = 0;
		};

		struct LiaBranchCtx
		{
			std::set<SignedFormula>                active_formulas;
			std::vector<std::pair<std::uint32_t, SmtExprId>> active_aux_eqs;  // aux == val_node
			std::map<std::uint32_t, VarBounds128>  var_bounds;
			std::set<std::uint32_t>                defined_vars;
			bool                                   has_const_false = false;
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
			std::map<std::uint32_t, const SmtLiaAuxBinding*> aux_by_var;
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
					if (v < orig_v_cnt || aux_by_var.count(v) != 0u)
					{
						error_out = "LIA proof checker: lia_aux variable collides with original or duplicate aux var";
						return false;
					}
					aux_by_var[v] = &ab;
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
					if (ab.flag > 1u || NodeSortKind(q, ab.node_id) != SmtSortKind::Int
					    || !ok_op || !reg_var(ab.v0))
						return false;
				}
				else if (ab.kind == 3u)  // LIA_AUX_DIV_SYM
				{
					const bool ok_op =
						(ab.flag != 0u)
							? (e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
							: (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod);
					if (ab.flag > 1u || NodeSortKind(q, ab.node_id) != SmtSortKind::Int
					    || !ok_op || ab.v0 == ab.v1 || ab.v0 == ab.v2 || ab.v1 == ab.v2
					    || !reg_var(ab.v0) || !reg_var(ab.v1) || !reg_var(ab.v2))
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

			// Helper: enumerate ALL valid affine representations of `nid` using verified `lia_aux` vars
			// (bounded to at most 8 representations per expression to stay strictly polynomial).
			auto enum_affines = [&](const auto& self, SmtExprId nid, unsigned depth) -> std::vector<RefAffine>
			{
				std::vector<RefAffine> out;
				if (depth == 0u || nid >= n_expr)
					return out;
				const SmtExpr& e = q.Exprs()[nid];
				if (e.kind == SmtExprKind::IntConst)
				{
					RefAffine a;
					a.valid = true;
					a.cnst  = e.int_value;
					out.push_back(std::move(a));
					return out;
				}
				if (e.kind == SmtExprKind::Var)
				{
					if (e.var < orig_v_cnt && VarSortKind(q, e.var) == SmtSortKind::Int)
					{
						RefAffine a;
						a.valid       = true;
						a.terms[e.var] = 1;
						out.push_back(std::move(a));
					}
					return out;
				}
				if (e.kind == SmtExprKind::Neg)
				{
					for (const RefAffine& c0: self(self, e.a, depth - 1u))
					{
						RefAffine neg;
						if (RefAffineScale(c0, -1, neg) && out.size() < 8u)
							out.push_back(std::move(neg));
					}
					return out;
				}
				if (e.kind == SmtExprKind::Ite)
				{
					for (const SmtLiaAuxBinding& ab: binding.lia_aux)
					{
						if (ab.kind == 1u && ExprsStructEqual(q, ab.node_id, nid, 12u))
						{
							RefAffine a;
							a.valid      = true;
							a.terms[ab.v0] = 1;
							if (out.size() < 8u)
								out.push_back(std::move(a));
						}
					}
					return out;
				}
				if (e.kind == SmtExprKind::Add || e.kind == SmtExprKind::Sub)
				{
					const auto lhs = self(self, e.a, depth - 1u);
					const auto rhs = self(self, e.b, depth - 1u);
					for (const RefAffine& l: lhs)
						for (const RefAffine& r: rhs)
						{
							RefAffine comb;
							if (RefAffineAdd(l, r, e.kind == SmtExprKind::Sub, comb)
							    && out.size() < 8u)
								out.push_back(std::move(comb));
						}
					return out;
				}
				if (e.kind == SmtExprKind::Mul)
				{
					const auto lhs = self(self, e.a, depth - 1u);
					const auto rhs = self(self, e.b, depth - 1u);
					for (const RefAffine& l: lhs)
						for (const RefAffine& r: rhs)
						{
							if (l.terms.empty())
							{
								RefAffine sc;
								if (RefAffineScale(r, l.cnst, sc) && out.size() < 8u)
									out.push_back(std::move(sc));
							}
							else if (r.terms.empty())
							{
								RefAffine sc;
								if (RefAffineScale(l, r.cnst, sc) && out.size() < 8u)
									out.push_back(std::move(sc));
							}
						}
					for (const SmtLiaAuxBinding& ab: binding.lia_aux)
					{
						if (ab.kind == 4u)
						{
							const SmtExpr& ae = q.Exprs()[ab.node_id];
							const bool same =
								(ExprsStructEqual(q, ae.a, e.a, 12u)
								 && ExprsStructEqual(q, ae.b, e.b, 12u))
								|| (ExprsStructEqual(q, ae.a, e.b, 12u)
								    && ExprsStructEqual(q, ae.b, e.a, 12u));
							if (same)
							{
								RefAffine a;
								a.valid        = true;
								a.terms[ab.v0] = 1;
								if (out.size() < 8u)
									out.push_back(std::move(a));
							}
						}
					}
					return out;
				}
				if (e.kind == SmtExprKind::Div || e.kind == SmtExprKind::Mod
				    || e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid)
				{
					const bool is_euclid =
						(e.kind == SmtExprKind::DivEuclid || e.kind == SmtExprKind::ModEuclid);
					const bool is_div =
						(e.kind == SmtExprKind::Div || e.kind == SmtExprKind::DivEuclid);
					const auto nums = self(self, e.a, depth - 1u);
					const auto dens = self(self, e.b, depth - 1u);
					// Check constant |den| == 1 shortcut:
					for (const RefAffine& d: dens)
					{
						if (d.terms.empty() && (d.cnst == 1 || d.cnst == -1))
						{
							if (!is_div)
							{
								RefAffine z;
								z.valid = true;
								if (out.size() < 8u)
									out.push_back(std::move(z));
							}
							else
							{
								for (const RefAffine& nm: nums)
								{
									RefAffine r;
									if (RefAffineScale(nm, d.cnst, r) && out.size() < 8u)
										out.push_back(std::move(r));
								}
							}
						}
					}
					for (const SmtLiaAuxBinding& ab: binding.lia_aux)
					{
						if (ab.kind == 2u && ((ab.flag != 0u) == is_euclid))
						{
							const SmtExpr& ae = q.Exprs()[ab.node_id];
							if (ExprsStructEqual(q, ae.a, e.a, 12u)
							    && ExprsStructEqual(q, ae.b, e.b, 12u))
							{
								if (is_div)
								{
									RefAffine a;
									a.valid        = true;
									a.terms[ab.v0] = 1;
									if (out.size() < 8u)
										out.push_back(std::move(a));
								}
								else
								{
									for (const RefAffine& nm: nums)
										for (const RefAffine& d: dens)
											if (d.terms.empty() && d.cnst != 0)
											{
												RefAffine qterm;
												qterm.valid        = true;
												qterm.terms[ab.v0] = d.cnst;
												RefAffine rem;
												if (RefAffineAdd(nm, qterm, true, rem)
												    && out.size() < 8u)
													out.push_back(std::move(rem));
											}
								}
							}
						}
						else if (ab.kind == 3u && ((ab.flag != 0u) == is_euclid))
						{
							const SmtExpr& ae = q.Exprs()[ab.node_id];
							if (ExprsStructEqual(q, ae.a, e.a, 12u)
							    && ExprsStructEqual(q, ae.b, e.b, 12u))
							{
								RefAffine a;
								a.valid                          = true;
								a.terms[is_div ? ab.v0 : ab.v1] = 1;
								if (out.size() < 8u)
									out.push_back(std::move(a));
							}
						}
					}
					return out;
				}
				return out;
			};

			auto compute_af_bounds = [&](const RefAffine& a, const LiaBranchCtx& ctx) -> VarBounds128
			{
				VarBounds128 b;
				b.has_lo = true;
				b.has_hi = true;
				b.lo     = a.cnst;
				b.hi     = a.cnst;
				for (const auto& [v, c]: a.terms)
				{
					const auto it = ctx.var_bounds.find(v);
					if (it == ctx.var_bounds.end())
					{
						b.has_lo = false;
						b.has_hi = false;
						return b;
					}
					const VarBounds128& vb = it->second;
					if (c >= 0)
					{
						SmtInt128 p = 0;
						if (b.has_lo && vb.has_lo && CheckedMul128(c, vb.lo, p)
						    && CheckedAdd128(b.lo, p, b.lo))
						{}
						else
							b.has_lo = false;
						if (b.has_hi && vb.has_hi && CheckedMul128(c, vb.hi, p)
						    && CheckedAdd128(b.hi, p, b.hi))
						{}
						else
							b.has_hi = false;
					}
					else
					{
						SmtInt128 p = 0;
						if (b.has_lo && vb.has_hi && CheckedMul128(c, vb.hi, p)
						    && CheckedAdd128(b.lo, p, b.lo))
						{}
						else
							b.has_lo = false;
						if (b.has_hi && vb.has_lo && CheckedMul128(c, vb.lo, p)
						    && CheckedAdd128(b.hi, p, b.hi))
						{}
						else
							b.has_hi = false;
					}
				}
				return b;
			};

			auto update_bounds_from_con = [&](LiaBranchCtx& ctx, const CanonLinCon& c)
			{
				if (c.terms.size() != 1u)
					return;
				const std::uint32_t v    = c.terms[0].first;
				const SmtInt128     coef = c.terms[0].second;
				VarBounds128&       vb   = ctx.var_bounds[v];
				if (coef > 0)
				{
					const SmtInt128 hi = FloorDivPos128(c.rhs, coef);
					if (!vb.has_hi || hi < vb.hi)
					{
						vb.has_hi = true;
						vb.hi     = hi;
					}
				}
				else if (coef < 0)
				{
					SmtInt128 pc = 0, nr = 0;
					if (CheckedNeg128(coef, pc) && CheckedNeg128(c.rhs, nr))
					{
						const SmtInt128 lo = CeilDivPos128(nr, pc);
						if (!vb.has_lo || lo > vb.lo)
						{
							vb.has_lo = true;
							vb.lo     = lo;
						}
					}
				}
			};

			std::uint32_t total_formula_budget = 65536u;
			auto add_formula_rec = [&](const auto&, LiaBranchCtx& ctx, SmtExprId root_nid,
			                           bool root_neg, unsigned max_depth) -> void
			{
				struct Frame
				{
					SmtExprId nid;
					bool      neg;
					unsigned  depth;
				};
				std::unordered_set<std::uint64_t> visited;
				std::vector<Frame>                stk;
				stk.push_back({root_nid, root_neg, max_depth});
				while (!stk.empty() && total_formula_budget > 0u)
				{
					const Frame f = stk.back();
					stk.pop_back();
					if (f.depth == 0u || f.nid >= n_expr)
						continue;
					const std::uint64_t vkey =
						(static_cast<std::uint64_t>(f.nid) << 1u) | (f.neg ? 1u : 0u);
					if (!visited.insert(vkey).second)
						continue;
					--total_formula_budget;
					const SmtExpr& e = q.Exprs()[f.nid];
					if (e.kind == SmtExprKind::Not)
					{
						stk.push_back({e.a, !f.neg, f.depth - 1u});
						continue;
					}
					if (e.kind == SmtExprKind::BoolConst)
					{
						const bool truth = f.neg ? !e.bool_val : e.bool_val;
						if (!truth)
							ctx.has_const_false = true;
						ctx.active_formulas.insert({f.nid, f.neg});
						continue;
					}
					if (e.kind == SmtExprKind::And && !f.neg)
					{
						stk.push_back({e.b, false, f.depth - 1u});
						stk.push_back({e.a, false, f.depth - 1u});
						continue;
					}
					if (e.kind == SmtExprKind::Or && f.neg)
					{
						stk.push_back({e.b, true, f.depth - 1u});
						stk.push_back({e.a, true, f.depth - 1u});
						continue;
					}
					if (e.kind == SmtExprKind::Implies && f.neg)
					{
						stk.push_back({e.b, true, f.depth - 1u});
						stk.push_back({e.a, false, f.depth - 1u});
						continue;
					}
					ctx.active_formulas.insert({f.nid, f.neg});
				}
			};

			// Check if linear constraint `c` is a sound McCormick or sign/monotonicity cut for
			// `z == a * b` given the CURRENT verified bounds in `ctx`!
			auto matches_mccormick = [&](const CanonLinCon& c, std::uint32_t z_var,
			                             const RefAffine& a, const RefAffine& b,
			                             const LiaBranchCtx& ctx) -> bool
			{
				const VarBounds128 ba = compute_af_bounds(a, ctx);
				const VarBounds128 bb = compute_af_bounds(b, ctx);
				RefAffine          zv, zero_af;
				zv.valid        = true;
				zv.terms[z_var] = 1;
				zero_af.valid   = true;
				auto chk = [&](const RefAffine& l, const RefAffine& r, SmtInt128 ex) -> bool
				{
					CanonLinCon cand;
					return MakeLinConFromAffineLe(l, r, ex, cand) && cand == c;
				};
				if (ba.has_lo && ba.lo >= 0 && bb.has_lo && bb.lo >= 0)
				{
					SmtInt128 pl = 0;
					if (CheckedMul128(ba.lo, bb.lo, pl))
					{
						RefAffine paf;
						paf.valid = true;
						paf.cnst  = pl;
						if (chk(paf, zv, 0))
							return true;
					}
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
						RefAffine sa, sb, sum;
						if (!RefAffineScale(a, ca, sa) || !RefAffineScale(b, cb, sb)
						    || !RefAffineAdd(sa, sb, false, sum))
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

			// Check if a single linear constraint `c` is provably sound in `ctx`!
			auto is_sound_constraint = [&](const CanonLinCon& c, const LiaBranchCtx& ctx) -> bool
			{
				// 0. Trivial tautology `0 <= k` with `k >= 0` is always sound.
				if (c.terms.empty() && c.rhs >= 0)
					return true;
				// 1. Direct contradiction `0 <= -1` ONLY when an active BoolConst evaluates false!
				if (c.terms.empty() && c.rhs < 0 && ctx.has_const_false)
					return true;

				// 2. Declared variable type bounds (exact `VarMinValue`/`VarMaxValue` ONLY!).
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

				// 3. Active Boolean / arithmetic formulas in `ctx.active_formulas`.
				for (const SignedFormula& sf: ctx.active_formulas)
				{
					const SmtExpr& e = q.Exprs()[sf.node];
					if (e.kind == SmtExprKind::Var && e.var < orig_v_cnt
					    && VarSortKind(q, e.var) == SmtSortKind::Bool)
					{
						if (!sf.neg && c.terms.size() == 1u && c.terms[0].first == e.var
						    && c.terms[0].second == -1 && c.rhs == -1)
							return true;
						if (sf.neg && c.terms.size() == 1u && c.terms[0].first == e.var
						    && c.terms[0].second == 1 && c.rhs == 0)
							return true;
					}
					if (e.kind == SmtExprKind::Eq || e.kind == SmtExprKind::Ne
					    || e.kind == SmtExprKind::Lt || e.kind == SmtExprKind::Le
					    || e.kind == SmtExprKind::Gt || e.kind == SmtExprKind::Ge)
					{
						if (NodeSortKind(q, e.a) != SmtSortKind::Int)
							continue;
						SmtExprKind eff = e.kind;
						if (sf.neg)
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
							continue;
						const auto ls = enum_affines(enum_affines, e.a, 24u);
						const auto rs = enum_affines(enum_affines, e.b, 24u);
						for (const RefAffine& l: ls)
							for (const RefAffine& r: rs)
							{
								CanonLinCon cand;
								if (eff == SmtExprKind::Le
								    && MakeLinConFromAffineLe(l, r, 0, cand) && cand == c)
									return true;
								if (eff == SmtExprKind::Lt
								    && MakeLinConFromAffineLe(l, r, -1, cand) && cand == c)
									return true;
								if (eff == SmtExprKind::Ge
								    && MakeLinConFromAffineLe(r, l, 0, cand) && cand == c)
									return true;
								if (eff == SmtExprKind::Gt
								    && MakeLinConFromAffineLe(r, l, -1, cand) && cand == c)
									return true;
								if (eff == SmtExprKind::Eq)
								{
									if (MakeLinConFromAffineLe(l, r, 0, cand) && cand == c)
										return true;
									if (MakeLinConFromAffineLe(r, l, 0, cand) && cand == c)
										return true;
								}
							}
					}
				}

				// 4. Active ITE branch equalities `aux == val_node`.
				for (const auto& [aux_v, val_nid]: ctx.active_aux_eqs)
				{
					RefAffine av;
					av.valid        = true;
					av.terms[aux_v] = 1;
					for (const RefAffine& vf: enum_affines(enum_affines, val_nid, 24u))
					{
						CanonLinCon cand;
						if (MakeLinConFromAffineLe(av, vf, 0, cand) && cand == c)
							return true;
						if (MakeLinConFromAffineLe(vf, av, 0, cand) && cand == c)
							return true;
					}
				}

				// 5. Sound defining axioms of verified `lia_aux` variables (`DIV_CONST`, `DIV_SYM`, `MUL`).
				for (const SmtLiaAuxBinding& ab: binding.lia_aux)
				{
					const SmtExpr& e = q.Exprs()[ab.node_id];
					if (ab.kind == 2u)  // LIA_AUX_DIV_CONST
					{
						const auto nums = enum_affines(enum_affines, e.a, 24u);
						const auto dens = enum_affines(enum_affines, e.b, 24u);
						for (const RefAffine& nm: nums)
						{
							const VarBounds128 nb = compute_af_bounds(nm, ctx);
							for (const RefAffine& d: dens)
							{
								if (!d.terms.empty() || d.cnst == 0 || d.cnst == kI128Min)
									continue;
								const SmtInt128 ac   = d.cnst < 0 ? -d.cnst : d.cnst;
								const SmtInt128 acm1 = ac - 1;
								RefAffine       cq;
								cq.valid        = true;
								cq.terms[ab.v0] = d.cnst;
								CanonLinCon cand;
								const bool  is_euclid = (ab.flag != 0u);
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
						const auto nums = enum_affines(enum_affines, e.a, 24u);
						const auto dens = enum_affines(enum_affines, e.b, 24u);
						RefAffine  qv, rv, pv, zaf, pr;
						qv.valid        = true;
						qv.terms[ab.v0] = 1;
						rv.valid        = true;
						rv.terms[ab.v1] = 1;
						pv.valid        = true;
						pv.terms[ab.v2] = 1;
						zaf.valid       = true;
						pr.valid        = true;
						pr.terms[ab.v2] = 1;
						pr.terms[ab.v1] = 1;
						for (const RefAffine& nm: nums)
						{
							const VarBounds128 nb = compute_af_bounds(nm, ctx);
							if (!nb.has_lo || nb.lo < 0)
								continue;
							for (const RefAffine& d: dens)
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
						const auto ls = enum_affines(enum_affines, e.a, 24u);
						const auto rs = enum_affines(enum_affines, e.b, 24u);
						for (const RefAffine& l: ls)
							for (const RefAffine& r: rs)
								if (matches_mccormick(c, ab.v0, l, r, ctx))
									return true;
					}
				}

				return false;
			};

			// Check a sequence of linear constraints in order, updating `ctx.var_bounds` after each
			// verified constraint AND allowing conservative fresh integer linear defs (`z == L` from
			// `apply_gcd_cuts`, where `z >= orig_v_cnt` is fresh and not in `aux_by_var`).
			auto validate_constraint_seq = [&](const std::vector<KernelLinearConstraint>& seq,
			                                   LiaBranchCtx&                              ctx,
			                                   bool allow_gcd_defs) -> bool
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
							if (v >= orig_v_cnt && aux_by_var.count(v) == 0u
							    && ctx.defined_vars.count(v) == 0u)
							{
								error_out = "LIA proof checker: constraint references undefined variable";
								return false;
							}
						}
						update_bounds_from_con(ctx, c);
						continue;
					}
					// Check conservative fresh integer linear definition pair:
					// `c`: z - L <= 0  AND  `c2`: -z + L <= 0  (rhs == 0, |coeff(z)| == 1).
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
									const bool already =
										(v < orig_v_cnt) || (aux_by_var.count(v) != 0u)
										|| (ctx.defined_vars.count(v) != 0u);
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
									ctx.defined_vars.insert(fresh_v);
									++idx;  // Consumed both `z - L <= 0` and `-z + L <= 0`!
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

			// 2. Build root context from `query` (all premises + negated goal) and validate ALL
			//    `base_constraints`!
			LiaBranchCtx root_ctx;
			for (std::uint32_t vi = 0; vi < orig_v_cnt; ++vi)
				root_ctx.defined_vars.insert(vi);
			for (const auto& [av, _]: aux_by_var)
				root_ctx.defined_vars.insert(av);
			for (SmtExprId p: q.Premises())
				add_formula_rec(add_formula_rec, root_ctx, p, false, 48u);
			add_formula_rec(add_formula_rec, root_ctx, q.Goal(), true, 48u);

			if (!validate_constraint_seq(farkas_cert.base_constraints, root_ctx, true))
				return false;

			// 3. Walk the entire proof tree from `farkas_cert.root`, independently verifying every
			//    `DisjunctionSplit` against `binding.lia_disj_origins` and every `IntBoundSplit` var!
			if (farkas_cert.nodes.empty() || farkas_cert.root >= farkas_cert.nodes.size())
			{
				error_out = "LIA proof checker: empty proof tree or invalid root";
				return false;
			}
			std::uint32_t visit_budget = 65536u;
			auto verify_node = [&](const auto& self, std::uint32_t nid, const LiaBranchCtx& ctx,
			                       unsigned depth) -> bool
			{
				if (visit_budget == 0u || depth > 256u || nid >= farkas_cert.nodes.size())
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
					if (ctx.defined_vars.count(pn.split_var) == 0u)
					{
						error_out = "LIA proof checker: IntBoundSplit on undefined variable";
						return false;
					}
					LiaBranchCtx lctx = ctx;
					LiaBranchCtx rctx = ctx;
					CanonLinCon  lc, rc;
					lc.terms = {{pn.split_var, 1}};
					lc.rhs   = pn.split_floor;
					update_bounds_from_con(lctx, lc);
					SmtInt128 fp1 = 0, nfp1 = 0;
					if (!CheckedAdd128(pn.split_floor, 1, fp1) || !CheckedNeg128(fp1, nfp1))
						return false;
					rc.terms = {{pn.split_var, -1}};
					rc.rhs   = nfp1;
					update_bounds_from_con(rctx, rc);
					return self(self, pn.left_child, lctx, depth + 1u)
					    && self(self, pn.right_child, rctx, depth + 1u);
				}
				if (pn.kind == KernelProofNode::Kind::DisjunctionSplit)
				{
					if (pn.disjunction_index >= farkas_cert.disjunctions.size())
					{
						error_out = "LIA proof checker: DisjunctionSplit index out of range";
						return false;
					}
					const SmtLiaDisjOrigin& dorg =
						binding.lia_disj_origins[pn.disjunction_index];
					const auto& [lhs_cons, rhs_cons] =
						farkas_cert.disjunctions[pn.disjunction_index];

					LiaBranchCtx lctx = ctx;
					LiaBranchCtx rctx = ctx;

					if (dorg.kind == 1u)  // DISJ_ORIG_FORMULA
					{
						const SmtExprId fid = dorg.a;
						const bool      neg = (dorg.b & 1u) != 0u;
						const std::uint32_t sub_idx = dorg.b >> 1u;
						if (fid >= n_expr || ctx.active_formulas.count({fid, neg}) == 0u)
						{
							error_out = "LIA proof checker: DisjunctionSplit references inactive formula";
							return false;
						}
						const SmtExpr& fe = q.Exprs()[fid];
						if (fe.kind == SmtExprKind::And && neg)
						{
							add_formula_rec(add_formula_rec, lctx, fe.a, true, 32u);
							add_formula_rec(add_formula_rec, rctx, fe.b, true, 32u);
						}
						else if (fe.kind == SmtExprKind::Or && !neg)
						{
							add_formula_rec(add_formula_rec, lctx, fe.a, false, 32u);
							add_formula_rec(add_formula_rec, rctx, fe.b, false, 32u);
						}
						else if (fe.kind == SmtExprKind::Implies && !neg)
						{
							add_formula_rec(add_formula_rec, lctx, fe.a, true, 32u);
							add_formula_rec(add_formula_rec, rctx, fe.b, false, 32u);
						}
						else if (fe.kind == SmtExprKind::Ite
						         && NodeSortKind(q, fid) == SmtSortKind::Bool)
						{
							if (sub_idx == 0u)
							{
								add_formula_rec(add_formula_rec, lctx, fe.a, true, 32u);
								add_formula_rec(add_formula_rec, rctx, fe.b, neg, 32u);
							}
							else if (sub_idx == 1u)
							{
								add_formula_rec(add_formula_rec, lctx, fe.a, false, 32u);
								add_formula_rec(add_formula_rec, rctx, fe.c, neg, 32u);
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
							// Branch A: (a=true, b=want_same); Branch B: (a=false, b=!want_same)
							add_formula_rec(add_formula_rec, lctx, fe.a, false, 32u);
							add_formula_rec(add_formula_rec, lctx, fe.b, !want_same, 32u);
							add_formula_rec(add_formula_rec, rctx, fe.a, true, 32u);
							add_formula_rec(add_formula_rec, rctx, fe.b, want_same, 32u);
						}
						else if ((fe.kind == SmtExprKind::Ne && !neg)
						         || (fe.kind == SmtExprKind::Eq && neg))
						{
							if (NodeSortKind(q, fe.a) != SmtSortKind::Int)
								return false;
							// Exact integer disequality split: (a <= b - 1) || (b <= a - 1)
							const auto ls = enum_affines(enum_affines, fe.a, 24u);
							const auto rs = enum_affines(enum_affines, fe.b, 24u);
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
							for (const RefAffine& l: ls)
								for (const RefAffine& r: rs)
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
							update_bounds_from_con(lctx, cl);
							update_bounds_from_con(rctx, cr);
							return self(self, pn.left_child, lctx, depth + 1u)
							    && self(self, pn.right_child, rctx, depth + 1u);
						}
						else
						{
							error_out = "LIA proof checker: formula is not a valid disjunction";
							return false;
						}
						if (!validate_constraint_seq(lhs_cons, lctx, false)
						    || !validate_constraint_seq(rhs_cons, rctx, false))
							return false;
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
						add_formula_rec(add_formula_rec, lctx, ie.a, false, 32u);
						lctx.active_aux_eqs.emplace_back(dorg.a, ie.b);
						add_formula_rec(add_formula_rec, rctx, ie.a, true, 32u);
						rctx.active_aux_eqs.emplace_back(dorg.a, ie.c);
						if (!validate_constraint_seq(lhs_cons, lctx, false)
						    || !validate_constraint_seq(rhs_cons, rctx, false))
							return false;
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
						const auto     nums = enum_affines(enum_affines, de.a, 24u);
						const auto     dens = enum_affines(enum_affines, de.b, 24u);
						if (lhs_cons.size() != 3u || rhs_cons.size() != 3u)
						{
							error_out = "LIA proof checker: DIV_SIGN split must have 3 constraints per branch";
							return false;
						}
						std::vector<CanonLinCon> cl(3), cr(3);
						for (int k = 0; k < 3; ++k)
							if (!CanonicalizeLinCon(lhs_cons[k], cl[k])
							    || !CanonicalizeLinCon(rhs_cons[k], cr[k]))
								return false;
						bool ok_div = false;
						RefAffine zaf, none_af;
						zaf.valid     = true;
						none_af.valid = true;
						none_af.cnst  = -1;
						for (const RefAffine& nm: nums)
							for (const RefAffine& d: dens)
							{
								if (!d.terms.empty() || d.cnst == 0 || d.cnst == kI128Min)
									continue;
								const SmtInt128 acm1 = (d.cnst < 0 ? -d.cnst : d.cnst) - 1;
								RefAffine       cq;
								cq.valid         = true;
								cq.terms[dorg.a] = d.cnst;
								CanonLinCon l0, l1, l2, r0, r1, r2;
								if (MakeLinConFromAffineLe(zaf, nm, 0, l0)
								    && MakeLinConFromAffineLe(cq, nm, 0, l1)
								    && MakeLinConFromAffineLe(nm, cq, acm1, l2)
								    && MakeLinConFromAffineLe(nm, none_af, 0, r0)
								    && MakeLinConFromAffineLe(cq, nm, acm1, r1)
								    && MakeLinConFromAffineLe(nm, cq, 0, r2)
								    && cl[0] == l0 && cl[1] == l1 && cl[2] == l2
								    && cr[0] == r0 && cr[1] == r1 && cr[2] == r2)
								{
									ok_div = true;
									break;
								}
							}
						if (!ok_div)
						{
							error_out = "LIA proof checker: DIV_SIGN split constraints do not match truncating division definition";
							return false;
						}
						for (const auto& x: cl)
							update_bounds_from_con(lctx, x);
						for (const auto& x: cr)
							update_bounds_from_con(rctx, x);
					}
					else
					{
						error_out = "LIA proof checker: unknown disjunction origin kind";
						return false;
					}

					return self(self, pn.left_child, lctx, depth + 1u)
					    && self(self, pn.right_child, rctx, depth + 1u);
				}
				return false;
			};

			if (!verify_node(verify_node, farkas_cert.root, root_ctx, 0u))
				return false;

			// 4. Independently verify all Farkas linear combinations, positivity, and tree leaves!
			return VerifyFarkasCertificateBound(farkas_cert, expected_vc_hash, error_out);
		}

		// =====================================================================
		// 5. UF / Array / ForallRange Reduction Checker (PROOF_FLAG_HAS_UF_WRAPPER)
		// =====================================================================

		bool VerifyUfReductionAgainstQuery(
			const SmtQuery&             orig,
			const SmtQuery&             sub,
			const SmtUfLoweringWrapper& uw,
			std::string&                error_out
		)
		{
			if (orig.Goal() == kInvalidSmtExpr || sub.Goal() == kInvalidSmtExpr
			    || uw.lvar_origins.size() != sub.Vars().size())
			{
				error_out = "UF reduction checker: invalid goals or lvar origin table size mismatch";
				return false;
			}
			if (!sub.UfDecls().empty())
			{
				error_out = "UF reduction checker: lowered sub-query must have zero UFs";
				return false;
			}
			// Determine mode (AUFBV vs AUFLIA) from sub-query sorts/nodes and forbid Array/UF/Forall.
			bool sub_has_bv  = false;
			bool sub_has_int = false;
			for (std::size_t vi = 0; vi < sub.Vars().size(); ++vi)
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
			for (std::size_t ni = 0; ni < sub.Exprs().size(); ++ni)
			{
				const SmtExprKind k = sub.Exprs()[ni].kind;
				if (k == SmtExprKind::UfApp || k == SmtExprKind::ArraySelect
				    || k == SmtExprKind::ArrayStore || k == SmtExprKind::ArrayConst
				    || k == SmtExprKind::ForallRange)
				{
					error_out = "UF reduction checker: lowered sub-query contains uneliminated UF/Array/Forall op";
					return false;
				}
			}
			if (sub_has_bv && sub_has_int)
			{
				error_out = "UF reduction checker: mixed BV and Int in lowered sub-query";
				return false;
			}

			// Detect which original variables are ForallRange-bound.
			std::vector<bool> orig_is_bound(orig.Vars().size(), false);
			for (const SmtExpr& e: orig.Exprs())
				if (e.kind == SmtExprKind::ForallRange && e.var < orig.Vars().size())
					orig_is_bound[e.var] = true;

			// Helper: verify that a lowered var `lv` has exact mapped sort & NO illegal tightening.
			std::uint32_t                               uninterp_bw = 0u;
			std::unordered_map<std::uint32_t, std::size_t> uninterp_var_counts;

			auto check_lvar_matches_orig_sort = [&](std::uint32_t lv, SmtSortId orig_sid,
			                                        const SmtVarDecl* orig_vdecl) -> bool
			{
				if (lv >= sub.Vars().size() || orig_sid >= orig.Sorts().size())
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
					{
						// Original Int variable MUST preserve exact bit_width & signedness!
						return ld.bit_width == orig_vdecl->bit_width
						    && ld.is_signed == orig_vdecl->is_signed;
					}
					// Fresh Int aux variable MUST be unbounded signed Int (NEVER `>= 0`!)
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

			// 1. Validate EVERY `lvar` origin record!
			std::vector<std::uint32_t> orig_var_to_lvar(orig.Vars().size(), kEmptySlot);
			std::uint32_t              skolem_lvar   = kEmptySlot;
			SmtVarId                   skolem_bvar   = kInvalidSmtVar;
			std::unordered_map<std::uint32_t, std::uint32_t> bind_target;  // lv -> target lnode

			for (std::uint32_t lv = 0; lv < sub.Vars().size(); ++lv)
			{
				const SmtUfOriginRec& o = uw.lvar_origins[lv];
				if (o.kind == 1u)  // UF_ORIG_VAR
				{
					if (o.a >= orig.Vars().size() || orig_is_bound[o.a]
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
					if (o.a >= sub.Exprs().size())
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
					if (o.a >= uw.base_reads.size() || o.b >= orig.Vars().size()
					    || uw.base_reads[o.a].val_lvar != lv || uw.base_reads[o.a].arr_var != o.b)
					{
						error_out = "UF reduction checker: invalid UF_ORIG_BASE_READ";
						return false;
					}
					const SmtSortId asid = orig.Vars()[o.b].sort;
					if (asid >= orig.Sorts().size()
					    || orig.Sorts()[asid].kind != SmtSortKind::Array)
						return false;
					const SmtSortId esid = orig.Sorts()[asid].param1;
					if (!check_lvar_matches_orig_sort(lv, esid, nullptr))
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
							return vid < orig.Vars().size() ? orig.Vars()[vid].sort : kInvalidSmtSort;
						}
						return key < orig.Exprs().size() ? orig.ExprSort(key) : kInvalidSmtSort;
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

			// Verify Small Model Property when Uninterpreted sorts were encoded into finite BV(bw)!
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

			// Validate EVERY base_read, uf_app, and ext_pair entry bijectively against
			// `lvar_origins`, check operand/index sorts, and enforce unified acyclicity across
			// ALL lowered variables (`UF_ORIG_BIND`, `UF_ORIG_BASE_READ`, `UF_ORIG_APP`) so no
			// cyclic fixed-point assumption (e.g., `z == A[z]` or `z == f(z)`) can be injected!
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
				if (br.arr_var >= orig.Vars().size() || br.idx_lnode >= sub.Exprs().size()
				    || br.val_lvar >= sub.Vars().size())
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
				if (asid >= orig.Sorts().size()
				    || orig.Sorts()[asid].kind != SmtSortKind::Array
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
					if (br.idx_lvar >= sub.Vars().size())
						return false;
					const SmtExpr& in = sub.Exprs()[br.idx_lnode];
					const bool ok_idx =
						(in.kind == SmtExprKind::Var && in.var == br.idx_lvar)
						|| (bind_target.count(br.idx_lvar) != 0u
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
				if (ua.uf_id >= orig.UfDecls().size() || ua.res_lvar >= sub.Vars().size())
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
					if (alv >= sub.Vars().size()
					    || !check_sub_sort_matches_orig(
							VarSortKind(sub, alv), VarBvWidth(sub, alv), ufd.param_sorts[p]
						))
					{
						error_out = "UF reduction checker: uf_app argument sort mismatch";
						return false;
					}
				}
			}

			// Validate EVERY ext_pair witness `w_lvar` is an EXCLUSIVE fresh `UF_ORIG_EXT_KEY`
			// (never aliased to a query variable, bind var, base_read, uf_app, or other pair)!
			std::map<std::uint32_t, std::pair<std::uint32_t, std::uint32_t>> ext_pair_key_map;
			for (std::uint32_t ei = 0; ei < uw.ext_pairs.size(); ++ei)
			{
				const auto& ep = uw.ext_pairs[ei];
				if (ep.w_lvar >= sub.Vars().size())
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
				const auto norm_pair = ep.lhs_orig <= ep.rhs_orig
				                         ? std::make_pair(ep.lhs_orig, ep.rhs_orig)
				                         : std::make_pair(ep.rhs_orig, ep.lhs_orig);
				if (!ext_pair_key_map.emplace(ep.w_lvar, norm_pair).second)
				{
					error_out = "UF reduction checker: duplicate ext_pair witness lvar";
					return false;
				}
			}

			// Iterative 3-color DFS acyclicity over ALL lowered variables (`BIND`, `BASE_READ`,
			// `UF_APP`), using an explicit heap stack so deep chains never overflow the C++ stack.
			std::vector<std::uint8_t> dep_color(sub.Vars().size(), 0u);
			auto collect_expr_lvars = [&](SmtExprId root, std::vector<std::uint32_t>& out_deps) -> bool
			{
				std::vector<SmtExprId>        estk = {root};
				std::unordered_set<SmtExprId> vis;
				while (!estk.empty())
				{
					const SmtExprId cur = estk.back();
					estk.pop_back();
					if (cur >= sub.Exprs().size())
						return false;
					if (!vis.insert(cur).second)
						continue;
					const SmtExpr& e = sub.Exprs()[cur];
					if (e.kind == SmtExprKind::Var)
						out_deps.push_back(e.var);
					if (e.a != kInvalidSmtExpr)
						estk.push_back(e.a);
					if (e.b != kInvalidSmtExpr)
						estk.push_back(e.b);
					if (e.c != kInvalidSmtExpr)
						estk.push_back(e.c);
				}
				return true;
			};
			struct LvarFrame
			{
				std::uint32_t              lv;
				std::vector<std::uint32_t> deps;
				std::size_t                idx = 0u;
			};
			std::vector<LvarFrame> dfs_stk;
			for (std::uint32_t root_lv = 0; root_lv < sub.Vars().size(); ++root_lv)
			{
				if (dep_color[root_lv] != 0u)
					continue;
				dfs_stk.clear();
				auto push_lvar = [&](std::uint32_t lv) -> bool
				{
					if (lv >= sub.Vars().size())
						return false;
					if (dep_color[lv] == 2u)
						return true;
					if (dep_color[lv] == 1u)
						return false;
					const SmtUfOriginRec& o = uw.lvar_origins[lv];
					if (o.kind == 1u || o.kind == 5u || o.kind == 6u)
					{
						dep_color[lv] = 2u;
						return true;
					}
					LvarFrame fr;
					fr.lv = lv;
					if (o.kind == 2u)  // UF_ORIG_BIND
					{
						if (!collect_expr_lvars(bind_target[lv], fr.deps))
							return false;
					}
					else if (o.kind == 3u)  // UF_ORIG_BASE_READ
					{
						const SmtUfBaseReadRec& br = uw.base_reads[o.a];
						if (!collect_expr_lvars(br.idx_lnode, fr.deps))
							return false;
						if (br.idx_lvar != kEmptySlot)
							fr.deps.push_back(br.idx_lvar);
					}
					else if (o.kind == 4u)  // UF_ORIG_APP
					{
						const SmtUfAppRec& ua = uw.uf_apps[o.a];
						fr.deps.insert(fr.deps.end(), ua.arg_lvars.begin(), ua.arg_lvars.end());
					}
					else
						return false;
					dep_color[lv] = 1u;
					dfs_stk.push_back(std::move(fr));
					return true;
				};
				if (!push_lvar(root_lv))
				{
					error_out = "UF reduction checker: cyclic dependency among lowered variables";
					return false;
				}
				while (!dfs_stk.empty())
				{
					LvarFrame& top = dfs_stk.back();
					if (top.idx < top.deps.size())
					{
						const std::uint32_t next_lv = top.deps[top.idx++];
						if (!push_lvar(next_lv))
						{
							error_out =
								"UF reduction checker: cyclic dependency among lowered variables";
							return false;
						}
					}
					else
					{
						dep_color[top.lv] = 2u;
						dfs_stk.pop_back();
					}
				}
			}

			// Structural equality in `sub` (dereferencing `UF_ORIG_BIND` variables transparently!).
			auto sub_nodes_equiv = [&](const auto& self, SmtExprId a, SmtExprId b, unsigned depth) -> bool
			{
				if (a == b)
					return true;
				if (depth == 0u || a >= sub.Exprs().size() || b >= sub.Exprs().size())
					return false;
				const SmtExpr& ea = sub.Exprs()[a];
				const SmtExpr& eb = sub.Exprs()[b];
				if (ea.kind == SmtExprKind::Var)
					if (auto it = bind_target.find(ea.var); it != bind_target.end())
						return self(self, it->second, b, depth - 1u);
				if (eb.kind == SmtExprKind::Var)
					if (auto it = bind_target.find(eb.var); it != bind_target.end())
						return self(self, a, it->second, depth - 1u);
				if (ea.kind != eb.kind || ea.var != eb.var || ea.int_value != eb.int_value
				    || ea.bool_val != eb.bool_val || ea.bit_width != eb.bit_width
				    || ea.bv_value != eb.bv_value || ea.hi != eb.hi || ea.lo != eb.lo)
					return false;
				const bool comm =
					(ea.kind == SmtExprKind::Eq || ea.kind == SmtExprKind::Ne
					 || ea.kind == SmtExprKind::And || ea.kind == SmtExprKind::Or
					 || ea.kind == SmtExprKind::Xor || ea.kind == SmtExprKind::BvAdd
					 || ea.kind == SmtExprKind::BvAnd || ea.kind == SmtExprKind::BvOr
					 || ea.kind == SmtExprKind::BvXor);
				if (ea.a != kInvalidSmtExpr && ea.b != kInvalidSmtExpr && ea.c == kInvalidSmtExpr
				    && comm)
				{
					return (self(self, ea.a, eb.a, depth - 1u)
					        && self(self, ea.b, eb.b, depth - 1u))
					    || (self(self, ea.a, eb.b, depth - 1u)
					        && self(self, ea.b, eb.a, depth - 1u));
				}
				if (ea.a != kInvalidSmtExpr && !self(self, ea.a, eb.a, depth - 1u))
					return false;
				if (ea.b != kInvalidSmtExpr && !self(self, ea.b, eb.b, depth - 1u))
					return false;
				if (ea.c != kInvalidSmtExpr && !self(self, ea.c, eb.c, depth - 1u))
					return false;
				return true;
			};

			// Recursive exact semantic matcher between an `orig` node (under `subst_env` and
			// optional `select_idx_lnode`) and a `sub` node!
			using SubstMap = std::vector<std::pair<SmtVarId, SmtExprId>>;
			std::unordered_map<std::uint64_t, bool> match_memo;

			auto match_expr = [&](const auto& self, SmtExprId orig_nid, SmtExprId sub_nid,
			                      const SubstMap& subst, bool is_select, SmtExprId sel_idx,
			                      unsigned depth) -> bool
			{
				if (depth == 0u || orig_nid >= orig.Exprs().size()
				    || sub_nid >= sub.Exprs().size())
					return false;

				// Transparently unwrap `UF_ORIG_BIND` variables on the lowered side.
				if (sub.Exprs()[sub_nid].kind == SmtExprKind::Var)
				{
					if (auto bit = bind_target.find(sub.Exprs()[sub_nid].var);
					    bit != bind_target.end())
						return self(
							self, orig_nid, bit->second, subst, is_select, sel_idx, depth - 1u
						);
				}

				std::uint64_t mkey = 0;
				const bool    can_memo = subst.empty() && !is_select;
				if (can_memo)
				{
					mkey = (static_cast<std::uint64_t>(orig_nid) << 32u)
					     | static_cast<std::uint64_t>(sub_nid);
					if (auto it = match_memo.find(mkey); it != match_memo.end())
						return it->second;
				}
				auto finish = [&](bool ok) -> bool
				{
					if (can_memo)
						match_memo[mkey] = ok;
					return ok;
				};

				const SmtExpr& oe = orig.Exprs()[orig_nid];
				const SmtExpr& se = sub.Exprs()[sub_nid];

				// ---- Mode A: Array select evaluation `select(orig_nid, sel_idx)` ----
				if (is_select)
				{
					if (oe.kind == SmtExprKind::ArrayConst)
						return self(self, oe.a, sub_nid, subst, false, 0u, depth - 1u);
					if (oe.kind == SmtExprKind::ArrayStore)
					{
						// `lb_ite` folds `t == e` -> `t`, and `lb_eq(x, x)` folds to `BoolConst(true)`!
						if (se.kind == SmtExprKind::Ite)
						{
							const SmtExpr& ce = sub.Exprs()[se.a];
							bool           cond_ok = false;
							if (ce.kind == SmtExprKind::BoolConst && ce.bool_val)
							{
								cond_ok = self(self, oe.b, sel_idx, subst, false, 0u, depth - 1u);
							}
							else if (ce.kind == SmtExprKind::Eq)
							{
								const bool match_k0 =
									sub_nodes_equiv(sub_nodes_equiv, ce.a, sel_idx, 16u)
									&& self(self, oe.b, ce.b, subst, false, 0u, depth - 1u);
								const bool match_k1 =
									sub_nodes_equiv(sub_nodes_equiv, ce.b, sel_idx, 16u)
									&& self(self, oe.b, ce.a, subst, false, 0u, depth - 1u);
								cond_ok = match_k0 || match_k1;
							}
							if (cond_ok
							    && self(self, oe.c, se.b, subst, false, 0u, depth - 1u)
							    && self(self, oe.a, se.c, subst, true, sel_idx, depth - 1u))
								return true;
						}
						// Folded case (`val == select(base, sel_idx)`):
						return self(self, oe.c, sub_nid, subst, false, 0u, depth - 1u)
						    && self(self, oe.a, sub_nid, subst, true, sel_idx, depth - 1u);
					}
					if (oe.kind == SmtExprKind::Ite)
					{
						if (se.kind == SmtExprKind::Ite)
						{
							if (self(self, oe.a, se.a, subst, false, 0u, depth - 1u)
							    && self(self, oe.b, se.b, subst, true, sel_idx, depth - 1u)
							    && self(self, oe.c, se.c, subst, true, sel_idx, depth - 1u))
								return true;
						}
						return self(self, oe.b, sub_nid, subst, true, sel_idx, depth - 1u)
						    && self(self, oe.c, sub_nid, subst, true, sel_idx, depth - 1u);
					}
					if (oe.kind == SmtExprKind::Var)
					{
						if (se.kind != SmtExprKind::Var)
							return false;
						const SmtUfOriginRec& o = uw.lvar_origins[se.var];
						if (o.kind != 3u || o.b != oe.var)
							return false;
						const SmtUfBaseReadRec& br = uw.base_reads[o.a];
						return sub_nodes_equiv(sub_nodes_equiv, br.idx_lnode, sel_idx, 16u);
					}
					return false;
				}

				// ---- Mode B: Scalar node matching ----
				if (oe.kind == SmtExprKind::Var)
				{
					for (std::size_t i = subst.size(); i > 0u; --i)
					{
						if (subst[i - 1u].first == oe.var)
							return finish(
								sub_nodes_equiv(sub_nodes_equiv, subst[i - 1u].second, sub_nid, 16u)
							);
					}
					return finish(
						se.kind == SmtExprKind::Var && oe.var < orig_var_to_lvar.size()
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
					// Extract candidate `sel_idx` from the lowered `sub_nid`!
					// Collect candidate index expressions directly from `sub_nid`:
					// - If `oe.a` is `ArrayConst`, `sel_idx` is unused (`0`).
					// - Otherwise walk base_reads / Store ITE conditions appearing in `sub_nid`.
					if (orig.Exprs()[oe.a].kind == SmtExprKind::ArrayConst)
						return finish(
							self(self, orig.Exprs()[oe.a].a, sub_nid, subst, false, 0u, depth - 1u)
						);
					std::vector<SmtExprId> cand_idxs;
					// Collect all candidate index nodes from `base_reads` and `sub_nid`'s ITE conditions
					auto collect_cands = [&](const auto& cself, SmtExprId nid, unsigned cd) -> void
					{
						if (cd == 0u || nid >= sub.Exprs().size() || cand_idxs.size() >= 16u)
							return;
						const SmtExpr& n = sub.Exprs()[nid];
						if (n.kind == SmtExprKind::Var)
						{
							const SmtUfOriginRec& o = uw.lvar_origins[n.var];
							if (o.kind == 3u)
								cand_idxs.push_back(uw.base_reads[o.a].idx_lnode);
							else if (auto bit = bind_target.find(n.var); bit != bind_target.end())
								cself(cself, bit->second, cd - 1u);
						}
						else if (n.kind == SmtExprKind::Ite)
						{
							const SmtExpr& ce = sub.Exprs()[n.a];
							if (ce.kind == SmtExprKind::Eq)
							{
								cand_idxs.push_back(ce.a);
								cand_idxs.push_back(ce.b);
							}
							cself(cself, n.c, cd - 1u);
						}
					};
					collect_cands(collect_cands, sub_nid, 24u);
					for (SmtExprId cidx: cand_idxs)
					{
						if (self(self, oe.b, cidx, subst, false, 0u, depth - 1u)
						    && self(self, oe.a, sub_nid, subst, true, cidx, depth - 1u))
							return finish(true);
					}
					// Fallback when `lb_eq(idx, idx)` folded to `BoolConst(true)` or `lb_ite` folded:
					// locate any lowered node matching `oe.b` directly!
					for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
					{
						if (self(self, oe.b, sn, subst, false, 0u, depth - 1u)
						    && self(self, oe.a, sub_nid, subst, true, sn, depth - 1u))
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
						// Match arg_lvars[p] (either its bind target or the Var itself) against oe.args[p]!
						const std::uint32_t alv = ua.arg_lvars[p];
						if (auto bit = bind_target.find(alv); bit != bind_target.end())
						{
							if (!self(self, oe.args[p], bit->second, subst, false, 0u, depth - 1u))
								return finish(false);
						}
						else
						{
							// Find a Var node for `alv` or match `oe.args[p]` directly as Var!
							const SmtExpr& ae = orig.Exprs()[oe.args[p]];
							bool           ok = false;
							if (ae.kind == SmtExprKind::Var)
							{
								for (std::size_t si = subst.size(); si > 0u; --si)
									if (subst[si - 1u].first == ae.var)
									{
										const SmtExpr& sv = sub.Exprs()[subst[si - 1u].second];
										ok = (sv.kind == SmtExprKind::Var && sv.var == alv);
										break;
									}
								if (!ok && ae.var < orig_var_to_lvar.size()
								    && orig_var_to_lvar[ae.var] == alv)
									ok = true;
							}
							if (!ok)
							{
								// Check if any sub node is Var(alv) and matches oe.args[p] (e.g. BaseRead / UfApp)
								for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
									if (sub.Exprs()[sn].kind == SmtExprKind::Var
									    && sub.Exprs()[sn].var == alv)
									{
										ok = self(self, oe.args[p], sn, subst, false, 0u, depth - 1u);
										break;
									}
							}
							if (!ok)
								return finish(false);
						}
					}
					return finish(true);
				}
				if (oe.kind == SmtExprKind::ForallRange)
				{
					// Small constant inline ForallRange unrolling!
					const SmtExpr& lo_e = orig.Exprs()[oe.a];
					const SmtExpr& hi_e = orig.Exprs()[oe.b];
					if (lo_e.kind != SmtExprKind::IntConst || hi_e.kind != SmtExprKind::IntConst)
						return finish(false);
					if (hi_e.int_value <= lo_e.int_value)
						return finish(se.kind == SmtExprKind::BoolConst && se.bool_val);
					// Overflow-free span check: `hi - lo <= 32` without signed i128 UB.
					if (lo_e.int_value > std::numeric_limits<SmtInt128>::max() - 32
					    || hi_e.int_value > lo_e.int_value + 32)
						return finish(false);
					// Flatten top-level conjunction body of `oe.c` (handles `P(i) && Q(i)` and
					// constant `true` bodies) with explicit DAG visit budget.
					std::vector<SmtExprId> body_atoms;
					bool                   body_ok = true;
					{
						std::unordered_set<SmtExprId> seen;
						std::vector<SmtExprId>        stk = {oe.c};
						std::size_t                   visits = 0u;
						while (!stk.empty())
						{
							const SmtExprId cur = stk.back();
							stk.pop_back();
							if (++visits > 512u || cur >= orig.Exprs().size())
							{
								body_ok = false;
								break;
							}
							if (!seen.insert(cur).second)
								continue;
							const SmtExpr& ce = orig.Exprs()[cur];
							if (ce.kind == SmtExprKind::And)
							{
								stk.push_back(ce.b);
								stk.push_back(ce.a);
							}
							else if (!(ce.kind == SmtExprKind::BoolConst && ce.bool_val))
								body_atoms.push_back(cur);
						}
					}
					if (!body_ok)
						return finish(false);
					// Flatten conjunction DAG in `sub_nid` into deduplicated leaves with an
					// explicit visit budget (prevents exponential expansion on shared `D && D`
					// DAGs) and verify BOTH directions:
					//   1. Every k in [lo, hi) and every body atom matches a conjunct leaf.
					//   2. Every non-`true` conjunct leaf matches some (k, body atom).
					std::vector<SmtExprId> conj_leaves;
					bool                   flat_ok = true;
					{
						std::unordered_set<SmtExprId> seen;
						std::vector<SmtExprId>        stk = {sub_nid};
						std::size_t                   visits = 0u;
						while (!stk.empty())
						{
							const SmtExprId cur = stk.back();
							stk.pop_back();
							if (++visits > 2048u || cur >= sub.Exprs().size())
							{
								flat_ok = false;
								break;
							}
							if (!seen.insert(cur).second)
								continue;
							const SmtExpr& ce = sub.Exprs()[cur];
							if (ce.kind == SmtExprKind::And)
							{
								stk.push_back(ce.b);
								stk.push_back(ce.a);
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
					std::vector<bool> leaf_matched(conj_leaves.size(), false);
					for (SmtInt128 k = lo_e.int_value; k < hi_e.int_value; ++k)
					{
						SmtExprId knode = kInvalidSmtExpr;
						for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
							if (sub.Exprs()[sn].kind == SmtExprKind::IntConst
							    && sub.Exprs()[sn].int_value == k)
							{
								knode = sn;
								break;
							}
						if (knode == kInvalidSmtExpr)
							return finish(false);
						SubstMap csubst = subst;
						csubst.emplace_back(oe.var, knode);
						for (SmtExprId ba: body_atoms)
						{
							bool matched_ba = false;
							for (std::size_t li = 0; li < conj_leaves.size(); ++li)
								if (self(self, ba, conj_leaves[li], csubst, false, 0u, depth - 1u))
								{
									matched_ba       = true;
									leaf_matched[li] = true;
								}
							if (!matched_ba)
								return finish(false);
						}
					}
					for (std::size_t li = 0; li < conj_leaves.size(); ++li)
						if (!leaf_matched[li])
							return finish(false);
					return finish(true);
				}
				if ((oe.kind == SmtExprKind::Eq || oe.kind == SmtExprKind::Ne)
				    && NodeSortKind(orig, oe.a) == SmtSortKind::Array)
				{
					// Extensional array equality / disequality!
					SmtExprId body = sub_nid;
					if (oe.kind == SmtExprKind::Ne)
					{
						if (oe.a == oe.b)
							return finish(se.kind == SmtExprKind::BoolConst && !se.bool_val);
						if (se.kind != SmtExprKind::Not)
							return finish(false);
						body = se.a;
					}
					else if (oe.a == oe.b)
						return finish(se.kind == SmtExprKind::BoolConst && se.bool_val);

					const SmtSortId asid = orig.ExprSort(oe.a);
					const SmtSortId isid = orig.Sorts()[asid].param0;
					const SmtSort&  is   = orig.Sorts()[isid];
					const bool      finite_dom =
						(is.kind == SmtSortKind::Bool)
						|| (is.kind == SmtSortKind::BitVec && is.param0 >= 1u && is.param0 <= 4u);

					// Flatten `body` into deduplicated conjuncts (ignoring `BoolConst(true)`),
					// failing closed on explicit DAG visit budget (prevents exponential blowup).
					std::vector<SmtExprId> conjuncts;
					bool                   flat_ok = true;
					{
						std::unordered_set<SmtExprId> seen;
						std::vector<SmtExprId>        stk = {body};
						std::size_t                   visits = 0u;
						while (!stk.empty())
						{
							const SmtExprId cur = stk.back();
							stk.pop_back();
							if (++visits > 2048u || cur >= sub.Exprs().size())
							{
								flat_ok = false;
								break;
							}
							if (!seen.insert(cur).second)
								continue;
							if (sub.Exprs()[cur].kind == SmtExprKind::And)
							{
								stk.push_back(sub.Exprs()[cur].b);
								stk.push_back(sub.Exprs()[cur].a);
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

					std::set<std::uint32_t> covered_finite;
					bool                    has_valid_ext_witness = false;
					const SmtExpr&          la                    = orig.Exprs()[oe.a];
					const SmtExpr&          ra                    = orig.Exprs()[oe.b];
					const std::uint32_t     lk =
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
						// Find the index node `k_l` used in `ce.a` & `ce.b`!
						std::vector<SmtExprId> k_cands;
						auto gather_k = [&](const auto& gself, SmtExprId sn, unsigned gd) -> void
						{
							if (gd == 0u || sn >= sub.Exprs().size() || k_cands.size() >= 16u)
								return;
							const SmtExpr& e = sub.Exprs()[sn];
							if (e.kind == SmtExprKind::Var)
							{
								const SmtUfOriginRec& o = uw.lvar_origins[e.var];
								if (o.kind == 3u)
									k_cands.push_back(uw.base_reads[o.a].idx_lnode);
								else if (auto bit = bind_target.find(e.var);
								         bit != bind_target.end())
									gself(gself, bit->second, gd - 1u);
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
							for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
							{
								const SmtExpr& ke = sub.Exprs()[sn];
								if ((is.kind == SmtSortKind::Bool
								     && ke.kind == SmtExprKind::BoolConst)
								    || (is.kind == SmtSortKind::BitVec
								        && ke.kind == SmtExprKind::BvConst
								        && ke.bit_width == is.param0))
									k_cands.push_back(sn);
							}
						}
						// If both sides are ArrayConst, any index works (`0`).
						if (k_cands.empty())
							k_cands.push_back(0u);
						bool ok_cj = false;
						for (SmtExprId kl: k_cands)
						{
							const bool m0 =
								self(self, oe.a, ce.a, subst, true, kl, depth - 1u)
								&& self(self, oe.b, ce.b, subst, true, kl, depth - 1u);
							const bool m1 =
								!m0 && self(self, oe.a, ce.b, subst, true, kl, depth - 1u)
								&& self(self, oe.b, ce.a, subst, true, kl, depth - 1u);
							if (m0 || m1)
							{
								ok_cj = true;
								if (kl < sub.Exprs().size())
								{
									const SmtExpr& ke = sub.Exprs()[kl];
									if (finite_dom)
									{
										if (is.kind == SmtSortKind::Bool
										    && ke.kind == SmtExprKind::BoolConst)
											covered_finite.insert(ke.bool_val ? 1u : 0u);
										else if (is.kind == SmtSortKind::BitVec
										         && ke.kind == SmtExprKind::BvConst)
											covered_finite.insert(
												static_cast<std::uint32_t>(ke.bv_value)
											);
									}
									if (subst.empty() && ke.kind == SmtExprKind::Var)
									{
										if (auto eit = ext_pair_key_map.find(ke.var);
										    eit != ext_pair_key_map.end()
										    && eit->second == pair_key)
											has_valid_ext_witness = true;
									}
								}
								break;
							}
						}
						if (!ok_cj)
							return finish(false);
					}
					if (finite_dom)
					{
						const std::size_t dom =
							(is.kind == SmtSortKind::Bool) ? 2u : (std::size_t{1} << is.param0);
						// Check if any missing finite domain point `k` folded via `lb_eq(v, v) -> true`!
						for (std::uint32_t k = 0; k < dom; ++k)
						{
							if (covered_finite.count(k) != 0u)
								continue;
							for (SmtExprId kn = 0; kn < sub.Exprs().size(); ++kn)
							{
								const SmtExpr& ke = sub.Exprs()[kn];
								const bool     is_k =
									(is.kind == SmtSortKind::Bool
									 && ke.kind == SmtExprKind::BoolConst
									 && ke.bool_val == (k != 0u))
									|| (is.kind == SmtSortKind::BitVec
									    && ke.kind == SmtExprKind::BvConst
									    && ke.bit_width == is.param0 && ke.bv_value == k);
								if (!is_k)
									continue;
								for (SmtExprId valn = 0; valn < sub.Exprs().size(); ++valn)
									if (self(self, oe.a, valn, subst, true, kn, depth - 1u)
									    && self(self, oe.b, valn, subst, true, kn, depth - 1u))
									{
										covered_finite.insert(k);
										break;
									}
								if (covered_finite.count(k) != 0u)
									break;
							}
						}
						if (conjuncts.empty() && orig.Exprs()[oe.a].kind == SmtExprKind::ArrayConst
						    && orig.Exprs()[oe.b].kind == SmtExprKind::ArrayConst
						    && ExprsStructEqual(orig, orig.Exprs()[oe.a].a, orig.Exprs()[oe.b].a, 12u))
							return finish(true);
						if (covered_finite.size() == dom)
							return finish(true);
					}
					if (!has_valid_ext_witness && subst.empty())
					{
						for (const auto& [wlv, pk]: ext_pair_key_map)
						{
							if (pk != pair_key)
								continue;
							for (SmtExprId wn = 0; wn < sub.Exprs().size(); ++wn)
								if (sub.Exprs()[wn].kind == SmtExprKind::Var
								    && sub.Exprs()[wn].var == wlv)
								{
									for (SmtExprId valn = 0; valn < sub.Exprs().size(); ++valn)
										if (self(self, oe.a, valn, subst, true, wn, depth - 1u)
										    && self(self, oe.b, valn, subst, true, wn, depth - 1u))
										{
											has_valid_ext_witness = true;
											break;
										}
									break;
								}
							if (has_valid_ext_witness)
								break;
						}
					}
					if (has_valid_ext_witness)
						return finish(true);
					return finish(false);
				}

				// Standard scalar operation (matching opcode, payload, and children!).
				// Note: `lb_eq(a, a)` folds to `BoolConst(true)` and `lb_ite(c, t, t)` folds to `t`!
				if (oe.kind == SmtExprKind::Eq && se.kind == SmtExprKind::BoolConst && se.bool_val)
				{
					// Accept folded `Eq(x, y) -> true` ONLY if `x` and `y` lower to the SAME sub node!
					for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
						if (self(self, oe.a, sn, subst, false, 0u, depth - 1u)
						    && self(self, oe.b, sn, subst, false, 0u, depth - 1u))
							return finish(true);
					return finish(false);
				}
				if (oe.kind == SmtExprKind::Ite && se.kind != SmtExprKind::Ite)
				{
					return finish(
						self(self, oe.b, sub_nid, subst, false, 0u, depth - 1u)
						&& self(self, oe.c, sub_nid, subst, false, 0u, depth - 1u)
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
						(self(self, oe.a, se.a, subst, false, 0u, depth - 1u)
						 && self(self, oe.b, se.b, subst, false, 0u, depth - 1u))
						|| (self(self, oe.a, se.b, subst, false, 0u, depth - 1u)
						    && self(self, oe.b, se.a, subst, false, 0u, depth - 1u))
					);
				}
				if (oe.a != kInvalidSmtExpr && !self(self, oe.a, se.a, subst, false, 0u, depth - 1u))
					return finish(false);
				if (oe.b != kInvalidSmtExpr && !self(self, oe.b, se.b, subst, false, 0u, depth - 1u))
					return finish(false);
				if (oe.c != kInvalidSmtExpr && !self(self, oe.c, se.c, subst, false, 0u, depth - 1u))
					return finish(false);
				return finish(true);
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
					return sub_nodes_equiv(sub_nodes_equiv, x, y, 16u);
				if (e.kind != SmtExprKind::Eq)
					return false;
				return (sub_nodes_equiv(sub_nodes_equiv, e.a, x, 16u)
				        && sub_nodes_equiv(sub_nodes_equiv, e.b, y, 16u))
				    || (sub_nodes_equiv(sub_nodes_equiv, e.a, y, 16u)
				        && sub_nodes_equiv(sub_nodes_equiv, e.b, x, 16u));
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

			for (SmtExprId sp: sub.Premises())
			{
				bool ok_prem = false;
				const SmtExpr& pe = sub.Exprs()[sp];

				// Rule 1: `UF_ORIG_BIND` definition `lv == target`
				if (pe.kind == SmtExprKind::Eq)
				{
					const SmtExpr& ea = sub.Exprs()[pe.a];
					const SmtExpr& eb = sub.Exprs()[pe.b];
					if (ea.kind == SmtExprKind::Var)
						if (auto it = bind_target.find(ea.var);
						    it != bind_target.end() && is_var_eq_node(sp, ea.var, it->second))
							ok_prem = true;
					if (!ok_prem && eb.kind == SmtExprKind::Var)
						if (auto it = bind_target.find(eb.var);
						    it != bind_target.end() && is_var_eq_node(sp, eb.var, it->second))
							ok_prem = true;
				}

				// Rule 2: Base-read Ackermann congruence `(idx_i == idx_j) => (val_i == val_j)`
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
						// Rule 3: UF Ackermann congruence `(AND_p arg_i[p] == arg_j[p]) => (res_i == res_j)`
						if (!ok_prem && o0.kind == 4u && o1.kind == 4u && o0.b == o1.b)
						{
							const auto& ua0 = uw.uf_apps[o0.a];
							const auto& ua1 = uw.uf_apps[o1.a];
							if (ua0.arg_lvars.size() == ua1.arg_lvars.size())
							{
								std::vector<SmtExprId> conds;
								{
									std::unordered_set<SmtExprId> seen;
									std::vector<SmtExprId>        stk = {pe.a};
									std::size_t                   visits = 0u;
									while (!stk.empty() && visits < 1024u)
									{
										const SmtExprId cur = stk.back();
										stk.pop_back();
										++visits;
										if (cur >= sub.Exprs().size() || !seen.insert(cur).second)
											continue;
										if (sub.Exprs()[cur].kind == SmtExprKind::And)
										{
											stk.push_back(sub.Exprs()[cur].b);
											stk.push_back(sub.Exprs()[cur].a);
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
					    && match_expr(match_expr, ge.a, pe.a, empty_subst, false, 0u, 48u))
						ok_prem = true;
					else if (pe.kind == SmtExprKind::Lt
					         && sub.Exprs()[pe.a].kind == SmtExprKind::Var
					         && sub.Exprs()[pe.a].var == skolem_lvar
					         && match_expr(match_expr, ge.b, pe.b, empty_subst, false, 0u, 48u))
						ok_prem = true;
				}

				// Rule 5 & 6: Direct lowered original premise OR `ForallRange` premise unroll/trigger!
				if (!ok_prem)
				{
					for (SmtExprId op: orig.Premises())
					{
						const SmtExpr& ope = orig.Exprs()[op];
						if (ope.kind == SmtExprKind::ForallRange)
						{
							// 6a: Guarded trigger `(lo <= tv && tv < hi) => body[tv]`
							if (pe.kind == SmtExprKind::Implies
							    && sub.Exprs()[pe.a].kind == SmtExprKind::And)
							{
								const SmtExpr& ga = sub.Exprs()[pe.a];
								auto try_guard = [&](SmtExprId n_lo, SmtExprId n_hi) -> bool
								{
									const SmtExpr& elo = sub.Exprs()[n_lo];
									const SmtExpr& ehi = sub.Exprs()[n_hi];
									if (elo.kind != SmtExprKind::Le || ehi.kind != SmtExprKind::Lt)
										return false;
									if (NodeSortKind(sub, elo.b) != SmtSortKind::Int)
										return false;
									if (!sub_nodes_equiv(sub_nodes_equiv, elo.b, ehi.a, 16u))
										return false;
									if (!match_expr(
											match_expr, ope.a, elo.a, empty_subst, false, 0u, 48u
										)
									    || !match_expr(
											match_expr, ope.b, ehi.b, empty_subst, false, 0u, 48u
										))
										return false;
									const SubstMap tsub = {{ope.var, elo.b}};
									return match_expr(
										match_expr, ope.c, pe.b, tsub, false, 0u, 48u
									);
								};
								if (try_guard(ga.a, ga.b) || try_guard(ga.b, ga.a))
								{
									ok_prem = true;
									break;
								}
							}
							// 6b: Constant-range unroll `body[k]` for constant `lo <= k < hi`
							// (overflow-free `hi - lo <= 64` check).
							const SmtExpr& lo_e = orig.Exprs()[ope.a];
							const SmtExpr& hi_e = orig.Exprs()[ope.b];
							if (lo_e.kind == SmtExprKind::IntConst
							    && hi_e.kind == SmtExprKind::IntConst
							    && hi_e.int_value > lo_e.int_value
							    && lo_e.int_value <= std::numeric_limits<SmtInt128>::max() - 64
							    && hi_e.int_value <= lo_e.int_value + 64)
							{
								for (SmtInt128 k = lo_e.int_value; k < hi_e.int_value; ++k)
								{
									SmtExprId knode = kInvalidSmtExpr;
									for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
										if (sub.Exprs()[sn].kind == SmtExprKind::IntConst
										    && sub.Exprs()[sn].int_value == k)
										{
											knode = sn;
											break;
										}
									if (knode != kInvalidSmtExpr)
									{
										const SubstMap usub = {{ope.var, knode}};
										if (match_expr(match_expr, ope.c, sp, usub, false, 0u, 48u))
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
						if (match_expr(match_expr, op, sp, empty_subst, false, 0u, 48u))
						{
							ok_prem = true;
							break;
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
				SmtExprId sk_node = kInvalidSmtExpr;
				for (SmtExprId sn = 0; sn < sub.Exprs().size(); ++sn)
					if (sub.Exprs()[sn].kind == SmtExprKind::Var && sub.Exprs()[sn].var == skolem_lvar)
					{
						sk_node = sn;
						break;
					}
				if (sk_node != kInvalidSmtExpr)
				{
					const SubstMap gsub = {{skolem_bvar, sk_node}};
					ok_goal = match_expr(
						match_expr, orig.Exprs()[orig.Goal()].c, sub.Goal(), gsub, false, 0u, 48u
					);
				}
			}
			else
			{
				ok_goal = match_expr(match_expr, orig.Goal(), sub.Goal(), empty_subst, false, 0u, 48u);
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
		(void)canonical_vars;
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeToWireQuery(query, expected_vc_hash, canon, cv, error_out))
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
		(void)canonical_vars;
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeToWireQuery(query, expected_vc_hash, canon, cv, error_out))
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
		(void)canonical_vars;
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeToWireQuery(query, expected_vc_hash, canon, cv, error_out))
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
		(void)canonical_vars;
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeToWireQuery(query, expected_vc_hash, canon, cv, error_out))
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
		(void)canonical_vars;
		SmtQuery              canon;
		std::vector<SmtVarId> cv;
		if (!CanonicalizeToWireQuery(query, expected_vc_hash, canon, cv, error_out))
			return false;

		const SmtQuery* target_query = &canon;
		SmtQuery        decoded_sub;
		if (reply.uf_wrapper.has_value())
		{
			std::vector<SmtVarId> sub_cv;
			std::uint64_t         sub_hash = 0;
			if (!DecodeSmtQueryWire(
					reply.uf_wrapper->sub_query_bytes.data(),
					reply.uf_wrapper->sub_query_bytes.size(),
					decoded_sub,
					sub_cv,
					sub_hash,
					error_out
				))
				return false;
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
			if (!reply.rup_proof.has_value())
			{
				error_out = "SMT proof checker: TrivialConst binding missing RUP certificate";
				return false;
			}
			bool trivially_unsat = false;
			const SmtExpr& ge    = target_query->Exprs()[target_query->Goal()];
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
			if (!reply.rup_proof.has_value())
			{
				error_out = "SMT proof checker: BoolTseitin binding missing RUP certificate";
				return false;
			}
			return VerifyBoolRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::BvAig)
		{
			if (!reply.rup_proof.has_value())
			{
				error_out = "SMT proof checker: BvAig binding missing RUP certificate";
				return false;
			}
			return VerifyBvRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, reply.proof_binding, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::IntViaBv)
		{
			if (!reply.rup_proof.has_value())
			{
				error_out = "SMT proof checker: IntViaBv binding missing RUP certificate";
				return false;
			}
			return VerifyIntViaBvRupOnCanonQuery(
				*target_query, expected_vc_hash, *reply.rup_proof, reply.proof_binding, error_out
			);
		}
		if (reply.proof_binding.kind == SmtProofBindingKind::LiaFarkas)
		{
			if (!reply.farkas_proof.has_value())
			{
				error_out = "SMT proof checker: LiaFarkas binding missing Farkas certificate";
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
