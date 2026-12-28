#include "SmtSolver.h"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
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
			return decl.is_bool || !decl.is_signed
			    || (decl.bit_width > 0 && decl.bit_width <= 126);
		}

		bool VarHasBoundedMax(const SmtVarDecl& decl)
		{
			return decl.is_bool || (decl.bit_width > 0 && decl.bit_width <= 126);
		}

		SmtInt128 VarMinValue(const SmtVarDecl& decl)
		{
			if (decl.is_bool)
				return 0;
			if (!decl.is_signed)
				return 0;
			if (decl.bit_width == 0 || decl.bit_width >= 127)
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
			if (decl.bit_width == 0 || decl.bit_width >= 127)
				return kInt128Max;
			return (SmtInt128{1} << (decl.bit_width - 1)) - 1;
		}

		// =========================================================================
		// Exact bounded-precision integer & rational arithmetic (zero UB, <=512 bits)
		// =========================================================================

		struct BigInt
		{
			static constexpr std::size_t kMaxLimbs = 16;  // 512 bits

			bool                       neg = false;
			std::vector<std::uint32_t> limbs;  // little-endian base 2^32

			void Normalize()
			{
				while (!limbs.empty() && limbs.back() == 0)
					limbs.pop_back();
				if (limbs.empty())
					neg = false;
			}

			bool IsZero() const { return limbs.empty(); }
			bool IsOne() const { return !neg && limbs.size() == 1 && limbs[0] == 1; }
			bool IsNeg() const { return neg && !limbs.empty(); }

			static BigInt Zero() { return BigInt{}; }
			static BigInt One()
			{
				BigInt r;
				r.limbs.push_back(1);
				return r;
			}

			static BigInt FromInt128(SmtInt128 v)
			{
				BigInt r;
				if (v == 0)
					return r;
				SmtUInt128 mag = 0;
				if (v < 0)
				{
					r.neg = true;
					mag   = SmtUInt128{0} - static_cast<SmtUInt128>(v);
				}
				else
					mag = static_cast<SmtUInt128>(v);
				while (mag != 0)
				{
					r.limbs.push_back(static_cast<std::uint32_t>(mag & 0xffffffffULL));
					mag >>= 32;
				}
				return r;
			}

			std::optional<SmtInt128> ToInt128() const
			{
				if (limbs.size() > 4)
					return std::nullopt;
				SmtUInt128 mag = 0;
				for (std::size_t i = limbs.size(); i > 0; --i)
					mag = (mag << 32) | limbs[i - 1];
				if (!neg)
				{
					if (mag > static_cast<SmtUInt128>(kInt128Max))
						return std::nullopt;
					return static_cast<SmtInt128>(mag);
				}
				const SmtUInt128 min_mag = SmtUInt128{1} << 127;
				if (mag > min_mag)
					return std::nullopt;
				if (mag == min_mag)
					return kInt128Min;
				return -static_cast<SmtInt128>(mag);
			}

			BigInt Negated() const
			{
				BigInt r = *this;
				if (!r.IsZero())
					r.neg = !r.neg;
				return r;
			}

			BigInt Abs() const
			{
				BigInt r = *this;
				r.neg    = false;
				return r;
			}

			static int CmpAbs(const BigInt& a, const BigInt& b)
			{
				if (a.limbs.size() != b.limbs.size())
					return a.limbs.size() < b.limbs.size() ? -1 : 1;
				for (std::size_t i = a.limbs.size(); i > 0; --i)
					if (a.limbs[i - 1] != b.limbs[i - 1])
						return a.limbs[i - 1] < b.limbs[i - 1] ? -1 : 1;
				return 0;
			}

			static int Cmp(const BigInt& a, const BigInt& b)
			{
				if (a.neg != b.neg)
					return a.neg ? -1 : 1;
				const int c = CmpAbs(a, b);
				return a.neg ? -c : c;
			}

			static BigInt AddAbs(const BigInt& a, const BigInt& b, bool& overflow)
			{
				const std::size_t n = std::max(a.limbs.size(), b.limbs.size());
				BigInt            r;
				r.limbs.resize(n, 0);
				std::uint64_t carry = 0;
				for (std::size_t i = 0; i < n; ++i)
				{
					const std::uint64_t av  = i < a.limbs.size() ? a.limbs[i] : 0;
					const std::uint64_t bv  = i < b.limbs.size() ? b.limbs[i] : 0;
					const std::uint64_t sum = av + bv + carry;
					r.limbs[i]              = static_cast<std::uint32_t>(sum & 0xffffffffULL);
					carry                   = sum >> 32;
				}
				if (carry != 0)
					r.limbs.push_back(static_cast<std::uint32_t>(carry));
				r.Normalize();
				if (r.limbs.size() > kMaxLimbs)
				{
					overflow = true;
					return Zero();
				}
				return r;
			}

			// Assumes |a| >= |b|.
			static BigInt SubAbs(const BigInt& a, const BigInt& b)
			{
				BigInt r;
				r.limbs.resize(a.limbs.size(), 0);
				std::int64_t borrow = 0;
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					const std::int64_t av   = static_cast<std::int64_t>(a.limbs[i]);
					const std::int64_t bv   = i < b.limbs.size() ? static_cast<std::int64_t>(b.limbs[i]) : 0;
					std::int64_t       diff = av - bv - borrow;
					if (diff < 0)
					{
						diff  += (std::int64_t{1} << 32);
						borrow = 1;
					}
					else
						borrow = 0;
					r.limbs[i] = static_cast<std::uint32_t>(diff);
				}
				r.Normalize();
				return r;
			}

			static BigInt Add(const BigInt& a, const BigInt& b, bool& overflow)
			{
				if (a.IsZero())
					return b;
				if (b.IsZero())
					return a;
				if (a.neg == b.neg)
				{
					BigInt r = AddAbs(a, b, overflow);
					if (!r.IsZero())
						r.neg = a.neg;
					return r;
				}
				const int c = CmpAbs(a, b);
				if (c == 0)
					return Zero();
				if (c > 0)
				{
					BigInt r = SubAbs(a, b);
					r.neg    = a.neg;
					return r;
				}
				BigInt r = SubAbs(b, a);
				r.neg    = b.neg;
				return r;
			}

			static BigInt Sub(const BigInt& a, const BigInt& b, bool& overflow)
			{
				return Add(a, b.Negated(), overflow);
			}

			static BigInt Mul(const BigInt& a, const BigInt& b, bool& overflow)
			{
				if (a.IsZero() || b.IsZero())
					return Zero();
				if (a.limbs.size() + b.limbs.size() > kMaxLimbs + 1)
				{
					overflow = true;
					return Zero();
				}
				BigInt r;
				r.limbs.assign(a.limbs.size() + b.limbs.size(), 0);
				for (std::size_t i = 0; i < a.limbs.size(); ++i)
				{
					std::uint64_t carry = 0;
					for (std::size_t j = 0; j < b.limbs.size(); ++j)
					{
						const std::uint64_t cur =
							static_cast<std::uint64_t>(a.limbs[i]) * b.limbs[j]
							+ r.limbs[i + j] + carry;
						r.limbs[i + j] = static_cast<std::uint32_t>(cur & 0xffffffffULL);
						carry          = cur >> 32;
					}
					r.limbs[i + b.limbs.size()] = static_cast<std::uint32_t>(carry);
				}
				r.Normalize();
				if (r.limbs.size() > kMaxLimbs)
				{
					overflow = true;
					return Zero();
				}
				if (!r.IsZero())
					r.neg = (a.neg != b.neg);
				return r;
			}

			static std::size_t BitLength(const BigInt& a)
			{
				if (a.IsZero())
					return 0;
				std::uint32_t top  = a.limbs.back();
				std::size_t   bits = (a.limbs.size() - 1) * 32;
				while (top != 0)
				{
					++bits;
					top >>= 1;
				}
				return bits;
			}

			bool GetBit(std::size_t bit) const
			{
				const std::size_t limb = bit / 32;
				if (limb >= limbs.size())
					return false;
				return ((limbs[limb] >> (bit % 32)) & 1u) != 0;
			}

			void SetBit(std::size_t bit)
			{
				const std::size_t limb = bit / 32;
				if (limb >= limbs.size())
					limbs.resize(limb + 1, 0);
				limbs[limb] |= (std::uint32_t{1} << (bit % 32));
			}

			void ShiftLeft1()
			{
				if (limbs.empty())
					return;
				std::uint32_t carry = 0;
				for (std::uint32_t& limb: limbs)
				{
					const std::uint32_t next_carry = limb >> 31;
					limb                           = (limb << 1) | carry;
					carry                          = next_carry;
				}
				if (carry != 0)
					limbs.push_back(carry);
			}

			// Exact unsigned division: |a| = q * |b| + r, 0 <= r < |b|.
			static std::pair<BigInt, BigInt> DivModAbs(const BigInt& a, const BigInt& b)
			{
				if (b.IsZero() || CmpAbs(a, b) < 0)
					return {Zero(), a.Abs()};
				if (b.IsOne())
					return {a.Abs(), Zero()};
				// Fast path when both fit in 64 bits.
				if (a.limbs.size() <= 2 && b.limbs.size() <= 2)
				{
					const std::uint64_t av =
						a.limbs[0] | (a.limbs.size() == 2 ? (std::uint64_t{a.limbs[1]} << 32) : 0);
					const std::uint64_t bv =
						b.limbs[0] | (b.limbs.size() == 2 ? (std::uint64_t{b.limbs[1]} << 32) : 0);
					return {
						FromInt128(static_cast<SmtInt128>(av / bv)),
						FromInt128(static_cast<SmtInt128>(av % bv))
					};
				}
				BigInt            q;
				BigInt            r;
				const std::size_t bits = BitLength(a);
				for (std::size_t i = bits; i > 0; --i)
				{
					r.ShiftLeft1();
					if (a.GetBit(i - 1))
					{
						if (r.limbs.empty())
							r.limbs.push_back(1);
						else
							r.limbs[0] |= 1u;
					}
					if (CmpAbs(r, b) >= 0)
					{
						r = SubAbs(r, b);
						q.SetBit(i - 1);
					}
				}
				q.Normalize();
				r.Normalize();
				return {std::move(q), std::move(r)};
			}

			static BigInt Gcd(BigInt a, BigInt b)
			{
				a.neg = false;
				b.neg = false;
				while (!b.IsZero())
				{
					BigInt r = DivModAbs(a, b).second;
					a        = std::move(b);
					b        = std::move(r);
				}
				return a;
			}
		};

		struct BigRat
		{
			BigInt num;
			BigInt den = BigInt::One();

			static BigRat Zero() { return BigRat{}; }
			static BigRat FromInt(const BigInt& n)
			{
				BigRat r;
				r.num = n;
				r.den = BigInt::One();
				return r;
			}
			static BigRat FromInt128(SmtInt128 v) { return FromInt(BigInt::FromInt128(v)); }

			bool IsZero() const { return num.IsZero(); }
			bool IsInteger() const { return den.IsOne(); }

			void Normalize()
			{
				num.Normalize();
				den.Normalize();
				if (num.IsZero())
				{
					den = BigInt::One();
					return;
				}
				if (den.neg)
				{
					den.neg = false;
					num.neg = !num.neg;
				}
				if (den.IsOne())
					return;
				const BigInt g = BigInt::Gcd(num, den);
				if (!g.IsZero() && !g.IsOne())
				{
					const bool neg = num.neg;
					num            = BigInt::DivModAbs(num, g).first;
					num.neg        = neg && !num.IsZero();
					den            = BigInt::DivModAbs(den, g).first;
				}
			}

			BigRat Negated() const
			{
				BigRat r = *this;
				r.num    = r.num.Negated();
				return r;
			}

			static int Cmp(const BigRat& a, const BigRat& b, bool& overflow)
			{
				if (a.num.neg != b.num.neg)
					return a.num.neg ? -1 : 1;
				if (a.den.IsOne() && b.den.IsOne())
					return BigInt::Cmp(a.num, b.num);
				const BigInt lhs = BigInt::Mul(a.num, b.den, overflow);
				const BigInt rhs = BigInt::Mul(b.num, a.den, overflow);
				return BigInt::Cmp(lhs, rhs);
			}

			static BigRat Add(const BigRat& a, const BigRat& b, bool& overflow)
			{
				if (a.IsZero())
					return b;
				if (b.IsZero())
					return a;
				BigRat r;
				if (BigInt::Cmp(a.den, b.den) == 0)
				{
					r.num = BigInt::Add(a.num, b.num, overflow);
					r.den = a.den;
				}
				else
				{
					const BigInt ad = BigInt::Mul(a.num, b.den, overflow);
					const BigInt bc = BigInt::Mul(b.num, a.den, overflow);
					r.num           = BigInt::Add(ad, bc, overflow);
					r.den           = BigInt::Mul(a.den, b.den, overflow);
				}
				if (!overflow)
					r.Normalize();
				return r;
			}

			static BigRat Sub(const BigRat& a, const BigRat& b, bool& overflow)
			{
				return Add(a, b.Negated(), overflow);
			}

			static BigRat Mul(const BigRat& a, const BigRat& b, bool& overflow)
			{
				if (a.IsZero() || b.IsZero())
					return Zero();
				BigRat r;
				r.num = BigInt::Mul(a.num, b.num, overflow);
				r.den = BigInt::Mul(a.den, b.den, overflow);
				if (!overflow)
					r.Normalize();
				return r;
			}

			static BigRat Div(const BigRat& a, const BigRat& b, bool& overflow)
			{
				if (a.IsZero() || b.IsZero())
					return Zero();
				BigRat r;
				r.num = BigInt::Mul(a.num, b.den, overflow);
				r.den = BigInt::Mul(a.den, b.num, overflow);
				if (!overflow)
					r.Normalize();
				return r;
			}

			BigInt Floor(bool& overflow) const
			{
				if (den.IsOne())
					return num;
				auto [q, rem] = BigInt::DivModAbs(num, den);
				if (!num.neg)
					return q;
				q.neg = !q.IsZero();
				if (rem.IsZero())
					return q;
				return BigInt::Sub(q, BigInt::One(), overflow);
			}

			BigInt Ceil(bool& overflow) const
			{
				if (den.IsOne())
					return num;
				auto [q, rem] = BigInt::DivModAbs(num, den);
				if (num.neg)
				{
					q.neg = !q.IsZero();
					return q;
				}
				if (rem.IsZero())
					return q;
				return BigInt::Add(q, BigInt::One(), overflow);
			}
		};

		// =========================================================================
		// Dutertre-de Moura Simplex + Branch-and-Bound for QF_LIA
		// =========================================================================

		struct LinearConstraint
		{
			// sum(terms[i].second * x_{terms[i].first}) <= rhs
			std::vector<std::pair<std::uint32_t, BigInt>> terms;
			BigInt                                        rhs;
		};

		struct LinearProblem
		{
			static constexpr std::uint32_t kNoCid = std::numeric_limits<std::uint32_t>::max();

			std::uint32_t                        num_vars      = 0;
			std::uint32_t                        num_orig_vars = 0;
			std::vector<std::optional<BigInt>>   lower;
			std::vector<std::optional<BigInt>>   upper;
			std::vector<std::uint32_t>           lower_cid;
			std::vector<std::uint32_t>           upper_cid;
			std::vector<LinearConstraint>        constraints;
			std::vector<std::uint32_t>           row_cid;
			std::vector<KernelLinearConstraint>  audit_constraints;
			bool                                 unsat_early = false;
			std::optional<KernelFarkasLeaf>      early_farkas;

			static std::optional<KernelLinearConstraint> ToKernelConstraint(
				const LinearConstraint& c
			)
			{
				const auto rhs_128 = c.rhs.ToInt128();
				if (!rhs_128)
					return std::nullopt;
				KernelLinearConstraint out;
				out.rhs = *rhs_128;
				out.terms.reserve(c.terms.size());
				for (const auto& [v, coeff]: c.terms)
				{
					const auto c128 = coeff.ToInt128();
					if (!c128)
						return std::nullopt;
					out.terms.emplace_back(v, *c128);
				}
				return out;
			}

			std::uint32_t RecordAudit(KernelLinearConstraint klc)
			{
				const std::uint32_t id = static_cast<std::uint32_t>(audit_constraints.size());
				audit_constraints.push_back(std::move(klc));
				return id;
			}

			std::uint32_t AddAuxVar(
				std::optional<BigInt> lo = std::nullopt,
				std::optional<BigInt> hi = std::nullopt
			)
			{
				const std::uint32_t id = num_vars++;
				lower.push_back(std::move(lo));
				upper.push_back(std::move(hi));
				lower_cid.push_back(kNoCid);
				upper_cid.push_back(kNoCid);
				return id;
			}

			void TightenLower(std::uint32_t var, const BigInt& lo, std::uint32_t cid = kNoCid)
			{
				if (!lower[var] || BigInt::Cmp(lo, *lower[var]) > 0)
				{
					lower[var]     = lo;
					lower_cid[var] = cid;
				}
				if (lower[var] && upper[var] && BigInt::Cmp(*lower[var], *upper[var]) > 0)
				{
					unsat_early = true;
					if (!early_farkas && lower_cid[var] != kNoCid && upper_cid[var] != kNoCid)
						early_farkas = KernelFarkasLeaf{
							{{lower_cid[var], 1}, {upper_cid[var], 1}}
						};
				}
			}

			void TightenUpper(std::uint32_t var, const BigInt& hi, std::uint32_t cid = kNoCid)
			{
				if (!upper[var] || BigInt::Cmp(hi, *upper[var]) < 0)
				{
					upper[var]     = hi;
					upper_cid[var] = cid;
				}
				if (lower[var] && upper[var] && BigInt::Cmp(*lower[var], *upper[var]) > 0)
				{
					unsat_early = true;
					if (!early_farkas && lower_cid[var] != kNoCid && upper_cid[var] != kNoCid)
						early_farkas = KernelFarkasLeaf{
							{{lower_cid[var], 1}, {upper_cid[var], 1}}
						};
				}
			}

			void PushIntUpper(std::uint32_t var, const BigInt& hi)
			{
				std::uint32_t cid = kNoCid;
				if (const auto h128 = hi.ToInt128())
					cid = RecordAudit(KernelLinearConstraint{{{var, 1}}, *h128});
				TightenUpper(var, hi, cid);
			}

			void PushIntLower(std::uint32_t var, const BigInt& lo)
			{
				std::uint32_t cid = kNoCid;
				if (const auto l128 = lo.ToInt128(); l128 && *l128 != kInt128Min)
					cid = RecordAudit(KernelLinearConstraint{{{var, -1}}, -(*l128)});
				TightenLower(var, lo, cid);
			}

			void AddLe(LinearConstraint c, bool& overflow)
			{
				// Combine duplicate variables and strip zeros.
				std::map<std::uint32_t, BigInt> merged;
				for (const auto& [v, coeff]: c.terms)
				{
					auto it = merged.find(v);
					if (it == merged.end())
						merged.emplace(v, coeff);
					else
						it->second = BigInt::Add(it->second, coeff, overflow);
				}
				c.terms.clear();
				for (auto& [v, coeff]: merged)
					if (!coeff.IsZero())
						c.terms.emplace_back(v, std::move(coeff));
				if (overflow)
					return;

				std::uint32_t cid = kNoCid;
				if (auto klc = ToKernelConstraint(c))
					cid = RecordAudit(std::move(*klc));

				if (c.terms.empty())
				{
					if (c.rhs.IsNeg())
					{
						unsat_early = true;
						if (!early_farkas && cid != kNoCid)
							early_farkas = KernelFarkasLeaf{{{cid, 1}}};
					}
					return;
				}
				if (c.terms.size() == 1 && c.terms[0].second.Abs().IsOne())
				{
					const std::uint32_t v = c.terms[0].first;
					if (!c.terms[0].second.IsNeg())
						TightenUpper(v, c.rhs, cid);
					else
						TightenLower(v, c.rhs.Negated(), cid);
					return;
				}
				constraints.push_back(std::move(c));
				row_cid.push_back(cid);
			}
		};

		struct SimplexResult
		{
			SmtVerdict                      verdict = SmtVerdict::Unknown;
			std::vector<BigRat>             values;
			std::optional<KernelFarkasLeaf> farkas;
		};

		std::optional<KernelFarkasLeaf> ExtractSimplexFarkas(
			const LinearProblem&             prob,
			const std::vector<std::uint32_t>& nonbasic_var,
			const std::vector<std::uint32_t>& basic_var,
			const std::vector<BigRat>&       row,
			std::size_t                      pivot_row,
			bool                             violated_lower,
			bool&                            overflow
		)
		{
			const std::size_t n_nonbasic = prob.num_vars;
			auto              lo_cid_of  = [&](std::uint32_t v) -> std::uint32_t
			{
				return v < n_nonbasic ? prob.lower_cid[v] : LinearProblem::kNoCid;
			};
			auto hi_cid_of = [&](std::uint32_t v) -> std::uint32_t
			{
				if (v < n_nonbasic)
					return prob.upper_cid[v];
				const std::size_t r = v - n_nonbasic;
				return r < prob.row_cid.size() ? prob.row_cid[r] : LinearProblem::kNoCid;
			};

			std::vector<std::pair<std::uint32_t, BigRat>> weights;
			const std::uint32_t                           bv = basic_var[pivot_row];
			const std::uint32_t                           bv_cid =
				violated_lower ? lo_cid_of(bv) : hi_cid_of(bv);
			if (bv_cid == LinearProblem::kNoCid)
				return std::nullopt;
			weights.emplace_back(bv_cid, BigRat::FromInt128(1));

			for (std::size_t j = 0; j < nonbasic_var.size(); ++j)
			{
				const BigRat& a = row[j];
				if (a.IsZero())
					continue;
				const std::uint32_t nb  = nonbasic_var[j];
				const bool          pos = !a.num.IsNeg();
				const std::uint32_t cid =
					violated_lower ? (pos ? hi_cid_of(nb) : lo_cid_of(nb))
					               : (pos ? lo_cid_of(nb) : hi_cid_of(nb));
				if (cid == LinearProblem::kNoCid)
					return std::nullopt;
				weights.emplace_back(cid, pos ? a : a.Negated());
			}

			// Compute LCM of all denominators to clear fractions to positive integers.
			BigInt common_den = BigInt::One();
			for (const auto& [cid, w]: weights)
			{
				(void)cid;
				if (w.den.IsOne())
					continue;
				const BigInt g = BigInt::Gcd(common_den, w.den);
				auto [q, rem]  = BigInt::DivModAbs(common_den, g);
				(void)rem;
				common_den = BigInt::Mul(q, w.den, overflow);
				if (overflow)
					return std::nullopt;
			}

			std::map<std::uint32_t, BigInt> combined;
			for (const auto& [cid, w]: weights)
			{
				auto [scale, rem] = BigInt::DivModAbs(common_den, w.den);
				(void)rem;
				const BigInt scaled = BigInt::Mul(w.num, scale, overflow);
				if (overflow || scaled.IsZero() || scaled.IsNeg())
					return std::nullopt;
				auto it = combined.find(cid);
				if (it == combined.end())
					combined.emplace(cid, scaled);
				else
					it->second = BigInt::Add(it->second, scaled, overflow);
				if (overflow)
					return std::nullopt;
			}

			KernelFarkasLeaf leaf;
			leaf.multipliers.reserve(combined.size());
			for (const auto& [cid, mult]: combined)
			{
				const auto m128 = mult.ToInt128();
				if (!m128 || *m128 <= 0)
					return std::nullopt;
				leaf.multipliers.emplace_back(cid, *m128);
			}
			return leaf;
		}

		SimplexResult RunSimplex(
			const LinearProblem& prob,
			std::uint64_t&       rlimit_remaining,
			bool&                overflow
		)
		{
			SimplexResult res;
			if (prob.unsat_early)
			{
				res.verdict = SmtVerdict::Unsat;
				res.farkas  = prob.early_farkas;
				return res;
			}
			const std::size_t n_nonbasic = prob.num_vars;
			const std::size_t n_basic    = prob.constraints.size();
			if (n_nonbasic > 48 || n_basic > 48)
				return res;
			const std::size_t   total_vars = n_nonbasic + n_basic;
			const std::uint64_t pivot_cost = 1 + static_cast<std::uint64_t>((n_basic * n_nonbasic) / 4);

			std::vector<std::optional<BigRat>> lo(total_vars);
			std::vector<std::optional<BigRat>> hi(total_vars);
			for (std::size_t j = 0; j < n_nonbasic; ++j)
			{
				if (prob.lower[j])
					lo[j] = BigRat::FromInt(*prob.lower[j]);
				if (prob.upper[j])
					hi[j] = BigRat::FromInt(*prob.upper[j]);
				if (lo[j] && hi[j] && BigRat::Cmp(*lo[j], *hi[j], overflow) > 0)
				{
					res.verdict = overflow ? SmtVerdict::Unknown : SmtVerdict::Unsat;
					if (res.verdict == SmtVerdict::Unsat && prob.lower_cid[j] != LinearProblem::kNoCid
					    && prob.upper_cid[j] != LinearProblem::kNoCid)
						res.farkas = KernelFarkasLeaf{
							{{prob.lower_cid[j], 1}, {prob.upper_cid[j], 1}}
						};
					return res;
				}
			}
			for (std::size_t i = 0; i < n_basic; ++i)
				hi[n_nonbasic + i] = BigRat::FromInt(prob.constraints[i].rhs);

			// Dense tableau: row i defines basic_var[i] = sum_j tab[i][j] * nonbasic_var[j].
			std::vector<std::uint32_t>       nonbasic_var(n_nonbasic);
			std::vector<std::uint32_t>       basic_var(n_basic);
			std::vector<std::vector<BigRat>> tab(n_basic, std::vector<BigRat>(n_nonbasic));
			for (std::size_t j = 0; j < n_nonbasic; ++j)
				nonbasic_var[j] = static_cast<std::uint32_t>(j);
			for (std::size_t i = 0; i < n_basic; ++i)
			{
				basic_var[i] = static_cast<std::uint32_t>(n_nonbasic + i);
				for (const auto& [v, coeff]: prob.constraints[i].terms)
					tab[i][v] = BigRat::FromInt(coeff);
			}

			// Initial assignment: clamp nonbasic variables toward 0 inside [lo, hi].
			std::vector<BigRat> val(total_vars, BigRat::Zero());
			for (std::size_t j = 0; j < n_nonbasic; ++j)
			{
				BigRat v = BigRat::Zero();
				if (lo[j] && BigRat::Cmp(v, *lo[j], overflow) < 0)
					v = *lo[j];
				if (hi[j] && BigRat::Cmp(v, *hi[j], overflow) > 0)
					v = *hi[j];
				val[j] = std::move(v);
			}
			for (std::size_t i = 0; i < n_basic; ++i)
			{
				BigRat sum = BigRat::Zero();
				for (std::size_t j = 0; j < n_nonbasic; ++j)
				{
					if (!tab[i][j].IsZero() && !val[j].IsZero())
						sum = BigRat::Add(sum, BigRat::Mul(tab[i][j], val[j], overflow), overflow);
					if (overflow)
						return res;
				}
				val[n_nonbasic + i] = std::move(sum);
			}

			while (rlimit_remaining > 0 && !overflow)
			{
				// Bland's rule: pick violated basic variable with smallest variable ID.
				std::size_t   pivot_row      = n_basic;
				std::uint32_t best_basic_id  = std::numeric_limits<std::uint32_t>::max();
				bool          violated_lower = false;
				for (std::size_t i = 0; i < n_basic; ++i)
				{
					const std::uint32_t bv = basic_var[i];
					if (bv >= best_basic_id)
						continue;
					if (lo[bv] && BigRat::Cmp(val[bv], *lo[bv], overflow) < 0)
					{
						best_basic_id  = bv;
						pivot_row      = i;
						violated_lower = true;
					}
					else if (hi[bv] && BigRat::Cmp(val[bv], *hi[bv], overflow) > 0)
					{
						best_basic_id  = bv;
						pivot_row      = i;
						violated_lower = false;
					}
					if (overflow)
						return res;
				}
				if (pivot_row == n_basic)
				{
					res.verdict = SmtVerdict::Sat;
					res.values.assign(val.begin(), val.begin() + static_cast<std::ptrdiff_t>(prob.num_vars));
					return res;
				}

				// Bland's rule: pick entering nonbasic variable with smallest variable ID.
				std::size_t   pivot_col    = n_nonbasic;
				std::uint32_t best_nb_id   = std::numeric_limits<std::uint32_t>::max();
				for (std::size_t j = 0; j < n_nonbasic; ++j)
				{
					const BigRat& a_ij = tab[pivot_row][j];
					if (a_ij.IsZero())
						continue;
					const std::uint32_t nb = nonbasic_var[j];
					if (nb >= best_nb_id)
						continue;
					const bool pos = !a_ij.num.IsNeg();
					bool       can = false;
					if (violated_lower)
					{
						if (pos)
							can = !hi[nb] || BigRat::Cmp(val[nb], *hi[nb], overflow) < 0;
						else
							can = !lo[nb] || BigRat::Cmp(val[nb], *lo[nb], overflow) > 0;
					}
					else
					{
						if (pos)
							can = !lo[nb] || BigRat::Cmp(val[nb], *lo[nb], overflow) > 0;
						else
							can = !hi[nb] || BigRat::Cmp(val[nb], *hi[nb], overflow) < 0;
					}
					if (overflow)
						return res;
					if (can)
					{
						best_nb_id = nb;
						pivot_col  = j;
					}
				}
				if (pivot_col == n_nonbasic)
				{
					res.verdict = SmtVerdict::Unsat;
					bool farkas_overflow = false;
					res.farkas           = ExtractSimplexFarkas(
                        prob,
                        nonbasic_var,
                        basic_var,
                        tab[pivot_row],
                        pivot_row,
                        violated_lower,
                        farkas_overflow
                    );
					return res;
				}

				if (rlimit_remaining < pivot_cost)
				{
					rlimit_remaining = 0;
					return res;
				}
				rlimit_remaining -= pivot_cost;
				const std::uint32_t bv     = basic_var[pivot_row];
				const std::uint32_t nb     = nonbasic_var[pivot_col];
				const BigRat&       target = violated_lower ? *lo[bv] : *hi[bv];
				const BigRat        a_rc   = tab[pivot_row][pivot_col];
				const BigRat        theta  = BigRat::Div(
                    BigRat::Sub(target, val[bv], overflow),
                    a_rc,
                    overflow
                );
				if (overflow)
					return res;

				val[bv] = target;
				val[nb] = BigRat::Add(val[nb], theta, overflow);

				// Update other basic variables' values before rewriting the tableau.
				for (std::size_t i = 0; i < n_basic; ++i)
				{
					if (i == pivot_row)
						continue;
					if (!tab[i][pivot_col].IsZero())
						val[basic_var[i]] = BigRat::Add(
							val[basic_var[i]],
							BigRat::Mul(tab[i][pivot_col], theta, overflow),
							overflow
						);
				}
				if (overflow)
					return res;

				// Pivot tableau: solve pivot_row for nb in terms of bv and other nonbasics.
				const BigRat inv_a = BigRat::Div(BigRat::FromInt128(1), a_rc, overflow);
				tab[pivot_row][pivot_col] = inv_a;
				for (std::size_t j = 0; j < n_nonbasic; ++j)
				{
					if (j == pivot_col || tab[pivot_row][j].IsZero())
						continue;
					tab[pivot_row][j] =
						BigRat::Mul(tab[pivot_row][j].Negated(), inv_a, overflow);
				}
				if (overflow)
					return res;

				for (std::size_t i = 0; i < n_basic; ++i)
				{
					if (i == pivot_row || tab[i][pivot_col].IsZero())
						continue;
					const BigRat factor = tab[i][pivot_col];
					tab[i][pivot_col]   = BigRat::Mul(factor, tab[pivot_row][pivot_col], overflow);
					for (std::size_t j = 0; j < n_nonbasic; ++j)
					{
						if (j == pivot_col || tab[pivot_row][j].IsZero())
							continue;
						tab[i][j] = BigRat::Add(
							tab[i][j],
							BigRat::Mul(factor, tab[pivot_row][j], overflow),
							overflow
						);
					}
					if (overflow)
						return res;
				}
				std::swap(basic_var[pivot_row], nonbasic_var[pivot_col]);
			}
			return res;
		}

		struct IntSolution
		{
			SmtVerdict                   verdict = SmtVerdict::Unknown;
			std::vector<SmtInt128>       orig_values;
			std::optional<std::uint32_t> proof_node;
		};

		IntSolution SolveIntegerLinear(
			const LinearProblem&     prob,
			std::uint64_t&           rlimit_remaining,
			unsigned                 depth,
			KernelFarkasCertificate* cert_out = nullptr
		)
		{
			IntSolution out;
			bool        overflow = false;
			SimplexResult sr     = RunSimplex(prob, rlimit_remaining, overflow);
			if (overflow || sr.verdict == SmtVerdict::Unknown)
			{
				out.verdict = SmtVerdict::Unknown;
				return out;
			}
			if (sr.verdict == SmtVerdict::Unsat)
			{
				out.verdict = SmtVerdict::Unsat;
				if (cert_out && sr.farkas)
				{
					KernelProofNode node;
					node.kind      = KernelProofNode::Kind::FarkasLeaf;
					node.farkas    = std::move(*sr.farkas);
					out.proof_node = static_cast<std::uint32_t>(cert_out->nodes.size());
					cert_out->nodes.push_back(std::move(node));
				}
				return out;
			}
			// Check integrality of ALL variables (both original and integer auxiliary quotients).
			std::optional<std::uint32_t> frac_var;
			for (std::uint32_t v = 0; v < prob.num_vars; ++v)
			{
				if (!sr.values[v].IsInteger())
				{
					frac_var = v;
					break;
				}
			}
			if (!frac_var)
			{
				out.orig_values.resize(prob.num_orig_vars, 0);
				for (std::uint32_t v = 0; v < prob.num_orig_vars; ++v)
				{
					const auto i128 = sr.values[v].num.ToInt128();
					if (!i128)
					{
						out.verdict = SmtVerdict::Unknown;
						return out;
					}
					out.orig_values[v] = *i128;
				}
				out.verdict = SmtVerdict::Sat;
				return out;
			}

			if (depth >= 24 || rlimit_remaining == 0)
			{
				out.verdict = SmtVerdict::Unknown;
				return out;
			}
			--rlimit_remaining;
			const BigInt fl = sr.values[*frac_var].Floor(overflow);
			const BigInt cl = sr.values[*frac_var].Ceil(overflow);
			if (overflow)
			{
				out.verdict = SmtVerdict::Unknown;
				return out;
			}

			LinearProblem left = prob;
			left.PushIntUpper(*frac_var, fl);
			IntSolution left_res =
				SolveIntegerLinear(left, rlimit_remaining, depth + 1, cert_out);
			if (left_res.verdict == SmtVerdict::Sat)
				return left_res;

			LinearProblem right = prob;
			right.PushIntLower(*frac_var, cl);
			IntSolution right_res =
				SolveIntegerLinear(right, rlimit_remaining, depth + 1, cert_out);
			if (right_res.verdict == SmtVerdict::Sat)
				return right_res;

			if (left_res.verdict == SmtVerdict::Unsat && right_res.verdict == SmtVerdict::Unsat)
			{
				out.verdict = SmtVerdict::Unsat;
				if (cert_out && left_res.proof_node && right_res.proof_node)
				{
					if (const auto fl128 = fl.ToInt128())
					{
						KernelProofNode node;
						node.kind        = KernelProofNode::Kind::IntBoundSplit;
						node.split_var   = *frac_var;
						node.split_floor = *fl128;
						node.left_child  = *left_res.proof_node;
						node.right_child = *right_res.proof_node;
						out.proof_node   = static_cast<std::uint32_t>(cert_out->nodes.size());
						cert_out->nodes.push_back(std::move(node));
					}
				}
			}
			else
				out.verdict = SmtVerdict::Unknown;
			return out;
		}

		// =========================================================================
		// Exact concrete evaluator for counterexample verification
		// =========================================================================

		struct EvalValue
		{
			bool      valid   = false;
			bool      is_bool = false;
			bool      bval    = false;
			SmtInt128 ival    = 0;
		};

		bool CheckedAdd128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if ((b > 0 && a > kInt128Max - b) || (b < 0 && a < kInt128Min - b))
				return false;
			out = a + b;
			return true;
		}

		bool CheckedSub128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if ((b < 0 && a > kInt128Max + b) || (b > 0 && a < kInt128Min + b))
				return false;
			out = a - b;
			return true;
		}

		bool CheckedMul128(SmtInt128 a, SmtInt128 b, SmtInt128& out)
		{
			if (a == 0 || b == 0)
			{
				out = 0;
				return true;
			}
			const bool       neg  = (a < 0) != (b < 0);
			const SmtUInt128 amag = a < 0 ? SmtUInt128{0} - static_cast<SmtUInt128>(a)
			                              : static_cast<SmtUInt128>(a);
			const SmtUInt128 bmag = b < 0 ? SmtUInt128{0} - static_cast<SmtUInt128>(b)
			                              : static_cast<SmtUInt128>(b);
			const SmtUInt128 lim =
				neg ? (SmtUInt128{1} << 127) : static_cast<SmtUInt128>(kInt128Max);
			if (amag > lim / bmag)
				return false;
			const SmtUInt128 prod = amag * bmag;
			if (!neg)
				out = static_cast<SmtInt128>(prod);
			else if (prod == (SmtUInt128{1} << 127))
				out = kInt128Min;
			else
				out = -static_cast<SmtInt128>(prod);
			return true;
		}

		EvalValue EvalExpr(
			const SmtQuery&               query,
			SmtExprId                     id,
			const std::vector<SmtInt128>& env
		)
		{
			if (id >= query.Exprs().size())
				return {};
			const SmtExpr& e = query.Exprs()[id];
			switch (e.kind)
			{
				case SmtExprKind::Var:
					if (e.var >= env.size() || e.var >= query.Vars().size())
						return {};
					if (query.Vars()[e.var].is_bool)
						return EvalValue{true, true, env[e.var] != 0, env[e.var] != 0 ? 1 : 0};
					return EvalValue{true, false, false, env[e.var]};
				case SmtExprKind::IntConst:
					return EvalValue{true, false, false, e.int_value};
				case SmtExprKind::BoolConst:
					return EvalValue{true, true, e.bool_val, e.bool_val ? 1 : 0};
				case SmtExprKind::Neg:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						if (!a.valid || a.is_bool || a.ival == kInt128Min)
							return {};
						return EvalValue{true, false, false, -a.ival};
					}
				case SmtExprKind::Not:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						if (!a.valid || !a.is_bool)
							return {};
						return EvalValue{true, true, !a.bval, !a.bval ? 1 : 0};
					}
				case SmtExprKind::Add:
				case SmtExprKind::Sub:
				case SmtExprKind::Mul:
				case SmtExprKind::Div:
				case SmtExprKind::Mod:
				case SmtExprKind::BitAnd:
				case SmtExprKind::BitOr:
				case SmtExprKind::BitXor:
				case SmtExprKind::Shl:
				case SmtExprKind::Shr:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						const EvalValue b = EvalExpr(query, e.b, env);
						if (!a.valid || !b.valid || a.is_bool || b.is_bool)
							return {};
						SmtInt128 r = 0;
						switch (e.kind)
						{
							case SmtExprKind::Add:
								if (!CheckedAdd128(a.ival, b.ival, r))
									return {};
								return EvalValue{true, false, false, r};
							case SmtExprKind::Sub:
								if (!CheckedSub128(a.ival, b.ival, r))
									return {};
								return EvalValue{true, false, false, r};
							case SmtExprKind::Mul:
								if (!CheckedMul128(a.ival, b.ival, r))
									return {};
								return EvalValue{true, false, false, r};
							case SmtExprKind::Div:
								if (b.ival == 0 || (a.ival == kInt128Min && b.ival == -1))
									return {};
								return EvalValue{true, false, false, a.ival / b.ival};
							case SmtExprKind::Mod:
								if (b.ival == 0 || (a.ival == kInt128Min && b.ival == -1))
									return {};
								return EvalValue{true, false, false, a.ival % b.ival};
							case SmtExprKind::BitAnd:
								if (a.ival < 0 || b.ival < 0)
									return {};
								return EvalValue{
									true,
									false,
									false,
									static_cast<SmtInt128>(
										static_cast<SmtUInt128>(a.ival)
										& static_cast<SmtUInt128>(b.ival)
									)
								};
							case SmtExprKind::BitOr:
								if (a.ival < 0 || b.ival < 0)
									return {};
								return EvalValue{
									true,
									false,
									false,
									static_cast<SmtInt128>(
										static_cast<SmtUInt128>(a.ival)
										| static_cast<SmtUInt128>(b.ival)
									)
								};
							case SmtExprKind::BitXor:
								if (a.ival < 0 || b.ival < 0)
									return {};
								return EvalValue{
									true,
									false,
									false,
									static_cast<SmtInt128>(
										static_cast<SmtUInt128>(a.ival)
										^ static_cast<SmtUInt128>(b.ival)
									)
								};
							case SmtExprKind::Shl:
								if (a.ival < 0 || b.ival < 0 || b.ival >= 127)
									return {};
								{
									const SmtUInt128 ua = static_cast<SmtUInt128>(a.ival);
									const unsigned   sh = static_cast<unsigned>(b.ival);
									if (sh > 0 && (ua >> (127 - sh)) != 0)
										return {};
									return EvalValue{true, false, false, static_cast<SmtInt128>(ua << sh)};
								}
							case SmtExprKind::Shr:
								if (a.ival < 0 || b.ival < 0 || b.ival >= 127)
									return {};
								return EvalValue{
									true,
									false,
									false,
									static_cast<SmtInt128>(
										static_cast<SmtUInt128>(a.ival)
										>> static_cast<unsigned>(b.ival)
									)
								};
							default: return {};
						}
					}
				case SmtExprKind::Eq:
				case SmtExprKind::Ne:
				case SmtExprKind::Lt:
				case SmtExprKind::Le:
				case SmtExprKind::Gt:
				case SmtExprKind::Ge:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						const EvalValue b = EvalExpr(query, e.b, env);
						if (!a.valid || !b.valid)
							return {};
						bool res = false;
						if (a.is_bool && b.is_bool)
						{
							if (e.kind == SmtExprKind::Eq)
								res = (a.bval == b.bval);
							else if (e.kind == SmtExprKind::Ne)
								res = (a.bval != b.bval);
							else
								return {};
						}
						else if (!a.is_bool && !b.is_bool)
						{
							switch (e.kind)
							{
								case SmtExprKind::Eq: res = a.ival == b.ival; break;
								case SmtExprKind::Ne: res = a.ival != b.ival; break;
								case SmtExprKind::Lt: res = a.ival < b.ival; break;
								case SmtExprKind::Le: res = a.ival <= b.ival; break;
								case SmtExprKind::Gt: res = a.ival > b.ival; break;
								case SmtExprKind::Ge: res = a.ival >= b.ival; break;
								default: return {};
							}
						}
						else
							return {};
						return EvalValue{true, true, res, res ? 1 : 0};
					}
				case SmtExprKind::And:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						if (!a.valid || !a.is_bool)
							return {};
						if (!a.bval)
							return EvalValue{true, true, false, 0};
						return EvalExpr(query, e.b, env);
					}
				case SmtExprKind::Or:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						if (!a.valid || !a.is_bool)
							return {};
						if (a.bval)
							return EvalValue{true, true, true, 1};
						return EvalExpr(query, e.b, env);
					}
				case SmtExprKind::Implies:
					{
						const EvalValue a = EvalExpr(query, e.a, env);
						if (!a.valid || !a.is_bool)
							return {};
						if (!a.bval)
							return EvalValue{true, true, true, 1};
						return EvalExpr(query, e.b, env);
					}
				case SmtExprKind::Ite:
					{
						const EvalValue c = EvalExpr(query, e.a, env);
						if (!c.valid || !c.is_bool)
							return {};
						return EvalExpr(query, c.bval ? e.b : e.c, env);
					}
			}
			return {};
		}

		enum class ModelCheckStatus : std::uint8_t
		{
			Counterexample,  // All premises true AND goal false (verified counterexample!)
			Satisfied,       // At least one premise false OR goal true (valid evaluation!)
			Invalid,         // Unevaluable / overflow / type mismatch (unknown — NEVER treat as Unsat!)
		};

		ModelCheckStatus CheckCounterexampleModel(
			const SmtQuery&               query,
			const std::vector<SmtInt128>& env
		)
		{
			if (env.size() != query.Vars().size())
				return ModelCheckStatus::Invalid;
			for (std::size_t i = 0; i < query.Vars().size(); ++i)
			{
				if (VarHasBoundedMin(query.Vars()[i]) && env[i] < VarMinValue(query.Vars()[i]))
					return ModelCheckStatus::Satisfied;
				if (VarHasBoundedMax(query.Vars()[i]) && env[i] > VarMaxValue(query.Vars()[i]))
					return ModelCheckStatus::Satisfied;
			}
			for (SmtExprId p: query.Premises())
			{
				const EvalValue ev = EvalExpr(query, p, env);
				if (!ev.valid || !ev.is_bool)
					return ModelCheckStatus::Invalid;
				if (!ev.bval)
					return ModelCheckStatus::Satisfied;
			}
			const EvalValue g = EvalExpr(query, query.Goal(), env);
			if (!g.valid || !g.is_bool)
				return ModelCheckStatus::Invalid;
			return !g.bval ? ModelCheckStatus::Counterexample : ModelCheckStatus::Satisfied;
		}

		bool VerifyCounterexampleModel(const SmtQuery& query, const std::vector<SmtInt128>& env)
		{
			return CheckCounterexampleModel(query, env) == ModelCheckStatus::Counterexample;
		}

		void PolishCounterexampleModel(const SmtQuery& query, std::vector<SmtInt128>& env)
		{
			// Try small human-friendly replacements for each variable while preserving validity.
			static constexpr std::array<SmtInt128, 5> kNiceValues = {0, 1, -1, 2, -2};
			for (std::size_t i = 0; i < env.size(); ++i)
			{
				const SmtInt128 orig = env[i];
				for (SmtInt128 cand: kNiceValues)
				{
					if (cand == orig)
						break;
					env[i] = cand;
					if (VerifyCounterexampleModel(query, env))
						break;
					env[i] = orig;
				}
			}
		}

		std::vector<SmtCounterexampleEntry> FormatModel(
			const SmtQuery&               query,
			const std::vector<SmtInt128>& env
		)
		{
			std::vector<SmtCounterexampleEntry> out;
			out.reserve(query.Vars().size());
			for (std::size_t i = 0; i < query.Vars().size() && i < env.size(); ++i)
			{
				const SmtVarDecl& v = query.Vars()[i];
				std::string       val_str =
					v.is_bool ? (env[i] != 0 ? "true" : "false") : FormatSmtInt128(env[i]);
				out.push_back(SmtCounterexampleEntry{v.name, std::move(val_str)});
			}
			return out;
		}

		// =========================================================================
		// Built-in DPLL(T) + Simplex/B&B + Small-Domain + Probing Tier-2 Backend
		// =========================================================================

		struct AffineForm
		{
			bool                            valid      = false;
			BigInt                          constant   = BigInt::Zero();
			std::map<std::uint32_t, BigInt> coeffs;
		};

		struct PendingSplit
		{
			bool is_bool_expr = false;
			// Either a 2-way disjunction of (expr_id, negated) pairs or direct linear clauses.
			SmtExprId                    lhs_expr = kInvalidSmtExpr;
			bool                         lhs_neg  = false;
			SmtExprId                    rhs_expr = kInvalidSmtExpr;
			bool                         rhs_neg  = false;
			std::vector<LinearConstraint> branch_a;
			std::vector<LinearConstraint> branch_b;
		};

		struct BranchState
		{
			LinearProblem             lp;
			std::vector<PendingSplit> splits;
			bool                      has_unmodeled_goal = false;
		};

		AffineForm ExtractAffine(
			const SmtQuery& query,
			SmtExprId       id,
			BranchState&    state,
			bool&           overflow
		)
		{
			AffineForm res;
			if (id >= query.Exprs().size() || overflow)
				return res;
			const SmtExpr& e = query.Exprs()[id];
			switch (e.kind)
			{
				case SmtExprKind::IntConst:
					res.valid    = true;
					res.constant = BigInt::FromInt128(e.int_value);
					return res;
				case SmtExprKind::Var:
					if (e.var < query.Vars().size() && !query.Vars()[e.var].is_bool)
					{
						res.valid          = true;
						res.coeffs[e.var]  = BigInt::One();
					}
					return res;
				case SmtExprKind::Neg:
					{
						AffineForm a = ExtractAffine(query, e.a, state, overflow);
						if (!a.valid)
							return {};
						res.valid    = true;
						res.constant = a.constant.Negated();
						for (auto& [v, c]: a.coeffs)
							res.coeffs[v] = c.Negated();
						return res;
					}
				case SmtExprKind::Add:
				case SmtExprKind::Sub:
					{
						AffineForm a = ExtractAffine(query, e.a, state, overflow);
						AffineForm b = ExtractAffine(query, e.b, state, overflow);
						if (!a.valid || !b.valid || overflow)
							return {};
						res.valid    = true;
						res.constant = e.kind == SmtExprKind::Add
						                 ? BigInt::Add(a.constant, b.constant, overflow)
						                 : BigInt::Sub(a.constant, b.constant, overflow);
						res.coeffs   = std::move(a.coeffs);
						for (const auto& [v, c]: b.coeffs)
						{
							const BigInt delta = e.kind == SmtExprKind::Add ? c : c.Negated();
							auto         it    = res.coeffs.find(v);
							if (it == res.coeffs.end())
								res.coeffs.emplace(v, delta);
							else
							{
								it->second = BigInt::Add(it->second, delta, overflow);
								if (it->second.IsZero())
									res.coeffs.erase(it);
							}
						}
						if (overflow)
							res.valid = false;
						return res;
					}
				case SmtExprKind::Mul:
					{
						AffineForm a = ExtractAffine(query, e.a, state, overflow);
						AffineForm b = ExtractAffine(query, e.b, state, overflow);
						if (!a.valid || !b.valid || overflow)
							return {};
						if (a.coeffs.empty())
						{
							res.valid    = true;
							res.constant = BigInt::Mul(a.constant, b.constant, overflow);
							for (const auto& [v, c]: b.coeffs)
							{
								const BigInt p = BigInt::Mul(a.constant, c, overflow);
								if (!p.IsZero())
									res.coeffs.emplace(v, p);
							}
							if (overflow)
								res.valid = false;
							return res;
						}
						if (b.coeffs.empty())
						{
							res.valid    = true;
							res.constant = BigInt::Mul(b.constant, a.constant, overflow);
							for (const auto& [v, c]: a.coeffs)
							{
								const BigInt p = BigInt::Mul(b.constant, c, overflow);
								if (!p.IsZero())
									res.coeffs.emplace(v, p);
							}
							if (overflow)
								res.valid = false;
							return res;
						}
						return {};
					}
				case SmtExprKind::Div:
				case SmtExprKind::Mod:
					{
						// Exact linear encoding for division/remainder by a positive constant c:
						// q = trunc(num / c), r = num - c * q
						// Case A (num >= 0): c * q <= num <= c * q + (c - 1)
						// Case B (num <= -1): c * q - (c - 1) <= num <= c * q
						AffineForm num = ExtractAffine(query, e.a, state, overflow);
						AffineForm den = ExtractAffine(query, e.b, state, overflow);
						if (!num.valid || !den.valid || !den.coeffs.empty()
						    || den.constant.IsZero() || den.constant.IsNeg() || overflow)
							return {};
						const BigInt c = den.constant;
						if (c.IsOne())
						{
							if (e.kind == SmtExprKind::Div)
								return num;
							res.valid = true;
							return res;
						}
						const BigInt        cm1 = BigInt::Sub(c, BigInt::One(), overflow);
						const std::uint32_t q   = state.lp.AddAuxVar();

						auto make_le = [&](const AffineForm& lhs, const AffineForm& rhs)
						{
							LinearConstraint lc;
							lc.rhs = BigInt::Sub(rhs.constant, lhs.constant, overflow);
							for (const auto& [v, k]: lhs.coeffs)
								lc.terms.emplace_back(v, k);
							for (const auto& [v, k]: rhs.coeffs)
								lc.terms.emplace_back(v, k.Negated());
							return lc;
						};

						AffineForm zero;
						zero.valid = true;
						AffineForm neg1;
						neg1.valid    = true;
						neg1.constant = BigInt::FromInt128(-1);
						AffineForm cq;
						cq.valid     = true;
						cq.coeffs[q] = c;
						AffineForm cq_plus = cq;
						cq_plus.constant   = cm1;
						AffineForm cq_minus = cq;
						cq_minus.constant   = cm1.Negated();

						// Check if num is provably non-negative from variable lower bounds.
						bool num_nonneg = !num.constant.IsNeg();
						for (const auto& [v, k]: num.coeffs)
						{
							if (!num_nonneg)
								break;
							if (!k.IsNeg())
							{
								if (!state.lp.lower[v] || state.lp.lower[v]->IsNeg())
									num_nonneg = false;
							}
							else
							{
								if (!state.lp.upper[v] || !state.lp.upper[v]->IsNeg())
									num_nonneg = false;
							}
						}
						if (num_nonneg)
						{
							state.lp.AddLe(make_le(cq, num), overflow);
							state.lp.AddLe(make_le(num, cq_plus), overflow);
						}
						else
						{
							PendingSplit sp;
							sp.branch_a.push_back(make_le(zero, num));
							sp.branch_a.push_back(make_le(cq, num));
							sp.branch_a.push_back(make_le(num, cq_plus));
							sp.branch_b.push_back(make_le(num, neg1));
							sp.branch_b.push_back(make_le(cq_minus, num));
							sp.branch_b.push_back(make_le(num, cq));
							state.splits.push_back(std::move(sp));
						}
						if (overflow)
							return {};
						if (e.kind == SmtExprKind::Div)
						{
							res.valid     = true;
							res.coeffs[q] = BigInt::One();
							return res;
						}
						// Mod: num - c * q
						res.valid    = true;
						res.constant = num.constant;
						res.coeffs   = std::move(num.coeffs);
						res.coeffs[q] = c.Negated();
						return res;
					}
				default: return {};
			}
		}

		// Returns false if the predicate could NOT be encoded linearly.
		bool AssertBoolExpr(
			const SmtQuery& query,
			SmtExprId       id,
			bool            negated,
			bool            from_goal,
			BranchState&    state,
			bool&           overflow
		)
		{
			if (id >= query.Exprs().size() || overflow)
				return false;
			const SmtExpr& e = query.Exprs()[id];
			switch (e.kind)
			{
				case SmtExprKind::BoolConst:
					{
						const bool truth = negated ? !e.bool_val : e.bool_val;
						if (!truth)
						{
							const std::uint32_t cid =
								state.lp.RecordAudit(KernelLinearConstraint{{}, -1});
							state.lp.unsat_early = true;
							if (!state.lp.early_farkas)
								state.lp.early_farkas = KernelFarkasLeaf{{{cid, 1}}};
						}
						return true;
					}
				case SmtExprKind::Var:
					if (e.var < query.Vars().size() && query.Vars()[e.var].is_bool)
					{
						if (negated)
							state.lp.PushIntUpper(e.var, BigInt::Zero());
						else
							state.lp.PushIntLower(e.var, BigInt::One());
						return true;
					}
					return false;
				case SmtExprKind::Not:
					return AssertBoolExpr(query, e.a, !negated, from_goal, state, overflow);
				case SmtExprKind::And:
					if (!negated)
					{
						const bool ok_a =
							AssertBoolExpr(query, e.a, false, from_goal, state, overflow);
						const bool ok_b =
							AssertBoolExpr(query, e.b, false, from_goal, state, overflow);
						return ok_a && ok_b;
					}
					else
					{
						PendingSplit sp;
						sp.is_bool_expr = true;
						sp.lhs_expr     = e.a;
						sp.lhs_neg      = true;
						sp.rhs_expr     = e.b;
						sp.rhs_neg      = true;
						state.splits.push_back(std::move(sp));
						return true;
					}
				case SmtExprKind::Or:
					if (!negated)
					{
						PendingSplit sp;
						sp.is_bool_expr = true;
						sp.lhs_expr     = e.a;
						sp.lhs_neg      = false;
						sp.rhs_expr     = e.b;
						sp.rhs_neg      = false;
						state.splits.push_back(std::move(sp));
						return true;
					}
					else
					{
						const bool ok_a =
							AssertBoolExpr(query, e.a, true, from_goal, state, overflow);
						const bool ok_b =
							AssertBoolExpr(query, e.b, true, from_goal, state, overflow);
						return ok_a && ok_b;
					}
				case SmtExprKind::Implies:
					if (!negated)
					{
						PendingSplit sp;
						sp.is_bool_expr = true;
						sp.lhs_expr     = e.a;
						sp.lhs_neg      = true;
						sp.rhs_expr     = e.b;
						sp.rhs_neg      = false;
						state.splits.push_back(std::move(sp));
						return true;
					}
					else
					{
						const bool ok_a =
							AssertBoolExpr(query, e.a, false, from_goal, state, overflow);
						const bool ok_b =
							AssertBoolExpr(query, e.b, true, from_goal, state, overflow);
						return ok_a && ok_b;
					}
				case SmtExprKind::Eq:
				case SmtExprKind::Ne:
				case SmtExprKind::Lt:
				case SmtExprKind::Le:
				case SmtExprKind::Gt:
				case SmtExprKind::Ge:
					{
						SmtExprKind op = e.kind;
						if (negated)
						{
							switch (op)
							{
								case SmtExprKind::Eq: op = SmtExprKind::Ne; break;
								case SmtExprKind::Ne: op = SmtExprKind::Eq; break;
								case SmtExprKind::Lt: op = SmtExprKind::Ge; break;
								case SmtExprKind::Le: op = SmtExprKind::Gt; break;
								case SmtExprKind::Gt: op = SmtExprKind::Le; break;
								case SmtExprKind::Ge: op = SmtExprKind::Lt; break;
								default: break;
							}
						}
						const AffineForm lhs = ExtractAffine(query, e.a, state, overflow);
						const AffineForm rhs = ExtractAffine(query, e.b, state, overflow);
						if (!lhs.valid || !rhs.valid || overflow)
						{
							if (from_goal)
								state.has_unmodeled_goal = true;
							return false;
						}
						// diff = lhs - rhs
						auto make_le = [&](const AffineForm& a,
						                   const AffineForm& b,
						                   SmtInt128         extra_rhs)
						{
							LinearConstraint lc;
							lc.rhs = BigInt::Add(
								BigInt::Sub(b.constant, a.constant, overflow),
								BigInt::FromInt128(extra_rhs),
								overflow
							);
							for (const auto& [v, k]: a.coeffs)
								lc.terms.emplace_back(v, k);
							for (const auto& [v, k]: b.coeffs)
								lc.terms.emplace_back(v, k.Negated());
							return lc;
						};
						switch (op)
						{
							case SmtExprKind::Le:
								state.lp.AddLe(make_le(lhs, rhs, 0), overflow);
								return true;
							case SmtExprKind::Lt:
								state.lp.AddLe(make_le(lhs, rhs, -1), overflow);
								return true;
							case SmtExprKind::Ge:
								state.lp.AddLe(make_le(rhs, lhs, 0), overflow);
								return true;
							case SmtExprKind::Gt:
								state.lp.AddLe(make_le(rhs, lhs, -1), overflow);
								return true;
							case SmtExprKind::Eq:
								state.lp.AddLe(make_le(lhs, rhs, 0), overflow);
								state.lp.AddLe(make_le(rhs, lhs, 0), overflow);
								return true;
							case SmtExprKind::Ne:
								{
									PendingSplit sp;
									sp.branch_a.push_back(make_le(lhs, rhs, -1));
									sp.branch_b.push_back(make_le(rhs, lhs, -1));
									state.splits.push_back(std::move(sp));
									return true;
								}
							default: return false;
						}
					}
				default:
					if (from_goal)
						state.has_unmodeled_goal = true;
					return false;
			}
		}

		IntSolution SolveBranchTree(
			const SmtQuery&          query,
			BranchState              state,
			std::uint64_t&           rlimit_remaining,
			unsigned&                split_budget,
			bool                     goal_is_linear_complete,
			KernelFarkasCertificate* cert_out = nullptr
		)
		{
			IntSolution out;
			if (state.lp.unsat_early)
			{
				out.verdict = state.has_unmodeled_goal ? SmtVerdict::Unknown : SmtVerdict::Unsat;
				if (out.verdict == SmtVerdict::Unsat && cert_out && state.lp.early_farkas)
				{
					KernelProofNode node;
					node.kind      = KernelProofNode::Kind::FarkasLeaf;
					node.farkas    = *state.lp.early_farkas;
					out.proof_node = static_cast<std::uint32_t>(cert_out->nodes.size());
					cert_out->nodes.push_back(std::move(node));
				}
				return out;
			}
			if (!state.splits.empty())
			{
				// Fast DPLL(T) early pruning: if the current linear relaxation is already
				// unsatisfiable BEFORE expanding pending splits (e.g. from irrelevant
				// `!=`/`div`/`||` premises), discharge immediately with a single Farkas leaf.
				if (!state.has_unmodeled_goal && goal_is_linear_complete)
				{
					bool          pre_overflow = false;
					SimplexResult pre = RunSimplex(state.lp, rlimit_remaining, pre_overflow);
					if (!pre_overflow && pre.verdict == SmtVerdict::Unsat)
					{
						out.verdict = SmtVerdict::Unsat;
						if (cert_out && pre.farkas)
						{
							KernelProofNode node;
							node.kind      = KernelProofNode::Kind::FarkasLeaf;
							node.farkas    = std::move(*pre.farkas);
							out.proof_node = static_cast<std::uint32_t>(cert_out->nodes.size());
							cert_out->nodes.push_back(std::move(node));
						}
						return out;
					}
				}
				if (split_budget == 0 || rlimit_remaining == 0)
				{
					out.verdict = SmtVerdict::Unknown;
					return out;
				}
				--split_budget;
				--rlimit_remaining;
				const PendingSplit sp     = std::move(state.splits.back());
				state.splits.pop_back();
				const std::size_t  base_n = state.lp.audit_constraints.size();

				auto prepare_side = [&](bool first, bool& overflow_out) -> BranchState
				{
					BranchState next = state;
					if (sp.is_bool_expr)
					{
						AssertBoolExpr(
							query,
							first ? sp.lhs_expr : sp.rhs_expr,
							first ? sp.lhs_neg : sp.rhs_neg,
							false,
							next,
							overflow_out
						);
					}
					else
					{
						const auto& list = first ? sp.branch_a : sp.branch_b;
						for (const LinearConstraint& lc: list)
							next.lp.AddLe(lc, overflow_out);
					}
					return next;
				};

				bool        ov_a    = false;
				bool        ov_b    = false;
				BranchState state_a = prepare_side(true, ov_a);
				BranchState state_b = prepare_side(false, ov_b);
				if (ov_a || ov_b)
					return IntSolution{SmtVerdict::Unknown, {}, std::nullopt};

				std::optional<std::uint32_t> disj_idx;
				if (cert_out && state_a.lp.audit_constraints.size() >= base_n
				    && state_b.lp.audit_constraints.size() >= base_n)
				{
					std::vector<KernelLinearConstraint> da(
						state_a.lp.audit_constraints.begin() + static_cast<std::ptrdiff_t>(base_n),
						state_a.lp.audit_constraints.end()
					);
					std::vector<KernelLinearConstraint> db(
						state_b.lp.audit_constraints.begin() + static_cast<std::ptrdiff_t>(base_n),
						state_b.lp.audit_constraints.end()
					);
					disj_idx = static_cast<std::uint32_t>(cert_out->disjunctions.size());
					cert_out->disjunctions.emplace_back(std::move(da), std::move(db));
				}

				IntSolution a = SolveBranchTree(
					query,
					std::move(state_a),
					rlimit_remaining,
					split_budget,
					goal_is_linear_complete,
					cert_out
				);
				if (a.verdict == SmtVerdict::Sat)
					return a;
				IntSolution b = SolveBranchTree(
					query,
					std::move(state_b),
					rlimit_remaining,
					split_budget,
					goal_is_linear_complete,
					cert_out
				);
				if (b.verdict == SmtVerdict::Sat)
					return b;
				if (a.verdict == SmtVerdict::Unsat && b.verdict == SmtVerdict::Unsat)
				{
					out.verdict = SmtVerdict::Unsat;
					if (cert_out && disj_idx && a.proof_node && b.proof_node)
					{
						KernelProofNode node;
						node.kind              = KernelProofNode::Kind::DisjunctionSplit;
						node.disjunction_index = *disj_idx;
						node.left_child        = *a.proof_node;
						node.right_child       = *b.proof_node;
						out.proof_node         = static_cast<std::uint32_t>(cert_out->nodes.size());
						cert_out->nodes.push_back(std::move(node));
					}
				}
				else
					out.verdict = SmtVerdict::Unknown;
				return out;
			}

			IntSolution leaf = SolveIntegerLinear(state.lp, rlimit_remaining, 0, cert_out);
			if (leaf.verdict == SmtVerdict::Sat)
			{
				if (VerifyCounterexampleModel(query, leaf.orig_values))
					return leaf;
				out.verdict = SmtVerdict::Unknown;
				return out;
			}
			if (leaf.verdict == SmtVerdict::Unsat && !state.has_unmodeled_goal
			    && goal_is_linear_complete)
			{
				out.verdict    = SmtVerdict::Unsat;
				out.proof_node = leaf.proof_node;
				return out;
			}
			out.verdict = SmtVerdict::Unknown;
			return out;
		}

		// Small-domain exhaustive solver for narrow intervals / small bit-widths (bitwise & nonlinear).
		IntSolution TrySmallDomainSearch(
			const SmtQuery&      query,
			const LinearProblem& lp,
			std::uint64_t&       rlimit_remaining
		)
		{
			IntSolution        out;
			const std::size_t  n = query.Vars().size();
			if (n == 0)
			{
				const std::vector<SmtInt128> empty;
				const ModelCheckStatus       st = CheckCounterexampleModel(query, empty);
				if (st == ModelCheckStatus::Counterexample)
					out.verdict = SmtVerdict::Sat;
				else if (st == ModelCheckStatus::Satisfied)
					out.verdict = SmtVerdict::Unsat;
				else
					out.verdict = SmtVerdict::Unknown;
				return out;
			}
			std::vector<SmtInt128> lo(n);
			std::vector<SmtInt128> hi(n);
			std::uint64_t          product = 1;
			const std::uint64_t    cap     = std::min<std::uint64_t>(rlimit_remaining, 4096);
			for (std::size_t i = 0; i < n; ++i)
			{
				const bool has_lo = VarHasBoundedMin(query.Vars()[i]);
				const bool has_hi = VarHasBoundedMax(query.Vars()[i]);
				SmtInt128  l      = has_lo ? VarMinValue(query.Vars()[i]) : kInt128Min;
				SmtInt128  h      = has_hi ? VarMaxValue(query.Vars()[i]) : kInt128Max;
				bool       got_lo = has_lo;
				bool       got_hi = has_hi;
				if (lp.lower[i])
					if (const auto v = lp.lower[i]->ToInt128(); v && (!got_lo || *v > l))
					{
						l      = *v;
						got_lo = true;
					}
				if (lp.upper[i])
					if (const auto v = lp.upper[i]->ToInt128(); v && (!got_hi || *v < h))
					{
						h      = *v;
						got_hi = true;
					}
				if (!got_lo || !got_hi)
					return out;
				if (l > h)
				{
					out.verdict = SmtVerdict::Unsat;
					return out;
				}
				lo[i] = l;
				hi[i] = h;
				const SmtUInt128 diff =
					static_cast<SmtUInt128>(h) - static_cast<SmtUInt128>(l);
				if (diff >= cap)
					return out;
				const SmtUInt128 span = diff + 1;
				if (span > cap || product > cap / static_cast<std::uint64_t>(span))
					return out;  // Domain too large for exhaustive check.
				product *= static_cast<std::uint64_t>(span);
			}
			std::vector<SmtInt128> cur         = lo;
			bool                   saw_invalid = false;
			std::uint64_t          checked     = 0;
			for (std::uint64_t iter = 0; iter < product && rlimit_remaining > 0; ++iter)
			{
				--rlimit_remaining;
				++checked;
				const ModelCheckStatus st = CheckCounterexampleModel(query, cur);
				if (st == ModelCheckStatus::Counterexample)
				{
					out.verdict     = SmtVerdict::Sat;
					out.orig_values = cur;
					return out;
				}
				if (st == ModelCheckStatus::Invalid)
					saw_invalid = true;
				// Advance odometer.
				std::size_t idx = n;
				while (idx > 0)
				{
					--idx;
					if (cur[idx] < hi[idx])
					{
						++cur[idx];
						break;
					}
					cur[idx] = lo[idx];
				}
			}
			out.verdict = (!saw_invalid && checked == product) ? SmtVerdict::Unsat
			                                                   : SmtVerdict::Unknown;
			return out;
		}

		// Corner-value witness probing for nonlinear/bitwise obligations that fail linear encoding.
		std::optional<std::vector<SmtInt128>> ProbeCounterexample(
			const SmtQuery&      query,
			const LinearProblem& lp,
			std::uint64_t&       rlimit_remaining
		)
		{
			const std::size_t n = query.Vars().size();
			if (n == 0 || n > 8)
				return std::nullopt;
			std::vector<SmtInt128> consts;
			for (const SmtExpr& e: query.Exprs())
				if (e.kind == SmtExprKind::IntConst && consts.size() < 8)
					consts.push_back(e.int_value);

			std::vector<std::vector<SmtInt128>> cands(n);
			for (std::size_t i = 0; i < n; ++i)
			{
				const SmtInt128 tmin = VarMinValue(query.Vars()[i]);
				const SmtInt128 tmax = VarMaxValue(query.Vars()[i]);
				SmtInt128       l    = tmin;
				SmtInt128       h    = tmax;
				if (lp.lower[i])
					if (const auto v = lp.lower[i]->ToInt128(); v && *v > l)
						l = *v;
				if (lp.upper[i])
					if (const auto v = lp.upper[i]->ToInt128(); v && *v < h)
						h = *v;
				if (l > h)
					return std::nullopt;
				auto add = [&](SmtInt128 v)
				{
					if (v < l || v > h)
						return;
					if (std::find(cands[i].begin(), cands[i].end(), v) == cands[i].end())
						cands[i].push_back(v);
				};
				add(0);
				add(1);
				add(-1);
				add(l);
				add(h);
				if (l < h)
					add(l + 1);
				if (h > l)
					add(h - 1);
				for (SmtInt128 c: consts)
				{
					add(c);
					if (c < kInt128Max)
						add(c + 1);
					if (c > kInt128Min)
						add(c - 1);
				}
				if (cands[i].size() > 6)
					cands[i].resize(6);
			}
			std::vector<SmtInt128> env(n, 0);
			std::uint64_t          budget = std::min<std::uint64_t>(rlimit_remaining, 2048);
			auto                   dfs    = [&](const auto& self, std::size_t idx) -> bool
			{
				if (budget == 0)
					return false;
				if (idx == n)
				{
					--budget;
					if (rlimit_remaining > 0)
						--rlimit_remaining;
					return VerifyCounterexampleModel(query, env);
				}
				for (SmtInt128 v: cands[idx])
				{
					env[idx] = v;
					if (self(self, idx + 1))
						return true;
				}
				return false;
			};
			if (dfs(dfs, 0))
				return env;
			return std::nullopt;
		}

		class BuiltinSmtBackend final : public SmtBackend
		{
		public:
			std::string Version() const override { return "rhenium-builtin-lia-v2"; }

			SmtResult Check(const SmtQuery& query, std::uint64_t rlimit) override
			{
				SmtResult res;
				res.solver_version = Version();
				const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, rlimit);
				res.vc_hash                    = canonical.hash;
				if (query.Goal() == kInvalidSmtExpr || rlimit == 0)
				{
					res.verdict = SmtVerdict::Unknown;
					return res;
				}

				const std::uint64_t start_rlimit = rlimit;
				BranchState         root;
				root.lp.num_vars      = static_cast<std::uint32_t>(query.Vars().size());
				root.lp.num_orig_vars = root.lp.num_vars;
				root.lp.lower.resize(root.lp.num_vars);
				root.lp.upper.resize(root.lp.num_vars);
				root.lp.lower_cid.assign(root.lp.num_vars, LinearProblem::kNoCid);
				root.lp.upper_cid.assign(root.lp.num_vars, LinearProblem::kNoCid);
				for (std::uint32_t i = 0; i < root.lp.num_vars; ++i)
				{
					if (VarHasBoundedMin(query.Vars()[i]))
						root.lp.PushIntLower(i, BigInt::FromInt128(VarMinValue(query.Vars()[i])));
					if (VarHasBoundedMax(query.Vars()[i]))
						root.lp.PushIntUpper(i, BigInt::FromInt128(VarMaxValue(query.Vars()[i])));
				}

				bool overflow = false;
				for (SmtExprId premise: query.Premises())
				{
					// Dropping an unmodeled premise is sound for Unsat (over-approximation),
					// and every Sat model is independently checked against ALL original premises.
					AssertBoolExpr(query, premise, false, false, root, overflow);
					if (overflow)
					{
						res.rlimit_used = start_rlimit - rlimit;
						res.verdict     = SmtVerdict::Unknown;
						return res;
					}
				}
				const bool goal_linear =
					AssertBoolExpr(query, query.Goal(), true, true, root, overflow);
				if (overflow)
				{
					res.rlimit_used = start_rlimit - rlimit;
					res.verdict     = SmtVerdict::Unknown;
					return res;
				}

				// Keep a snapshot of variable bounds after premise/goal tightening for fallbacks.
				const LinearProblem     tightened_bounds = root.lp;
				KernelFarkasCertificate cert;
				cert.vc_hash          = canonical.hash;
				cert.base_constraints = root.lp.audit_constraints;

				unsigned    split_budget = 64;
				IntSolution sol          = SolveBranchTree(
                    query,
                    std::move(root),
                    rlimit,
                    split_budget,
                    goal_linear,
                    &cert
                );
				if (sol.verdict == SmtVerdict::Sat)
				{
					PolishCounterexampleModel(query, sol.orig_values);
					res.verdict     = SmtVerdict::Sat;
					res.model       = FormatModel(query, sol.orig_values);
					res.rlimit_used = start_rlimit - rlimit;
					return res;
				}
				if (sol.verdict == SmtVerdict::Unsat)
				{
					res.verdict     = SmtVerdict::Unsat;
					res.rlimit_used = start_rlimit - rlimit;
					if (sol.proof_node)
					{
						cert.root = *sol.proof_node;
						res.proof = std::move(cert);
					}
					return res;
				}

				// Fallback 1: exact small-domain exhaustive check (handles small-width bitwise & nonlinear).
				IntSolution small = TrySmallDomainSearch(query, tightened_bounds, rlimit);
				if (small.verdict == SmtVerdict::Sat)
				{
					PolishCounterexampleModel(query, small.orig_values);
					res.verdict     = SmtVerdict::Sat;
					res.model       = FormatModel(query, small.orig_values);
					res.rlimit_used = start_rlimit - rlimit;
					return res;
				}
				if (small.verdict == SmtVerdict::Unsat)
				{
					res.verdict     = SmtVerdict::Unsat;
					res.rlimit_used = start_rlimit - rlimit;
					return res;
				}

				// Fallback 2: corner-value probing to surface verified concrete counterexamples.
				if (auto witness = ProbeCounterexample(query, tightened_bounds, rlimit))
				{
					PolishCounterexampleModel(query, *witness);
					res.verdict     = SmtVerdict::Sat;
					res.model       = FormatModel(query, *witness);
					res.rlimit_used = start_rlimit - rlimit;
					return res;
				}

				res.verdict     = SmtVerdict::Unknown;
				res.rlimit_used = start_rlimit - rlimit;
				return res;
			}
		};

		// =========================================================================
		// External SMT-LIB2 Subprocess Backend (Z3 / cvc5 / Bitwuzla / custom)
		// =========================================================================

		std::optional<SmtInt128> ParseSmtIntAtom(std::string_view text)
		{
			while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
				text.remove_prefix(1);
			while (!text.empty() && std::isspace(static_cast<unsigned char>(text.back())))
				text.remove_suffix(1);
			if (text.empty())
				return std::nullopt;
			if (text == "true")
				return SmtInt128{1};
			if (text == "false")
				return SmtInt128{0};
			bool neg = false;
			if (text.size() >= 4 && text.front() == '(' && text.back() == ')')
			{
				text.remove_prefix(1);
				text.remove_suffix(1);
				while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
					text.remove_prefix(1);
				if (!text.empty() && text.front() == '-')
				{
					neg = true;
					text.remove_prefix(1);
					while (!text.empty() && std::isspace(static_cast<unsigned char>(text.front())))
						text.remove_prefix(1);
				}
			}
			else if (text.front() == '-')
			{
				neg = true;
				text.remove_prefix(1);
			}
			if (text.empty())
				return std::nullopt;
			SmtUInt128 mag = 0;
			if (text.size() >= 2 && text[0] == '#' && (text[1] == 'x' || text[1] == 'X'))
			{
				text.remove_prefix(2);
				for (char c: text)
				{
					unsigned d = 0;
					if (c >= '0' && c <= '9')
						d = static_cast<unsigned>(c - '0');
					else if (c >= 'a' && c <= 'f')
						d = 10u + static_cast<unsigned>(c - 'a');
					else if (c >= 'A' && c <= 'F')
						d = 10u + static_cast<unsigned>(c - 'A');
					else
						return std::nullopt;
					mag = (mag << 4) | d;
				}
			}
			else if (text.size() >= 2 && text[0] == '#' && (text[1] == 'b' || text[1] == 'B'))
			{
				text.remove_prefix(2);
				for (char c: text)
				{
					if (c != '0' && c != '1')
						return std::nullopt;
					mag = (mag << 1) | static_cast<unsigned>(c - '0');
				}
			}
			else
			{
				for (char c: text)
				{
					if (c < '0' || c > '9')
						return std::nullopt;
					mag = mag * 10 + static_cast<unsigned>(c - '0');
				}
			}
			if (!neg)
				return static_cast<SmtInt128>(mag);
			if (mag == (SmtUInt128{1} << 127))
				return kInt128Min;
			return -static_cast<SmtInt128>(mag);
		}

		// Parse `(define-fun vN () Int <val>)` entries from SMT-LIB2 get-model output.
		std::unordered_map<std::string, SmtInt128> ParseSmtModel(std::string_view output)
		{
			std::unordered_map<std::string, SmtInt128> parsed;
			std::size_t                                pos = 0;
			while ((pos = output.find("define-fun", pos)) != std::string_view::npos)
			{
				pos += 10;
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				const std::size_t name_begin = pos;
				while (pos < output.size() && !std::isspace(static_cast<unsigned char>(output[pos]))
				       && output[pos] != '(' && output[pos] != ')')
					++pos;
				const std::string name(output.substr(name_begin, pos - name_begin));
				// Skip `()` parameter list.
				const std::size_t lp = output.find('(', pos);
				if (lp == std::string_view::npos)
					break;
				const std::size_t rp = output.find(')', lp);
				if (rp == std::string_view::npos)
					break;
				pos = rp + 1;
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				// Skip return sort (either atom like `Int`/`Bool` or parenthesized `(_ BitVec W)`).
				if (pos < output.size() && output[pos] == '(')
				{
					int depth = 0;
					while (pos < output.size())
					{
						if (output[pos] == '(')
							++depth;
						else if (output[pos] == ')' && --depth == 0)
						{
							++pos;
							break;
						}
						++pos;
					}
				}
				else
				{
					while (pos < output.size()
					       && !std::isspace(static_cast<unsigned char>(output[pos])))
						++pos;
				}
				while (pos < output.size() && std::isspace(static_cast<unsigned char>(output[pos])))
					++pos;
				// Capture value expression (balanced parens or single atom).
				const std::size_t val_begin = pos;
				if (pos < output.size() && output[pos] == '(')
				{
					int depth = 0;
					while (pos < output.size())
					{
						if (output[pos] == '(')
							++depth;
						else if (output[pos] == ')' && --depth == 0)
						{
							++pos;
							break;
						}
						++pos;
					}
				}
				else
				{
					while (pos < output.size()
					       && !std::isspace(static_cast<unsigned char>(output[pos]))
					       && output[pos] != ')')
						++pos;
				}
				const std::string_view val_text = output.substr(val_begin, pos - val_begin);
				if (const auto val = ParseSmtIntAtom(val_text))
					parsed[name] = *val;
			}
			return parsed;
		}

		class ExternalSmtLibBackend final : public SmtBackend
		{
		public:
			ExternalSmtLibBackend(std::string executable, std::vector<std::string> extra_args)
				: m_executable(std::move(executable))
				, m_extra_args(std::move(extra_args))
			{}

			std::string Version() const override
			{
				std::string v = "smtlib2:" + m_executable;
				for (const std::string& arg: m_extra_args)
				{
					v.push_back(' ');
					v += arg;
				}
				return v;
			}

			SmtResult Check(const SmtQuery& query, std::uint64_t rlimit) override
			{
				SmtResult res;
				res.solver_version             = Version();
				const CanonicalSmtVC canonical = CanonicalizeSmtQuery(query, rlimit);
				res.vc_hash                    = canonical.hash;
				// Fail closed on bitwise ops over Int-sorted variables rather than emitting
				// sort-invalid SMT-LIB2.
				if (query.Goal() == kInvalidSmtExpr || rlimit == 0 || canonical.uses_bv)
					return res;

				int in_pipe[2]  = {-1, -1};
				int out_pipe[2] = {-1, -1};
				if (pipe(in_pipe) != 0)
					return res;
				if (pipe(out_pipe) != 0)
				{
					close(in_pipe[0]);
					close(in_pipe[1]);
					return res;
				}

				const pid_t child = fork();
				if (child < 0)
				{
					close(in_pipe[0]);
					close(in_pipe[1]);
					close(out_pipe[0]);
					close(out_pipe[1]);
					return res;
				}
				if (child == 0)
				{
					dup2(in_pipe[0], STDIN_FILENO);
					dup2(out_pipe[1], STDOUT_FILENO);
					const int devnull = open("/dev/null", O_WRONLY);
					if (devnull >= 0)
					{
						dup2(devnull, STDERR_FILENO);
						close(devnull);
					}
					close(in_pipe[0]);
					close(in_pipe[1]);
					close(out_pipe[0]);
					close(out_pipe[1]);
					std::vector<char*> argv;
					argv.push_back(const_cast<char*>(m_executable.c_str()));
					for (const std::string& arg: m_extra_args)
						argv.push_back(const_cast<char*>(arg.c_str()));
					argv.push_back(nullptr);
					execvp(m_executable.c_str(), argv.data());
					_exit(127);
				}

				close(in_pipe[0]);
				close(out_pipe[1]);

				// Write full SMT-LIB2 script and close stdin so solver exits cleanly.
				const std::string& script  = canonical.smtlib2;
				std::size_t        written = 0;
				while (written < script.size())
				{
					const ssize_t n = write(
						in_pipe[1],
						script.data() + written,
						script.size() - written
					);
					if (n <= 0)
						break;
					written += static_cast<std::size_t>(n);
				}
				close(in_pipe[1]);

				// Read stdout with bounded safety timeout (5 seconds) so a hung external solver
				// always fails closed cleanly.
				std::string output;
				char        buf[4096];
				bool        timed_out = false;
				for (;;)
				{
					pollfd pfd{};
					pfd.fd     = out_pipe[0];
					pfd.events = POLLIN;
					const int pr = poll(&pfd, 1, 5000);
					if (pr == 0)
					{
						timed_out = true;
						break;
					}
					if (pr < 0)
						break;
					const ssize_t n = read(out_pipe[0], buf, sizeof(buf));
					if (n <= 0)
						break;
					output.append(buf, static_cast<std::size_t>(n));
					if (output.size() > 1024u * 1024u)
						break;
				}
				close(out_pipe[0]);
				if (timed_out)
					kill(child, SIGKILL);
				int status = 0;
				waitpid(child, &status, 0);
				if (timed_out || !WIFEXITED(status) || WEXITSTATUS(status) != 0)
					return res;

				// Extract first non-empty verdict line.
				std::istringstream lines(output);
				std::string        first_line;
				while (std::getline(lines, first_line))
				{
					while (!first_line.empty()
					       && std::isspace(static_cast<unsigned char>(first_line.back())))
						first_line.pop_back();
					if (!first_line.empty())
						break;
				}
				if (first_line == "unsat")
				{
					res.verdict = SmtVerdict::Unsat;
					return res;
				}
				if (first_line == "sat")
				{
					// Map canonical vN names back to query variable order via canonical mapping.
					const auto parsed_model = ParseSmtModel(output);
					// Reconstruct canonical var order identically to CanonicalizeSmtQuery.
					std::vector<SmtVarId> order;
					std::vector<bool>     seen(query.Vars().size(), false);
					auto visit = [&](const auto& self, SmtExprId eid) -> void
					{
						if (eid >= query.Exprs().size())
							return;
						const SmtExpr& ex = query.Exprs()[eid];
						if (ex.kind == SmtExprKind::Var && ex.var < seen.size() && !seen[ex.var])
						{
							seen[ex.var] = true;
							order.push_back(ex.var);
						}
						if (ex.a != kInvalidSmtExpr)
							self(self, ex.a);
						if (ex.b != kInvalidSmtExpr)
							self(self, ex.b);
						if (ex.c != kInvalidSmtExpr)
							self(self, ex.c);
					};
					visit(visit, query.Goal());
					for (SmtExprId p: query.Premises())
						visit(visit, p);
					for (SmtVarId v = 0; v < query.Vars().size(); ++v)
						if (!seen[v])
							order.push_back(v);

					std::vector<SmtInt128> env(query.Vars().size(), 0);
					for (std::size_t ci = 0; ci < order.size(); ++ci)
					{
						const std::string cname = "v" + std::to_string(ci);
						if (const auto it = parsed_model.find(cname); it != parsed_model.end())
							env[order[ci]] = it->second;
						else
							env[order[ci]] = VarMinValue(query.Vars()[order[ci]]);
					}
					if (VerifyCounterexampleModel(query, env))
					{
						res.verdict = SmtVerdict::Sat;
						res.model   = FormatModel(query, env);
					}
					return res;
				}
				res.verdict = SmtVerdict::Unknown;
				return res;
			}

		private:
			std::string              m_executable;
			std::vector<std::string> m_extra_args;
		};

		// =========================================================================
		// Canonical SMT-LIB2 emission
		// =========================================================================

		std::string FormatSmtLibInt(SmtInt128 value)
		{
			if (value >= 0)
				return FormatSmtInt128(value);
			const SmtUInt128 mag = SmtUInt128{0} - static_cast<SmtUInt128>(value);
			std::string      digits;
			SmtUInt128       tmp = mag;
			while (tmp > 0)
			{
				digits.push_back(static_cast<char>('0' + static_cast<int>(tmp % 10)));
				tmp /= 10;
			}
			std::reverse(digits.begin(), digits.end());
			return "(- " + digits + ")";
		}

		void EmitSmtExpr(
			const SmtQuery&                    query,
			SmtExprId                          id,
			const std::vector<std::uint32_t>&  canon_idx,
			std::ostringstream&                out,
			bool&                              uses_bv,
			bool&                              uses_nia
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
				case SmtExprKind::Neg:
					out << "(- ";
					EmitSmtExpr(query, e.a, canon_idx, out, uses_bv, uses_nia);
					out << ")";
					return;
				case SmtExprKind::Not:
					out << "(not ";
					EmitSmtExpr(query, e.a, canon_idx, out, uses_bv, uses_nia);
					out << ")";
					return;
				case SmtExprKind::Ite:
					out << "(ite ";
					EmitSmtExpr(query, e.a, canon_idx, out, uses_bv, uses_nia);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, uses_bv, uses_nia);
					out << " ";
					EmitSmtExpr(query, e.c, canon_idx, out, uses_bv, uses_nia);
					out << ")";
					return;
				case SmtExprKind::Ne:
					out << "(not (= ";
					EmitSmtExpr(query, e.a, canon_idx, out, uses_bv, uses_nia);
					out << " ";
					EmitSmtExpr(query, e.b, canon_idx, out, uses_bv, uses_nia);
					out << "))";
					return;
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
						uses_nia = true;
					break;
				case SmtExprKind::Div:
					op = "tn_tdiv";
					if (e.b < query.Exprs().size()
					    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
						uses_nia = true;
					break;
				case SmtExprKind::Mod:
					op = "tn_tmod";
					if (e.b < query.Exprs().size()
					    && query.Exprs()[e.b].kind != SmtExprKind::IntConst)
						uses_nia = true;
					break;
				case SmtExprKind::BitAnd:
					op      = "bvand";
					uses_bv = true;
					break;
				case SmtExprKind::BitOr:
					op      = "bvor";
					uses_bv = true;
					break;
				case SmtExprKind::BitXor:
					op      = "bvxor";
					uses_bv = true;
					break;
				case SmtExprKind::Shl:
					op      = "bvshl";
					uses_bv = true;
					break;
				case SmtExprKind::Shr:
					op      = "bvlshr";
					uses_bv = true;
					break;
				case SmtExprKind::Eq: op = "="; break;
				case SmtExprKind::Lt: op = "<"; break;
				case SmtExprKind::Le: op = "<="; break;
				case SmtExprKind::Gt: op = ">"; break;
				case SmtExprKind::Ge: op = ">="; break;
				case SmtExprKind::And: op = "and"; break;
				case SmtExprKind::Or: op = "or"; break;
				case SmtExprKind::Implies: op = "=>"; break;
				default: break;
			}
			out << "(" << op << " ";
			EmitSmtExpr(query, e.a, canon_idx, out, uses_bv, uses_nia);
			out << " ";
			EmitSmtExpr(query, e.b, canon_idx, out, uses_bv, uses_nia);
			out << ")";
		}
	}  // namespace

	std::string FormatSmtInt128(SmtInt128 value)
	{
		if (value == 0)
			return "0";
		const bool neg = value < 0;
		SmtUInt128 mag = neg ? (SmtUInt128{0} - static_cast<SmtUInt128>(value))
		                     : static_cast<SmtUInt128>(value);
		std::string out;
		while (mag > 0)
		{
			out.push_back(static_cast<char>('0' + static_cast<int>(mag % 10)));
			mag /= 10;
		}
		if (neg)
			out.push_back('-');
		std::reverse(out.begin(), out.end());
		return out;
	}

	SmtVarId SmtQuery::AddVar(
		std::string   name,
		std::uint32_t bit_width,
		bool          is_signed,
		bool          is_bool
	)
	{
		const SmtVarId id = static_cast<SmtVarId>(m_vars.size());
		m_vars.push_back(SmtVarDecl{id, std::move(name), bit_width, is_signed, is_bool});
		return id;
	}

	SmtExprId SmtQuery::Var(SmtVarId id)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::Var;
		e.var  = id;
		m_exprs.push_back(e);
		return eid;
	}

	SmtExprId SmtQuery::IntConst(SmtInt128 value)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind      = SmtExprKind::IntConst;
		e.int_value = value;
		m_exprs.push_back(e);
		return eid;
	}

	SmtExprId SmtQuery::BoolConst(bool value)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind     = SmtExprKind::BoolConst;
		e.bool_val = value;
		m_exprs.push_back(e);
		return eid;
	}

	SmtExprId SmtQuery::Unary(SmtExprKind kind, SmtExprId a)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = kind;
		e.a    = a;
		m_exprs.push_back(e);
		return eid;
	}

	SmtExprId SmtQuery::Binary(SmtExprKind kind, SmtExprId a, SmtExprId b)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = kind;
		e.a    = a;
		e.b    = b;
		m_exprs.push_back(e);
		return eid;
	}

	SmtExprId SmtQuery::Ite(SmtExprId cond, SmtExprId then_expr, SmtExprId else_expr)
	{
		const SmtExprId eid = static_cast<SmtExprId>(m_exprs.size());
		SmtExpr         e;
		e.kind = SmtExprKind::Ite;
		e.a    = cond;
		e.b    = then_expr;
		e.c    = else_expr;
		m_exprs.push_back(e);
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
		const std::size_t     n_vars = query.Vars().size();
		std::vector<bool>     seen(n_vars, false);
		std::vector<SmtVarId> order;
		order.reserve(n_vars);
		auto visit = [&](const auto& self, SmtExprId id) -> void
		{
			if (id >= query.Exprs().size())
				return;
			const SmtExpr& e = query.Exprs()[id];
			if (e.kind == SmtExprKind::Var && e.var < n_vars && !seen[e.var])
			{
				seen[e.var] = true;
				order.push_back(e.var);
			}
			if (e.a != kInvalidSmtExpr)
				self(self, e.a);
			if (e.b != kInvalidSmtExpr)
				self(self, e.b);
			if (e.c != kInvalidSmtExpr)
				self(self, e.c);
		};
		visit(visit, query.Goal());
		for (SmtExprId p: query.Premises())
			visit(visit, p);
		for (SmtVarId v = 0; v < n_vars; ++v)
			if (!seen[v])
				order.push_back(v);
		return order;
	}

	CanonicalSmtVC CanonicalizeSmtQuery(const SmtQuery& query, std::uint64_t rlimit)
	{
		CanonicalSmtVC result;
		// Assign canonical indices v0, v1, ... in deterministic first-use order starting from goal.
		const std::size_t          n_vars = query.Vars().size();
		std::vector<std::uint32_t> canon_idx(n_vars, kInvalidSmtVar);
		std::vector<SmtVarId>      order;
		order.reserve(n_vars);
		auto visit = [&](const auto& self, SmtExprId id) -> void
		{
			if (id >= query.Exprs().size())
				return;
			const SmtExpr& e = query.Exprs()[id];
			if (e.kind == SmtExprKind::Var && e.var < n_vars && canon_idx[e.var] == kInvalidSmtVar)
			{
				canon_idx[e.var] = static_cast<std::uint32_t>(order.size());
				order.push_back(e.var);
			}
			if (e.a != kInvalidSmtExpr)
				self(self, e.a);
			if (e.b != kInvalidSmtExpr)
				self(self, e.b);
			if (e.c != kInvalidSmtExpr)
				self(self, e.c);
		};
		visit(visit, query.Goal());
		for (SmtExprId p: query.Premises())
			visit(visit, p);
		for (SmtVarId v = 0; v < n_vars; ++v)
			if (canon_idx[v] == kInvalidSmtVar)
			{
				canon_idx[v] = static_cast<std::uint32_t>(order.size());
				order.push_back(v);
			}

		// Render premises, sort & deduplicate so VC hash is invariant to premise insertion order.
		std::vector<std::string> premise_strs;
		premise_strs.reserve(query.Premises().size());
		for (SmtExprId p: query.Premises())
		{
			std::ostringstream ps;
			EmitSmtExpr(query, p, canon_idx, ps, result.uses_bv, result.uses_nia);
			premise_strs.push_back(ps.str());
		}
		std::sort(premise_strs.begin(), premise_strs.end());
		premise_strs.erase(std::unique(premise_strs.begin(), premise_strs.end()), premise_strs.end());

		std::ostringstream goal_ss;
		EmitSmtExpr(query, query.Goal(), canon_idx, goal_ss, result.uses_bv, result.uses_nia);
		const std::string goal_str = goal_ss.str();

		// Hash payload excludes rlimit so cache key depends purely on canonical logical VC.
		std::ostringstream hash_body;
		hash_body << (result.uses_bv ? "QF_BV" : (result.uses_nia ? "QF_NIA" : "QF_LIA")) << '\n';
		for (std::size_t ci = 0; ci < order.size(); ++ci)
		{
			const SmtVarDecl& decl = query.Vars()[order[ci]];
			hash_body << "v" << ci << ":" << (decl.is_bool ? "B" : (decl.is_signed ? "I" : "U"))
			          << decl.bit_width << '\n';
		}
		for (const std::string& ps: premise_strs)
			hash_body << "P:" << ps << '\n';
		hash_body << "G:" << goal_str << '\n';
		result.hash = Fnv1a64(hash_body.str());

		std::ostringstream smt;
		smt << "(set-option :produce-models true)\n";
		if (rlimit > 0)
			smt << "(set-option :rlimit " << rlimit << ")\n";
		smt << "(set-logic "
		    << (result.uses_bv ? "QF_AUFBVNIA" : (result.uses_nia ? "QF_NIA" : "QF_LIA")) << ")\n";
		// Exact truncating-toward-zero division/remainder definitions matching C/Rhenium semantics
		// (unlike SMT-LIB2 Euclidean `div`/`mod` where `(mod (- 1) 2) == 1` instead of `-1`).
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
		for (std::size_t ci = 0; ci < order.size(); ++ci)
		{
			const SmtVarDecl& decl = query.Vars()[order[ci]];
			smt << "(declare-const v" << ci << " " << (decl.is_bool ? "Bool" : "Int") << ")\n";
			if (!decl.is_bool)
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

	std::unique_ptr<SmtBackend> CreateBuiltinSmtBackend()
	{
		return std::make_unique<BuiltinSmtBackend>();
	}

	std::unique_ptr<SmtBackend> CreateExternalSmtLibBackend(
		std::string              executable,
		std::vector<std::string> extra_args
	)
	{
		return std::make_unique<ExternalSmtLibBackend>(
			std::move(executable),
			std::move(extra_args)
		);
	}

	std::unique_ptr<SmtBackend> CreateSmtBackend(const SmtOptions& options)
	{
		std::string spec = options.solver;
		if (spec.empty() || spec == "auto")
		{
			const char* env_solver = std::getenv("RHENIUM_SMT_SOLVER");
			if (env_solver && env_solver[0] != '\0')
				spec = env_solver;
			else
				spec = "builtin";
		}
		if (spec == "none" || spec == "off")
			return nullptr;
		if (spec == "builtin")
			return CreateBuiltinSmtBackend();
		if (spec == "z3")
			return CreateExternalSmtLibBackend("z3", {"-in"});
		if (spec == "cvc5")
			return CreateExternalSmtLibBackend("cvc5", {"--lang", "smt2", "--produce-models"});
		if (spec == "bitwuzla")
			return CreateExternalSmtLibBackend("bitwuzla", {"--produce-models"});
		return CreateExternalSmtLibBackend(std::move(spec), {});
	}
}  // namespace Rhenium
