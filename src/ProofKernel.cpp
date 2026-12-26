#include "ProofKernel.h"

#include <algorithm>
#include <cmath>
#include <cstring>
#include <fstream>
#include <limits>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint64_t kFnvOffset = 14695981039346656037ULL;
		constexpr std::uint64_t kFnvPrime  = 1099511628211ULL;
		constexpr KernelInt128  kI128Min =
			static_cast<KernelInt128>(KernelUInt128{1} << 127);
		constexpr KernelInt128 kI128Max =
			static_cast<KernelInt128>((KernelUInt128{1} << 127) - 1u);
		constexpr std::uint64_t kU64Max = std::numeric_limits<std::uint64_t>::max();

		void HashByte(std::uint64_t& h, std::uint8_t b)
		{
			h ^= static_cast<std::uint64_t>(b);
			h *= kFnvPrime;
		}

		void HashU32(std::uint64_t& h, std::uint32_t v)
		{
			for (unsigned i = 0; i < 4; ++i)
				HashByte(h, static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
		}

		void HashU64(std::uint64_t& h, std::uint64_t v)
		{
			for (unsigned i = 0; i < 8; ++i)
				HashByte(h, static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
		}

		void HashBytes(std::uint64_t& h, const void* data, std::size_t size)
		{
			const auto* p = static_cast<const std::uint8_t*>(data);
			for (std::size_t i = 0; i < size; ++i)
				HashByte(h, p[i]);
		}

		bool CheckedAdd128(KernelInt128 a, KernelInt128 b, KernelInt128& out)
		{
			if ((b > 0 && a > kI128Max - b) || (b < 0 && a < kI128Min - b))
				return false;
			out = a + b;
			return true;
		}

		bool CheckedSub128(KernelInt128 a, KernelInt128 b, KernelInt128& out)
		{
			if ((b < 0 && a > kI128Max + b) || (b > 0 && a < kI128Min + b))
				return false;
			out = a - b;
			return true;
		}

		bool CheckedNeg128(KernelInt128 a, KernelInt128& out)
		{
			if (a == kI128Min)
				return false;
			out = -a;
			return true;
		}

		bool CheckedMul128(KernelInt128 a, KernelInt128 b, KernelInt128& out)
		{
			if (a == 0 || b == 0)
			{
				out = 0;
				return true;
			}
			const bool          neg = (a < 0) != (b < 0);
			const KernelUInt128 ua  = a < 0 ? KernelUInt128{0} - static_cast<KernelUInt128>(a)
			                                : static_cast<KernelUInt128>(a);
			const KernelUInt128 ub  = b < 0 ? KernelUInt128{0} - static_cast<KernelUInt128>(b)
			                                : static_cast<KernelUInt128>(b);
			const KernelUInt128 lim =
				neg ? (KernelUInt128{1} << 127) : static_cast<KernelUInt128>(kI128Max);
			if (ua > lim / ub)
				return false;
			const KernelUInt128 prod = ua * ub;
			out                      = neg
			                             ? (prod == (KernelUInt128{1} << 127)
			                                    ? kI128Min
			                                    : -static_cast<KernelInt128>(prod))
			                             : static_cast<KernelInt128>(prod);
			return true;
		}

		bool HasCompactIntBounds(std::uint32_t bit_width, bool is_signed)
		{
			if (bit_width == 0)
				return false;
			return is_signed ? bit_width <= 128 : bit_width <= 127;
		}

		KernelInt128 TypeMin128(std::uint32_t bit_width, bool is_signed)
		{
			if (!is_signed)
				return 0;
			if (bit_width >= 128)
				return kI128Min;
			return -(static_cast<KernelInt128>(KernelUInt128{1} << (bit_width - 1u)));
		}

		KernelInt128 TypeMax128(std::uint32_t bit_width, bool is_signed)
		{
			if (is_signed)
			{
				if (bit_width >= 128)
					return kI128Max;
				return static_cast<KernelInt128>((KernelUInt128{1} << (bit_width - 1u)) - 1u);
			}
			if (bit_width >= 127)
				return kI128Max;
			return static_cast<KernelInt128>((KernelUInt128{1} << bit_width) - 1u);
		}

		bool FitsIntType(KernelInt128 value, std::uint32_t bit_width, bool is_signed)
		{
			if (!HasCompactIntBounds(bit_width, is_signed))
				return false;
			return value >= TypeMin128(bit_width, is_signed)
			    && value <= TypeMax128(bit_width, is_signed);
		}

		// =========================================================================
		// Exact Farkas / Branch-and-Bound / Disjunction Proof Tree Verification
		// =========================================================================

		bool VerifyFarkasLeaf(
			const std::vector<KernelLinearConstraint>& active,
			const KernelFarkasLeaf&                    leaf,
			std::string&                               error_out
		)
		{
			if (leaf.multipliers.empty())
			{
				error_out = "Farkas leaf has no multipliers";
				return false;
			}
			std::unordered_map<std::uint32_t, KernelInt128> var_sums;
			KernelInt128                                    rhs_sum = 0;
			for (const auto& [cid, lambda]: leaf.multipliers)
			{
				if (cid >= active.size())
				{
					error_out = "Farkas multiplier references out-of-range constraint index "
					          + std::to_string(cid);
					return false;
				}
				if (lambda <= 0)
				{
					error_out = "Farkas multiplier must be strictly positive";
					return false;
				}
				const KernelLinearConstraint& c = active[cid];
				KernelInt128                  term_rhs = 0;
				if (!CheckedMul128(lambda, c.rhs, term_rhs)
				    || !CheckedAdd128(rhs_sum, term_rhs, rhs_sum))
				{
					error_out = "128-bit overflow while verifying Farkas RHS combination";
					return false;
				}
				for (const auto& [var, coeff]: c.terms)
				{
					KernelInt128 scaled = 0;
					if (!CheckedMul128(lambda, coeff, scaled))
					{
						error_out = "128-bit overflow while scaling Farkas variable coefficient";
						return false;
					}
					auto& acc = var_sums[var];
					if (!CheckedAdd128(acc, scaled, acc))
					{
						error_out = "128-bit overflow while summing Farkas variable coefficient";
						return false;
					}
				}
			}
			for (const auto& [var, sum]: var_sums)
			{
				if (sum != 0)
				{
					error_out = "Farkas linear combination does not cancel variable v"
					          + std::to_string(var);
					return false;
				}
			}
			if (rhs_sum >= 0)
			{
				error_out = "Farkas linear combination RHS is non-negative (no contradiction)";
				return false;
			}
			return true;
		}

		bool VerifySmallDomainNode(
			const std::vector<KernelLinearConstraint>& active,
			const KernelProofNode&                     node,
			std::string&                               error_out
		)
		{
			if (node.small_domain_boxes.empty() || node.small_domain_boxes.size() > 6)
			{
				error_out = "small-domain witness has invalid variable count";
				return false;
			}
			std::uint64_t total_points = 1;
			for (const auto& [var, box]: node.small_domain_boxes)
			{
				(void)var;
				if (box.lo > box.hi)
					return true;  // Empty domain is trivially unsatisfiable.
				KernelInt128 span = 0;
				if (!CheckedSub128(box.hi, box.lo, span) || span < 0 || span > 4096)
				{
					error_out = "small-domain witness box exceeds kernel enumeration limit (4096)";
					return false;
				}
				const std::uint64_t count = static_cast<std::uint64_t>(span) + 1u;
				if (total_points > 4096u / count)
				{
					error_out = "small-domain witness Cartesian product exceeds 4096 points";
					return false;
				}
				total_points *= count;
			}
			// Every variable referenced in active constraints must be covered by the box.
			std::unordered_map<std::uint32_t, std::size_t> var_slot;
			for (std::size_t i = 0; i < node.small_domain_boxes.size(); ++i)
				var_slot[node.small_domain_boxes[i].first] = i;

			// Keep only constraints whose variables all lie inside the finite box.
			std::vector<const KernelLinearConstraint*> covered;
			for (const KernelLinearConstraint& c: active)
			{
				bool all_in_box = true;
				for (const auto& [v, coeff]: c.terms)
				{
					if (coeff != 0 && var_slot.count(v) == 0)
					{
						all_in_box = false;
						break;
					}
				}
				if (all_in_box)
					covered.push_back(&c);
			}
			if (covered.empty())
			{
				error_out = "small-domain witness has no covered constraints";
				return false;
			}

			std::vector<KernelInt128> vals(node.small_domain_boxes.size());
			auto                      recurse = [&](auto&& self, std::size_t idx) -> bool
			{
				if (idx == node.small_domain_boxes.size())
				{
					for (const KernelLinearConstraint* c: covered)
					{
						KernelInt128 lhs = 0;
						bool         ok  = true;
						for (const auto& [v, coeff]: c->terms)
						{
							if (coeff == 0)
								continue;
							KernelInt128 prod = 0;
							if (!CheckedMul128(coeff, vals[var_slot[v]], prod)
							    || !CheckedAdd128(lhs, prod, lhs))
							{
								ok = false;
								break;
							}
						}
						if (ok && lhs > c->rhs)
							return true;  // This constraint refutes the point.
					}
					error_out = "small-domain witness failed: found satisfying integer point";
					return false;
				}
				const KernelInterval box = node.small_domain_boxes[idx].second;
				for (KernelInt128 x = box.lo;; ++x)
				{
					vals[idx] = x;
					if (!self(self, idx + 1))
						return false;
					if (x == box.hi)
						break;
				}
				return true;
			};
			return recurse(recurse, 0);
		}

		bool VerifyFarkasNode(
			const KernelFarkasCertificate&       cert,
			std::uint32_t                        node_idx,
			std::vector<KernelLinearConstraint>& active,
			unsigned                             depth,
			std::size_t&                         steps_remaining,
			std::string&                         error_out
		)
		{
			if (depth > 64 || steps_remaining == 0)
			{
				error_out = "Farkas proof tree exceeds kernel depth or node budget";
				return false;
			}
			--steps_remaining;
			if (node_idx >= cert.nodes.size())
			{
				error_out = "Farkas proof node index out of range";
				return false;
			}
			const KernelProofNode& node = cert.nodes[node_idx];
			switch (node.kind)
			{
				case KernelProofNode::Kind::FarkasLeaf:
					return VerifyFarkasLeaf(active, node.farkas, error_out);
				case KernelProofNode::Kind::SmallDomainCheck:
					return VerifySmallDomainNode(active, node, error_out);
				case KernelProofNode::Kind::IntBoundSplit:
					{
						if (node.split_floor == kI128Max)
						{
							error_out = "IntBoundSplit floor overflows 128-bit successor";
							return false;
						}
						KernelInt128 neg_ceil = 0;
						if (!CheckedNeg128(node.split_floor + 1, neg_ceil))
						{
							error_out = "IntBoundSplit ceiling negation overflows 128-bit";
							return false;
						}
						const std::size_t saved = active.size();
						active.push_back(
							KernelLinearConstraint{{{node.split_var, 1}}, node.split_floor}
						);
						if (!VerifyFarkasNode(
								cert,
								node.left_child,
								active,
								depth + 1,
								steps_remaining,
								error_out
							))
						{
							active.resize(saved);
							return false;
						}
						active.resize(saved);
						active.push_back(KernelLinearConstraint{{{node.split_var, -1}}, neg_ceil});
						const bool right_ok = VerifyFarkasNode(
							cert,
							node.right_child,
							active,
							depth + 1,
							steps_remaining,
							error_out
						);
						active.resize(saved);
						return right_ok;
					}
				case KernelProofNode::Kind::DisjunctionSplit:
					{
						if (node.disjunction_index >= cert.disjunctions.size())
						{
							error_out = "DisjunctionSplit index out of range";
							return false;
						}
						const auto& [branch_a, branch_b] =
							cert.disjunctions[node.disjunction_index];
						const std::size_t saved = active.size();
						active.insert(active.end(), branch_a.begin(), branch_a.end());
						if (!VerifyFarkasNode(
								cert,
								node.left_child,
								active,
								depth + 1,
								steps_remaining,
								error_out
							))
						{
							active.resize(saved);
							return false;
						}
						active.resize(saved);
						active.insert(active.end(), branch_b.begin(), branch_b.end());
						const bool right_ok = VerifyFarkasNode(
							cert,
							node.right_child,
							active,
							depth + 1,
							steps_remaining,
							error_out
						);
						active.resize(saved);
						return right_ok;
					}
			}
			error_out = "unknown Farkas proof node kind";
			return false;
		}

		// =========================================================================
		// Exact Interval Arithmetic, Float Bounds, and Enum Membership Verification
		// =========================================================================

		bool VerifyIntervalWitness(
			VerificationObligationKind kind,
			const ProofWitness&        w,
			std::string&               error_out
		)
		{
			if (w.lhs.lo > w.lhs.hi || (w.has_rhs && w.rhs.lo > w.rhs.hi)
			    || (w.has_third && w.third.lo > w.third.hi))
			{
				error_out = "interval witness has inverted endpoints (lo > hi)";
				return false;
			}
			switch (kind)
			{
				case VerificationObligationKind::ArithmeticFits:
					{
						if (!HasCompactIntBounds(w.target_bit_width, w.target_is_signed))
						{
							error_out = "invalid target integer type in interval witness";
							return false;
						}
						switch (w.operation)
						{
							case VerificationOperation::CheckedNegate:
								{
									KernelInt128 nlo = 0;
									KernelInt128 nhi = 0;
									if (!CheckedNeg128(w.lhs.hi, nlo)
									    || !CheckedNeg128(w.lhs.lo, nhi)
									    || !FitsIntType(nlo, w.target_bit_width, w.target_is_signed)
									    || !FitsIntType(nhi, w.target_bit_width, w.target_is_signed))
									{
										error_out = "checked unary negation interval overflows target type";
										return false;
									}
									return true;
								}
							case VerificationOperation::CheckedAdd:
								{
									KernelInt128 lo = 0;
									KernelInt128 hi = 0;
									if (!w.has_rhs || !CheckedAdd128(w.lhs.lo, w.rhs.lo, lo)
									    || !CheckedAdd128(w.lhs.hi, w.rhs.hi, hi)
									    || !FitsIntType(lo, w.target_bit_width, w.target_is_signed)
									    || !FitsIntType(hi, w.target_bit_width, w.target_is_signed))
									{
										error_out = "checked addition interval overflows target type";
										return false;
									}
									return true;
								}
							case VerificationOperation::CheckedSubtract:
								{
									KernelInt128 lo = 0;
									KernelInt128 hi = 0;
									if (!w.has_rhs || !CheckedSub128(w.lhs.lo, w.rhs.hi, lo)
									    || !CheckedSub128(w.lhs.hi, w.rhs.lo, hi)
									    || !FitsIntType(lo, w.target_bit_width, w.target_is_signed)
									    || !FitsIntType(hi, w.target_bit_width, w.target_is_signed))
									{
										error_out = "checked subtraction interval overflows target type";
										return false;
									}
									return true;
								}
							case VerificationOperation::CheckedMultiply:
								{
									if (!w.has_rhs)
									{
										error_out = "checked multiply witness missing rhs interval";
										return false;
									}
									const KernelInt128 a[2] = {w.lhs.lo, w.lhs.hi};
									const KernelInt128 b[2] = {w.rhs.lo, w.rhs.hi};
									for (int i = 0; i < 2; ++i)
										for (int j = 0; j < 2; ++j)
										{
											KernelInt128 p = 0;
											if (!CheckedMul128(a[i], b[j], p)
											    || !FitsIntType(
													p,
													w.target_bit_width,
													w.target_is_signed
												))
											{
												error_out =
													"checked multiplication interval overflows target type";
												return false;
											}
										}
									return true;
								}
							case VerificationOperation::CheckedShiftLeft:
								{
									if (!w.has_rhs || w.rhs.lo < 0
									    || w.rhs.hi >= static_cast<KernelInt128>(w.target_bit_width))
									{
										error_out = "checked shift-left count out of range";
										return false;
									}
									if (w.rhs.hi >= 127)
									{
										error_out = "checked shift-left amount exceeds 128-bit kernel check";
										return false;
									}
									const KernelInt128 a[2] = {w.lhs.lo, w.lhs.hi};
									const KernelInt128 s[2] = {w.rhs.lo, w.rhs.hi};
									for (int i = 0; i < 2; ++i)
										for (int j = 0; j < 2; ++j)
										{
											const KernelInt128 factor =
												static_cast<KernelInt128>(
													KernelUInt128{1}
													<< static_cast<unsigned>(s[j])
												);
											KernelInt128 p = 0;
											if (!CheckedMul128(a[i], factor, p)
											    || !FitsIntType(
													p,
													w.target_bit_width,
													w.target_is_signed
												))
											{
												error_out = "checked shift-left overflows target type";
												return false;
											}
										}
									return true;
								}
							default:
								error_out = "unsupported arithmetic operation in interval witness";
								return false;
						}
					}
				case VerificationObligationKind::DivisorNonzero:
					if (w.lhs.hi < 0 || w.lhs.lo > 0)
						return true;
					error_out = "divisor interval includes zero";
					return false;
				case VerificationObligationKind::SignedDivisionFits:
					{
						if (!HasCompactIntBounds(w.target_bit_width, true) || !w.has_rhs)
						{
							error_out = "invalid signed division interval witness";
							return false;
						}
						const KernelInt128 tmin = TypeMin128(w.target_bit_width, true);
						if (w.lhs.lo > tmin || w.rhs.hi < -1 || w.rhs.lo > -1)
							return true;
						error_out = "signed division interval does not exclude MIN / -1";
						return false;
					}
				case VerificationObligationKind::ShiftCountInRange:
					if (w.target_bit_width > 0 && w.lhs.lo >= 0
					    && w.lhs.hi < static_cast<KernelInt128>(w.target_bit_width))
						return true;
					error_out = "shift count interval not strictly below bit width";
					return false;
				case VerificationObligationKind::ConversionPreservesValue:
					if (FitsIntType(w.lhs.lo, w.target_bit_width, w.target_is_signed)
					    && FitsIntType(w.lhs.hi, w.target_bit_width, w.target_is_signed))
						return true;
					error_out = "conversion source interval exceeds destination integer bounds";
					return false;
				case VerificationObligationKind::IndexInBounds:
					if (w.has_rhs && w.lhs.lo >= 0 && w.lhs.hi < w.rhs.lo)
						return true;
					error_out = "index interval not proven within [0, len)";
					return false;
				case VerificationObligationKind::SubSliceInBounds:
					if (w.has_rhs && w.has_third && w.lhs.lo >= 0 && w.lhs.hi <= w.rhs.lo
					    && w.rhs.hi <= w.third.lo)
						return true;
					error_out = "sub-slice intervals do not satisfy 0 <= start <= end <= len";
					return false;
				case VerificationObligationKind::AutomaticAllocationFits:
					{
						if (w.lhs.lo < 0)
						{
							error_out = "allocation extent interval may be negative";
							return false;
						}
						const KernelUInt128 uhi = static_cast<KernelUInt128>(w.lhs.hi);
						const KernelUInt128 esz = static_cast<KernelUInt128>(w.element_size);
						if (esz == 0 || uhi <= static_cast<KernelUInt128>(kU64Max) / esz)
							return true;
						error_out = "allocation byte size interval exceeds usize.max";
						return false;
					}
				default:
					error_out = "interval witness used for incompatible obligation kind";
					return false;
			}
		}

		double ApplyFloatRounding(double v, KernelFloatRoundMode mode)
		{
			switch (mode)
			{
				case KernelFloatRoundMode::Trunc: return std::trunc(v);
				case KernelFloatRoundMode::Floor: return std::floor(v);
				case KernelFloatRoundMode::Ceil: return std::ceil(v);
				case KernelFloatRoundMode::Round: return std::round(v);
			}
			return v;
		}

		bool FloatEndpointFitsInteger(
			double        rounded,
			std::uint32_t dest_bits,
			bool          dest_signed
		)
		{
			if (!std::isfinite(rounded) || dest_bits == 0 || dest_bits > 64)
				return false;
			if (dest_signed)
			{
				// Exact powers of two are exactly representable in IEEE binary64.
				const double min_d = -std::ldexp(1.0, static_cast<int>(dest_bits - 1u));
				const double sup_d = std::ldexp(1.0, static_cast<int>(dest_bits - 1u));
				// Strictly `< sup_d` handles binary64 precision boundary (`2^63` overflows i64!).
				return rounded >= min_d && rounded < sup_d;
			}
			const double sup_d = std::ldexp(1.0, static_cast<int>(dest_bits));
			return rounded >= 0.0 && rounded < sup_d;
		}

		bool VerifyFloatIntervalWitness(const ProofWitness& w, std::string& error_out)
		{
			if (!w.float_is_finite || !std::isfinite(w.float_lo) || !std::isfinite(w.float_hi))
			{
				error_out = "float witness does not establish finiteness";
				return false;
			}
			if (w.float_lo > w.float_hi)
			{
				error_out = "float witness has inverted endpoints (lo > hi)";
				return false;
			}
			double lo = w.float_lo;
			double hi = w.float_hi;
			if (w.float_bit_width == 32)
			{
				lo = static_cast<double>(static_cast<float>(lo));
				hi = static_cast<double>(static_cast<float>(hi));
				if (!std::isfinite(lo) || !std::isfinite(hi))
				{
					error_out = "float32 endpoint rounds to infinity";
					return false;
				}
			}
			const double rlo = ApplyFloatRounding(lo, w.float_round_mode);
			const double rhi = ApplyFloatRounding(hi, w.float_round_mode);
			if (!FloatEndpointFitsInteger(rlo, w.target_bit_width, w.target_is_signed)
			    || !FloatEndpointFitsInteger(rhi, w.target_bit_width, w.target_is_signed))
			{
				error_out = "rounded float interval exceeds destination integer bounds";
				return false;
			}
			return true;
		}

		bool VerifyEnumWitness(
			const VerificationModule* module,
			const ProofWitness&       w,
			std::string&              error_out
		)
		{
			if (w.enum_interval.lo > w.enum_interval.hi)
			{
				error_out = "enum witness has inverted endpoints";
				return false;
			}
			const std::vector<std::uint64_t>* cases_ptr = &w.enum_cases;
			std::vector<std::uint64_t>        ir_cases;
			if (module && w.enum_type.IsValid())
			{
				for (const VerificationEnum& e: module->enums)
				{
					if (e.type != w.enum_type)
						continue;
					if (e.first_case + e.case_count <= module->enum_case_values.size())
						ir_cases.assign(
							module->enum_case_values.begin() + e.first_case,
							module->enum_case_values.begin() + e.first_case + e.case_count
						);
					break;
				}
				if (ir_cases.empty())
				{
					error_out = "enum witness references unknown enum type in VerificationIR";
					return false;
				}
				cases_ptr = &ir_cases;
			}
			if (cases_ptr->empty())
			{
				error_out = "enum witness has empty allowed case set";
				return false;
			}
			KernelInt128 span = 0;
			if (!CheckedSub128(w.enum_interval.hi, w.enum_interval.lo, span) || span < 0
			    || span > 1024)
			{
				error_out = "enum witness value interval too wide for kernel verification";
				return false;
			}
			const std::uint64_t mask =
				(w.enum_wrapping && w.target_bit_width > 0 && w.target_bit_width < 64)
					? ((std::uint64_t{1} << w.target_bit_width) - 1u)
					: kU64Max;
			for (KernelInt128 v = w.enum_interval.lo;; ++v)
			{
				if (!w.enum_wrapping && (v < 0 || static_cast<KernelUInt128>(v) > kU64Max))
				{
					error_out = "enum witness value outside non-negative u64 range";
					return false;
				}
				const std::uint64_t candidate = static_cast<std::uint64_t>(v) & mask;
				if (std::find(cases_ptr->begin(), cases_ptr->end(), candidate) == cases_ptr->end())
				{
					error_out = "enum witness value " + std::to_string(candidate)
					          + " is not a declared case";
					return false;
				}
				if (v == w.enum_interval.hi)
					break;
			}
			return true;
		}

		// =========================================================================
		// Independent Obligation Enumeration from VerificationIR
		// =========================================================================

		struct ObligationKey
		{
			std::uint32_t fn   = 0;
			std::uint32_t inst = 0;
			std::uint8_t  kind = 0;

			bool operator==(const ObligationKey& other) const
			{
				return fn == other.fn && inst == other.inst && kind == other.kind;
			}
		};

		struct ObligationKeyHash
		{
			std::size_t operator()(const ObligationKey& k) const
			{
				std::uint64_t h = kFnvOffset;
				HashU32(h, k.fn);
				HashU32(h, k.inst);
				HashByte(h, k.kind);
				return static_cast<std::size_t>(h);
			}
		};

		std::vector<bool> ComputeReachableBlocks(const VerificationFunction& fn)
		{
			std::vector<bool> reachable(fn.blocks.size(), false);
			if (!fn.entry.IsValid() || fn.entry.value >= fn.blocks.size())
				return reachable;
			std::vector<std::uint32_t> worklist;
			worklist.push_back(fn.entry.value);
			reachable[fn.entry.value] = true;
			while (!worklist.empty())
			{
				const std::uint32_t b = worklist.back();
				worklist.pop_back();
				const VerificationTerminator& term = fn.blocks[b].terminator;
				for (std::uint32_t e = 0; e < term.edge_count; ++e)
				{
					const std::uint32_t idx = term.first_edge + e;
					if (idx >= fn.edges.size())
						continue;
					const BlockId to = fn.edges[idx].to;
					if (to.IsValid() && to.value < fn.blocks.size() && !reachable[to.value])
					{
						reachable[to.value] = true;
						worklist.push_back(to.value);
					}
				}
			}
			return reachable;
		}

		// =========================================================================
		// Binary `.rhcert` Codec Helpers
		// =========================================================================

		constexpr char          kCertMagic[4]   = {'R', 'C', 'R', 'T'};
		constexpr std::uint32_t kCertVersion    = 1;

		class ByteWriter
		{
		public:
			void U8(std::uint8_t v) { m_buf.push_back(v); }
			void Bool(bool v) { U8(v ? 1u : 0u); }
			void U32(std::uint32_t v)
			{
				for (unsigned i = 0; i < 4; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
			}
			void U64(std::uint64_t v)
			{
				for (unsigned i = 0; i < 8; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
			}
			void I128(KernelInt128 v)
			{
				const KernelUInt128 u = static_cast<KernelUInt128>(v);
				U64(static_cast<std::uint64_t>(u));
				U64(static_cast<std::uint64_t>(u >> 64u));
			}
			void Double(double d)
			{
				std::uint64_t bits = 0;
				std::memcpy(&bits, &d, sizeof(bits));
				U64(bits);
			}
			void String(const std::string& s)
			{
				U32(static_cast<std::uint32_t>(s.size()));
				m_buf.insert(m_buf.end(), s.begin(), s.end());
			}
			void Span(const SourceSpan& sp)
			{
				U64(sp.begin.offset);
				U32(static_cast<std::uint32_t>(sp.begin.line));
				U32(static_cast<std::uint32_t>(sp.begin.column));
				U64(sp.end.offset);
				U32(static_cast<std::uint32_t>(sp.end.line));
				U32(static_cast<std::uint32_t>(sp.end.column));
			}
			void Constraint(const KernelLinearConstraint& c)
			{
				U32(static_cast<std::uint32_t>(c.terms.size()));
				for (const auto& [v, coeff]: c.terms)
				{
					U32(v);
					I128(coeff);
				}
				I128(c.rhs);
			}
			const std::vector<std::uint8_t>& Data() const { return m_buf; }
			std::vector<std::uint8_t>        Take() { return std::move(m_buf); }

		private:
			std::vector<std::uint8_t> m_buf;
		};

		class ByteReader
		{
		public:
			ByteReader(const std::uint8_t* data, std::size_t size)
				: m_data(data), m_size(size)
			{
			}
			bool Ok() const { return !m_error; }
			bool AtEnd() const { return m_pos == m_size; }

			std::uint8_t U8()
			{
				if (m_pos + 1 > m_size)
				{
					m_error = true;
					return 0;
				}
				return m_data[m_pos++];
			}
			bool Bool() { return U8() != 0; }
			std::uint32_t U32()
			{
				std::uint32_t v = 0;
				for (unsigned i = 0; i < 4; ++i)
					v |= static_cast<std::uint32_t>(U8()) << (i * 8u);
				return v;
			}
			std::uint64_t U64()
			{
				std::uint64_t v = 0;
				for (unsigned i = 0; i < 8; ++i)
					v |= static_cast<std::uint64_t>(U8()) << (i * 8u);
				return v;
			}
			KernelInt128 I128()
			{
				const std::uint64_t lo = U64();
				const std::uint64_t hi = U64();
				return static_cast<KernelInt128>(
					static_cast<KernelUInt128>(lo) | (static_cast<KernelUInt128>(hi) << 64u)
				);
			}
			double Double()
			{
				const std::uint64_t bits = U64();
				double              d    = 0.0;
				std::memcpy(&d, &bits, sizeof(d));
				return d;
			}
			std::string String()
			{
				const std::uint32_t len = U32();
				if (m_error || len > m_size - m_pos)
				{
					m_error = true;
					return {};
				}
				std::string out(reinterpret_cast<const char*>(m_data + m_pos), len);
				m_pos += len;
				return out;
			}
			SourceSpan Span()
			{
				SourceSpan sp;
				sp.begin.offset = static_cast<std::size_t>(U64());
				sp.begin.line   = U32();
				sp.begin.column = U32();
				sp.end.offset   = static_cast<std::size_t>(U64());
				sp.end.line     = U32();
				sp.end.column   = U32();
				return sp;
			}
			KernelLinearConstraint Constraint()
			{
				KernelLinearConstraint c;
				const std::uint32_t    n = U32();
				if (m_error || n > 1024)
				{
					m_error = true;
					return c;
				}
				c.terms.reserve(n);
				for (std::uint32_t i = 0; i < n; ++i)
				{
					const std::uint32_t v     = U32();
					const KernelInt128  coeff = I128();
					c.terms.emplace_back(v, coeff);
				}
				c.rhs = I128();
				return c;
			}

		private:
			const std::uint8_t* m_data  = nullptr;
			std::size_t         m_size  = 0;
			std::size_t         m_pos   = 0;
			bool                m_error = false;
		};

		KernelVerifyResult VerifyObligationsImpl(
			const VerificationModule*  module,
			const ProofCertificate&    certificate,
			const KernelVerifyOptions& options
		)
		{
			KernelVerifyResult res;
			auto               add_error = [&](const SourceSpan& span, std::string msg, std::string detail = {})
			{
				res.diagnostics.push_back(
					Diagnostic{
						DiagnosticSeverity::Error,
						DiagnosticPhase::Prover,
						span,
						std::move(msg),
						std::move(detail),
						"proof_kernel",
						{},
						{},
					}
				);
			};

			if (certificate.format_version != kCertVersion)
			{
				add_error(
					SourceSpan{},
					"unsupported proof certificate version "
						+ std::to_string(certificate.format_version)
				);
				return res;
			}

			if (module)
			{
				const std::uint64_t actual_hash = ComputeVerificationIRHash(*module);
				if (certificate.ir_hash != actual_hash)
				{
					add_error(
						SourceSpan{},
						"proof certificate IR hash mismatch",
						"certificate hash does not match the VerificationModule being verified"
					);
					return res;
				}
			}

			std::unordered_set<ObligationKey, ObligationKeyHash> verified_keys;
			verified_keys.reserve(certificate.obligations.size());

			for (const ObligationCertificate& ob: certificate.obligations)
			{
				++res.total_obligations;
				std::string err;
				bool        ok = false;
				switch (ob.witness.kind)
				{
					case ProofWitnessKind::ConstantEval:
						ok = ob.witness.constant_holds;
						if (!ok)
							err = "constant witness evaluates to false";
						else
						{
							++res.constant_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::IntervalArithmetic:
						ok = VerifyIntervalWitness(ob.kind, ob.witness, err);
						if (ok)
						{
							++res.interval_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::FarkasTree:
						ok = VerifyFarkasCertificate(ob.witness.farkas, err);
						if (ok)
						{
							++res.farkas_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::FloatInterval:
						if (ob.kind != VerificationObligationKind::FloatToIntFits)
							err = "float interval witness attached to non-float obligation";
						else
							ok = VerifyFloatIntervalWitness(ob.witness, err);
						if (ok)
						{
							++res.float_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::EnumMembership:
						if (ob.kind != VerificationObligationKind::ConversionProducesValidEnum)
							err = "enum membership witness attached to non-enum obligation";
						else
							ok = VerifyEnumWitness(module, ob.witness, err);
						if (ok)
						{
							++res.enum_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::DomainStep:
						if (ob.witness.rule_name.empty())
							err = "domain-step witness missing rule identifier";
						else if (options.strict_kernel)
							err = "strict kernel mode rejects non-elementary domain step `"
							    + ob.witness.rule_name + "`";
						else
						{
							ok = true;
							++res.domain_step_accepted;
						}
						break;
				}
				if (!ok)
				{
					add_error(
						ob.span,
						std::string("proof kernel rejected `")
							+ VerificationObligationKindName(ob.kind) + "` certificate",
						std::move(err)
					);
				}
				else if (ob.function_id.IsValid() && ob.instruction_id.IsValid())
				{
					verified_keys.insert(
						ObligationKey{
							ob.function_id.value,
							ob.instruction_id.value,
							static_cast<std::uint8_t>(ob.kind),
						}
					);
				}
			}

			// Independent IR obligation coverage check: ensure no reachable instruction-level
			// proof obligation in VerificationModule was silently dropped by the prover.
			if (module && options.check_ir_coverage)
			{
				auto require_covered = [&](const VerificationFunction&      fn,
				                           std::uint32_t                    inst_idx,
				                           const VerificationInstruction&   inst,
				                           VerificationObligationKind       kind)
				{
					const ObligationKey key{fn.id.value, inst_idx, static_cast<std::uint8_t>(kind)};
					if (verified_keys.count(key) == 0)
					{
						SourceSpan span;
						if (inst.origin.IsValid() && inst.origin.value < module->origins.size())
							span = module->origins[inst.origin.value].span;
						add_error(
							span,
							std::string("proof kernel detected missing certificate for `")
								+ VerificationObligationKindName(kind) + "`",
							"prover omitted an obligation required by VerificationIR"
						);
					}
				};

				for (const VerificationFunction& fn: module->functions)
				{
					if (fn.is_imported || fn.is_extern || fn.is_spec)
						continue;
					const std::vector<bool> reachable = ComputeReachableBlocks(fn);
					for (std::uint32_t b = 0; b < fn.blocks.size(); ++b)
					{
						if (!reachable[b])
							continue;
						for (InstructionId iid = fn.blocks[b].first_instruction; iid.IsValid();)
						{
							if (iid.value >= fn.instructions.size())
								break;
							const VerificationInstruction& inst = fn.instructions[iid.value];
							switch (inst.operation)
							{
								case VerificationOperation::CheckedAdd:
								case VerificationOperation::CheckedSubtract:
								case VerificationOperation::CheckedMultiply:
								case VerificationOperation::CheckedNegate:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::ArithmeticFits
									);
									break;
								case VerificationOperation::CheckedShiftLeft:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::ShiftCountInRange
									);
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::ArithmeticFits
									);
									break;
								case VerificationOperation::WrappingShiftLeft:
								case VerificationOperation::ShiftRight:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::ShiftCountInRange
									);
									break;
								case VerificationOperation::Divide:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::DivisorNonzero
									);
									if (!inst.in_wrapping && inst.type.IsValid()
									    && inst.type.value < module->types.size()
									    && module->types[inst.type.value].is_signed)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::SignedDivisionFits
										);
									break;
								case VerificationOperation::Remainder:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::DivisorNonzero
									);
									break;
								case VerificationOperation::FloatToInt:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::FloatToIntFits
									);
									break;
								case VerificationOperation::Index:
									if (!inst.in_unsafe)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::IndexInBounds
										);
									break;
								case VerificationOperation::SubSlice:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::SubSliceInBounds
									);
									break;
								case VerificationOperation::Assert:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::Assert
									);
									break;
								case VerificationOperation::EnsuresCheck:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::EnsuresClause
									);
									break;
								case VerificationOperation::TerminationCheck:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::TerminationDecreases
									);
									break;
								case VerificationOperation::AllocateAutomatic:
									require_covered(
										fn,
										iid.value,
										inst,
										VerificationObligationKind::AutomaticAllocationFits
									);
									break;
								case VerificationOperation::Convert:
									if (inst.type.IsValid() && inst.type.value < module->types.size())
									{
										const VerificationType& t = module->types[inst.type.value];
										if (!inst.in_wrapping
										    && t.kind != VerificationTypeKind::Bool)
											require_covered(
												fn,
												iid.value,
												inst,
												VerificationObligationKind::ConversionPreservesValue
											);
										if (t.kind == VerificationTypeKind::Enum)
											require_covered(
												fn,
												iid.value,
												inst,
												VerificationObligationKind::ConversionProducesValidEnum
											);
									}
									break;
								case VerificationOperation::LoopInvariant:
									if (inst.invariant_role != VerificationInvariantRole::Assume)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::LoopInvariant
										);
									break;
								case VerificationOperation::StructInvariant:
									if (inst.invariant_role != VerificationInvariantRole::Assume)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::StructInvariant
										);
									break;
								case VerificationOperation::RefinementCheck:
									if (inst.invariant_role != VerificationInvariantRole::Assume)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::RefinementHolds
										);
									break;
								default: break;
							}
							iid = inst.next;
						}
					}
				}
			}

			res.ok = res.diagnostics.empty();
			return res;
		}
	}  // namespace

	const char* VerificationObligationKindName(VerificationObligationKind kind)
	{
		switch (kind)
		{
			case VerificationObligationKind::ArithmeticFits: return "arithmetic_fits";
			case VerificationObligationKind::DivisorNonzero: return "divisor_nonzero";
			case VerificationObligationKind::SignedDivisionFits: return "signed_division_fits";
			case VerificationObligationKind::ShiftCountInRange: return "shift_count_in_range";
			case VerificationObligationKind::ConversionPreservesValue:
				return "conversion_preserves_value";
			case VerificationObligationKind::ConversionProducesValidEnum:
				return "conversion_produces_valid_enum";
			case VerificationObligationKind::FloatToIntFits: return "float_to_int_fits";
			case VerificationObligationKind::IndexInBounds: return "index_in_bounds";
			case VerificationObligationKind::SubSliceInBounds: return "sub_slice_in_bounds";
			case VerificationObligationKind::RawPointerSafety: return "raw_pointer_safety";
			case VerificationObligationKind::RequiresClause: return "requires_clause";
			case VerificationObligationKind::EnsuresClause: return "ensures_clause";
			case VerificationObligationKind::Assert: return "assert";
			case VerificationObligationKind::TerminationDecreases: return "termination_decreases";
			case VerificationObligationKind::LoopInvariant: return "loop_invariant";
			case VerificationObligationKind::StructInvariant: return "struct_invariant";
			case VerificationObligationKind::RefinementHolds: return "refinement_holds";
			case VerificationObligationKind::PossibleCondition: return "possible_condition";
			case VerificationObligationKind::NonredundantRequires: return "nonredundant_requires";
			case VerificationObligationKind::AutomaticExtentFits: return "automatic_extent_fits";
			case VerificationObligationKind::AutomaticAllocationFits:
				return "automatic_allocation_fits";
		}
		return "unknown";
	}

	std::uint64_t ComputeVerificationIRHash(const VerificationModule& module)
	{
		std::uint64_t h = kFnvOffset;
		HashU32(h, static_cast<std::uint32_t>(module.types.size()));
		for (const VerificationType& t: module.types)
		{
			HashByte(h, static_cast<std::uint8_t>(t.kind));
			HashU32(h, t.element.value);
			HashU64(h, t.array_length);
			HashU64(h, t.byte_size);
			HashU32(h, t.bit_width);
			HashByte(h, t.is_signed ? 1u : 0u);
			HashByte(h, t.is_const ? 1u : 0u);
		}
		HashU32(h, static_cast<std::uint32_t>(module.enum_case_values.size()));
		for (std::uint64_t cv: module.enum_case_values)
			HashU64(h, cv);
		HashU32(h, static_cast<std::uint32_t>(module.functions.size()));
		for (const VerificationFunction& fn: module.functions)
		{
			HashU32(h, fn.id.value);
			HashU32(h, fn.return_type.value);
			HashU32(h, fn.entry.value);
			HashByte(h, fn.is_imported ? 1u : 0u);
			HashByte(h, fn.is_extern ? 1u : 0u);
			HashByte(h, fn.is_spec ? 1u : 0u);
			HashByte(h, fn.is_lemma ? 1u : 0u);
			HashU32(h, static_cast<std::uint32_t>(fn.blocks.size()));
			for (const VerificationBlock& blk: fn.blocks)
			{
				HashU32(h, blk.first_instruction.value);
				HashByte(h, static_cast<std::uint8_t>(blk.terminator.kind));
				HashU32(h, blk.terminator.value.value);
				HashU32(h, blk.terminator.first_edge);
				HashU32(h, blk.terminator.edge_count);
			}
			HashU32(h, static_cast<std::uint32_t>(fn.instructions.size()));
			for (const VerificationInstruction& inst: fn.instructions)
			{
				HashByte(h, static_cast<std::uint8_t>(inst.operation));
				HashU32(h, inst.type.value);
				HashU32(h, inst.place.value);
				HashU32(h, inst.callee.value);
				HashU32(h, inst.first_operand);
				HashU32(h, inst.operand_count);
				HashU64(h, inst.immediate);
				HashByte(h, static_cast<std::uint8_t>(inst.invariant_role));
				HashByte(h, inst.in_wrapping ? 1u : 0u);
				HashByte(h, inst.in_unsafe ? 1u : 0u);
				HashByte(h, inst.immediate_negative ? 1u : 0u);
			}
			for (const ValueId& op: fn.operands)
				HashU32(h, op.value);
			for (const VerificationEdge& edge: fn.edges)
			{
				HashU32(h, edge.from.value);
				HashU32(h, edge.to.value);
				HashByte(h, static_cast<std::uint8_t>(edge.kind));
			}
		}
		return h;
	}

	bool VerifyFarkasCertificate(
		const KernelFarkasCertificate& certificate,
		std::string&                   error_out
	)
	{
		if (certificate.nodes.empty())
		{
			error_out = "Farkas certificate has no proof nodes";
			return false;
		}
		std::vector<KernelLinearConstraint> active          = certificate.base_constraints;
		std::size_t                         steps_remaining = 4096;
		return VerifyFarkasNode(
			certificate,
			certificate.root,
			active,
			0,
			steps_remaining,
			error_out
		);
	}

	KernelVerifyResult VerifyProofCertificate(
		const VerificationModule&  module,
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options
	)
	{
		return VerifyObligationsImpl(&module, certificate, options);
	}

	KernelVerifyResult VerifyStandaloneCertificate(
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options
	)
	{
		KernelVerifyOptions standalone_opts = options;
		standalone_opts.check_ir_coverage   = false;
		return VerifyObligationsImpl(nullptr, certificate, standalone_opts);
	}

	std::vector<std::uint8_t> SerializeProofCertificate(const ProofCertificate& certificate)
	{
		ByteWriter w;
		for (char c: kCertMagic)
			w.U8(static_cast<std::uint8_t>(c));
		w.U32(certificate.format_version);
		w.U64(certificate.ir_hash);
		w.String(certificate.module_name);
		w.U32(static_cast<std::uint32_t>(certificate.obligations.size()));
		for (const ObligationCertificate& ob: certificate.obligations)
		{
			w.U32(ob.function_id.value);
			w.U32(ob.block_id.value);
			w.U32(ob.instruction_id.value);
			w.U8(static_cast<std::uint8_t>(ob.kind));
			w.Span(ob.span);
			const ProofWitness& pw = ob.witness;
			w.U8(static_cast<std::uint8_t>(pw.kind));
			switch (pw.kind)
			{
				case ProofWitnessKind::DomainStep:
					w.String(pw.rule_name);
					break;
				case ProofWitnessKind::ConstantEval:
					w.Bool(pw.constant_holds);
					break;
				case ProofWitnessKind::IntervalArithmetic:
					w.U8(static_cast<std::uint8_t>(pw.operation));
					w.I128(pw.lhs.lo);
					w.I128(pw.lhs.hi);
					w.Bool(pw.has_rhs);
					if (pw.has_rhs)
					{
						w.I128(pw.rhs.lo);
						w.I128(pw.rhs.hi);
					}
					w.Bool(pw.has_third);
					if (pw.has_third)
					{
						w.I128(pw.third.lo);
						w.I128(pw.third.hi);
					}
					w.U32(pw.target_bit_width);
					w.Bool(pw.target_is_signed);
					w.U64(pw.element_size);
					break;
				case ProofWitnessKind::FarkasTree:
					{
						const KernelFarkasCertificate& fc = pw.farkas;
						w.U64(fc.vc_hash);
						w.U32(fc.root);
						w.U32(static_cast<std::uint32_t>(fc.base_constraints.size()));
						for (const auto& c: fc.base_constraints)
							w.Constraint(c);
						w.U32(static_cast<std::uint32_t>(fc.disjunctions.size()));
						for (const auto& [a, b]: fc.disjunctions)
						{
							w.U32(static_cast<std::uint32_t>(a.size()));
							for (const auto& c: a)
								w.Constraint(c);
							w.U32(static_cast<std::uint32_t>(b.size()));
							for (const auto& c: b)
								w.Constraint(c);
						}
						w.U32(static_cast<std::uint32_t>(fc.nodes.size()));
						for (const KernelProofNode& node: fc.nodes)
						{
							w.U8(static_cast<std::uint8_t>(node.kind));
							switch (node.kind)
							{
								case KernelProofNode::Kind::FarkasLeaf:
									w.U32(static_cast<std::uint32_t>(node.farkas.multipliers.size()));
									for (const auto& [cid, lam]: node.farkas.multipliers)
									{
										w.U32(cid);
										w.I128(lam);
									}
									break;
								case KernelProofNode::Kind::IntBoundSplit:
									w.U32(node.split_var);
									w.I128(node.split_floor);
									w.U32(node.left_child);
									w.U32(node.right_child);
									break;
								case KernelProofNode::Kind::DisjunctionSplit:
									w.U32(node.disjunction_index);
									w.U32(node.left_child);
									w.U32(node.right_child);
									break;
								case KernelProofNode::Kind::SmallDomainCheck:
									w.U32(static_cast<std::uint32_t>(node.small_domain_boxes.size()));
									for (const auto& [v, box]: node.small_domain_boxes)
									{
										w.U32(v);
										w.I128(box.lo);
										w.I128(box.hi);
									}
									break;
							}
						}
						break;
					}
				case ProofWitnessKind::FloatInterval:
					w.Double(pw.float_lo);
					w.Double(pw.float_hi);
					w.Bool(pw.float_is_finite);
					w.U32(pw.float_bit_width);
					w.U8(static_cast<std::uint8_t>(pw.float_round_mode));
					w.U32(pw.target_bit_width);
					w.Bool(pw.target_is_signed);
					break;
				case ProofWitnessKind::EnumMembership:
					w.U32(pw.enum_type.value);
					w.I128(pw.enum_interval.lo);
					w.I128(pw.enum_interval.hi);
					w.U32(pw.target_bit_width);
					w.Bool(pw.enum_wrapping);
					w.U32(static_cast<std::uint32_t>(pw.enum_cases.size()));
					for (std::uint64_t cv: pw.enum_cases)
						w.U64(cv);
					break;
			}
		}

		std::uint64_t checksum = kFnvOffset;
		HashBytes(checksum, w.Data().data(), w.Data().size());
		w.U64(checksum);
		return w.Take();
	}

	std::optional<ProofCertificate> DeserializeProofCertificate(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	)
	{
		if (!data || size < 16)
		{
			error_out = "proof certificate file is too small";
			return std::nullopt;
		}
		if (std::memcmp(data, kCertMagic, 4) != 0)
		{
			error_out = "invalid proof certificate magic header (expected `RCRT`)";
			return std::nullopt;
		}
		std::uint64_t expected_checksum = kFnvOffset;
		HashBytes(expected_checksum, data, size - 8);
		ByteReader    tail(data + size - 8, 8);
		const std::uint64_t stored_checksum = tail.U64();
		if (stored_checksum != expected_checksum)
		{
			error_out = "proof certificate checksum mismatch (file corrupted or tampered)";
			return std::nullopt;
		}

		ByteReader r(data + 4, size - 12);
		ProofCertificate cert;
		cert.format_version = r.U32();
		if (cert.format_version != kCertVersion)
		{
			error_out = "unsupported proof certificate format version "
			          + std::to_string(cert.format_version);
			return std::nullopt;
		}
		cert.ir_hash     = r.U64();
		cert.module_name = r.String();
		const std::uint32_t ob_count = r.U32();
		if (!r.Ok() || ob_count > 1000000u)
		{
			error_out = "invalid obligation count in proof certificate";
			return std::nullopt;
		}
		cert.obligations.reserve(ob_count);
		for (std::uint32_t i = 0; i < ob_count; ++i)
		{
			ObligationCertificate ob;
			ob.function_id.value    = r.U32();
			ob.block_id.value       = r.U32();
			ob.instruction_id.value = r.U32();
			ob.kind                 = static_cast<VerificationObligationKind>(r.U8());
			ob.span                 = r.Span();
			ProofWitness& pw        = ob.witness;
			pw.kind                 = static_cast<ProofWitnessKind>(r.U8());
			switch (pw.kind)
			{
				case ProofWitnessKind::DomainStep:
					pw.rule_name = r.String();
					break;
				case ProofWitnessKind::ConstantEval:
					pw.constant_holds = r.Bool();
					break;
				case ProofWitnessKind::IntervalArithmetic:
					pw.operation = static_cast<VerificationOperation>(r.U8());
					pw.lhs.lo    = r.I128();
					pw.lhs.hi    = r.I128();
					pw.has_rhs   = r.Bool();
					if (pw.has_rhs)
					{
						pw.rhs.lo = r.I128();
						pw.rhs.hi = r.I128();
					}
					pw.has_third = r.Bool();
					if (pw.has_third)
					{
						pw.third.lo = r.I128();
						pw.third.hi = r.I128();
					}
					pw.target_bit_width = r.U32();
					pw.target_is_signed = r.Bool();
					pw.element_size     = r.U64();
					break;
				case ProofWitnessKind::FarkasTree:
					{
						KernelFarkasCertificate& fc = pw.farkas;
						fc.vc_hash                  = r.U64();
						fc.root                     = r.U32();
						const std::uint32_t bc_n    = r.U32();
						if (!r.Ok() || bc_n > 8192)
						{
							error_out = "invalid Farkas constraint count";
							return std::nullopt;
						}
						fc.base_constraints.reserve(bc_n);
						for (std::uint32_t k = 0; k < bc_n; ++k)
							fc.base_constraints.push_back(r.Constraint());
						const std::uint32_t dj_n = r.U32();
						if (!r.Ok() || dj_n > 2048)
						{
							error_out = "invalid Farkas disjunction count";
							return std::nullopt;
						}
						fc.disjunctions.reserve(dj_n);
						for (std::uint32_t k = 0; k < dj_n; ++k)
						{
							std::vector<KernelLinearConstraint> a;
							std::vector<KernelLinearConstraint> b;
							const std::uint32_t                 na = r.U32();
							if (!r.Ok() || na > 256)
							{
								error_out = "invalid disjunction branch size";
								return std::nullopt;
							}
							a.reserve(na);
							for (std::uint32_t j = 0; j < na; ++j)
								a.push_back(r.Constraint());
							const std::uint32_t nb = r.U32();
							if (!r.Ok() || nb > 256)
							{
								error_out = "invalid disjunction branch size";
								return std::nullopt;
							}
							b.reserve(nb);
							for (std::uint32_t j = 0; j < nb; ++j)
								b.push_back(r.Constraint());
							fc.disjunctions.emplace_back(std::move(a), std::move(b));
						}
						const std::uint32_t node_n = r.U32();
						if (!r.Ok() || node_n > 16384)
						{
							error_out = "invalid Farkas proof node count";
							return std::nullopt;
						}
						fc.nodes.reserve(node_n);
						for (std::uint32_t k = 0; k < node_n; ++k)
						{
							KernelProofNode node;
							node.kind = static_cast<KernelProofNode::Kind>(r.U8());
							switch (node.kind)
							{
								case KernelProofNode::Kind::FarkasLeaf:
									{
										const std::uint32_t mn = r.U32();
										if (!r.Ok() || mn > 4096)
										{
											error_out = "invalid Farkas multiplier count";
											return std::nullopt;
										}
										node.farkas.multipliers.reserve(mn);
										for (std::uint32_t j = 0; j < mn; ++j)
										{
											const std::uint32_t cid = r.U32();
											const KernelInt128  lam = r.I128();
											node.farkas.multipliers.emplace_back(cid, lam);
										}
										break;
									}
								case KernelProofNode::Kind::IntBoundSplit:
									node.split_var   = r.U32();
									node.split_floor = r.I128();
									node.left_child  = r.U32();
									node.right_child = r.U32();
									break;
								case KernelProofNode::Kind::DisjunctionSplit:
									node.disjunction_index = r.U32();
									node.left_child        = r.U32();
									node.right_child       = r.U32();
									break;
								case KernelProofNode::Kind::SmallDomainCheck:
									{
										const std::uint32_t bn = r.U32();
										if (!r.Ok() || bn > 16)
										{
											error_out = "invalid small-domain box count";
											return std::nullopt;
										}
										node.small_domain_boxes.reserve(bn);
										for (std::uint32_t j = 0; j < bn; ++j)
										{
											const std::uint32_t v  = r.U32();
											const KernelInt128  lo = r.I128();
											const KernelInt128  hi = r.I128();
											node.small_domain_boxes.emplace_back(
												v,
												KernelInterval{lo, hi}
											);
										}
										break;
									}
								default:
									error_out = "unknown Farkas proof node kind in certificate";
									return std::nullopt;
							}
							fc.nodes.push_back(std::move(node));
						}
						break;
					}
				case ProofWitnessKind::FloatInterval:
					pw.float_lo         = r.Double();
					pw.float_hi         = r.Double();
					pw.float_is_finite  = r.Bool();
					pw.float_bit_width  = r.U32();
					pw.float_round_mode = static_cast<KernelFloatRoundMode>(r.U8());
					pw.target_bit_width = r.U32();
					pw.target_is_signed = r.Bool();
					break;
				case ProofWitnessKind::EnumMembership:
					{
						pw.enum_type.value   = r.U32();
						pw.enum_interval.lo  = r.I128();
						pw.enum_interval.hi  = r.I128();
						pw.target_bit_width  = r.U32();
						pw.enum_wrapping     = r.Bool();
						const std::uint32_t cn = r.U32();
						if (!r.Ok() || cn > 65536)
						{
							error_out = "invalid enum case count in certificate";
							return std::nullopt;
						}
						pw.enum_cases.reserve(cn);
						for (std::uint32_t k = 0; k < cn; ++k)
							pw.enum_cases.push_back(r.U64());
						break;
					}
				default:
					error_out = "unknown witness kind in proof certificate";
					return std::nullopt;
			}
			if (!r.Ok())
			{
				error_out = "truncated proof certificate payload";
				return std::nullopt;
			}
			cert.obligations.push_back(std::move(ob));
		}
		if (!r.Ok() || !r.AtEnd())
		{
			error_out = "trailing or truncated bytes in proof certificate";
			return std::nullopt;
		}
		return cert;
	}

	bool WriteProofCertificateFile(
		const std::string&      path,
		const ProofCertificate& certificate,
		std::string&            error_out
	)
	{
		const std::vector<std::uint8_t> bytes = SerializeProofCertificate(certificate);
		std::ofstream                   out(path, std::ios::binary | std::ios::trunc);
		if (!out)
		{
			error_out = "cannot open `" + path + "` for writing";
			return false;
		}
		out.write(
			reinterpret_cast<const char*>(bytes.data()),
			static_cast<std::streamsize>(bytes.size())
		);
		if (!out.good())
		{
			error_out = "failed writing proof certificate `" + path + "`";
			return false;
		}
		return true;
	}

	std::optional<ProofCertificate> ReadProofCertificateFile(
		const std::string& path,
		std::string&       error_out
	)
	{
		std::ifstream in(path, std::ios::binary);
		if (!in)
		{
			error_out = "cannot open proof certificate `" + path + "`";
			return std::nullopt;
		}
		std::vector<std::uint8_t> bytes(
			(std::istreambuf_iterator<char>(in)),
			std::istreambuf_iterator<char>()
		);
		return DeserializeProofCertificate(bytes.data(), bytes.size(), error_out);
	}

	std::string FormatProofCertificateSummary(
		const ProofCertificate&   certificate,
		const KernelVerifyResult& result
	)
	{
		std::ostringstream out;
		out << "certificate: " << (certificate.module_name.empty() ? "<unnamed>" : certificate.module_name)
		    << " (v" << certificate.format_version << ", ir_hash=0x" << std::hex
		    << certificate.ir_hash << std::dec << ")\n"
		    << "status: " << (result.ok ? "VERIFIED" : "REJECTED") << "\n"
		    << "obligations: " << result.total_obligations
		    << " (elementary=" << result.elementary_verified
		    << " [interval=" << result.interval_verified
		    << ", farkas=" << result.farkas_verified
		    << ", float=" << result.float_verified
		    << ", enum=" << result.enum_verified
		    << ", const=" << result.constant_verified
		    << "], domain_step=" << result.domain_step_accepted << ")\n";
		return out.str();
	}
}  // namespace Rhenium
