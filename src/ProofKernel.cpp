#include "ProofKernel.h"

#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <limits>
#include <memory>
#include <ostream>
#include <set>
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

		inline bool CheckedAdd128(KernelInt128 a, KernelInt128 b, KernelInt128& out) noexcept
		{
			return !__builtin_add_overflow(a, b, &out);
		}

		inline bool CheckedSub128(KernelInt128 a, KernelInt128 b, KernelInt128& out) noexcept
		{
			return !__builtin_sub_overflow(a, b, &out);
		}

		inline bool CheckedNeg128(KernelInt128 a, KernelInt128& out) noexcept
		{
			if (__builtin_expect(a == kI128Min, 0))
				return false;
			out = -a;
			return true;
		}

		inline bool CheckedMul128(KernelInt128 a, KernelInt128 b, KernelInt128& out) noexcept
		{
			const auto a64 = static_cast<std::int64_t>(a);
			const auto b64 = static_cast<std::int64_t>(b);
			if (__builtin_expect(
					static_cast<KernelInt128>(a64) == a && static_cast<KernelInt128>(b64) == b, 1
				))
			{
				// `(-2^63) * (-2^63) = +2^126 < 2^127 - 1`, so widening 64x64->128 multiply never overflows.
				out = static_cast<KernelInt128>(a64) * static_cast<KernelInt128>(b64);
				return true;
			}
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

		struct FarkasVerifyScratch
		{
			static constexpr std::uint32_t kDenseLimit = 65536u;

			std::vector<KernelInt128>                       dense_sums;
			std::vector<std::uint32_t>                      dense_stamp;
			std::uint32_t                                   epoch = 1u;
			std::vector<std::uint32_t>                      touched_dense;
			// Fallback for sparse large variable IDs (>= kDenseLimit): O(1) open-addressed
			// epoch-stamped hash table pointing into `sparse_sums` (lazy-allocated ONLY if used,
			// fixes F08 quadratic sparse scaling!).
			std::vector<std::pair<std::uint32_t, KernelInt128>> sparse_sums;
			struct SparseSlot
			{
				std::uint32_t var   = 0u;
				std::uint32_t idx   = 0u;
				std::uint32_t stamp = 0u;
			};
			std::vector<SparseSlot> sparse_tbl;
			std::uint32_t           sparse_mask = 0u;

			// Reusable net-term scratch for `VerifySmallDomainNode`.
			std::vector<std::uint32_t> net_slot;
			std::vector<std::uint32_t> net_stamp;
			std::uint32_t              net_epoch = 1u;

			static inline std::uint32_t MixVar(std::uint32_t x) noexcept
			{
				x ^= x >> 16u;
				x *= 0x7feb352du;
				x ^= x >> 15u;
				x *= 0x846ca68bu;
				x ^= x >> 16u;
				return x;
			}

			void BeginLeaf()
			{
				if (++epoch == 0u)
				{
					std::fill(dense_stamp.begin(), dense_stamp.end(), 0u);
					for (SparseSlot& s: sparse_tbl)
						s.stamp = 0u;
					epoch = 1u;
				}
				touched_dense.clear();
				sparse_sums.clear();
			}

			bool AddSparseVar(std::uint32_t var, KernelInt128 scaled)
			{
				if (sparse_tbl.empty())
				{
					sparse_tbl.resize(64u);
					sparse_mask = 63u;
				}
				else if ((sparse_sums.size() + 1u) * 10u >= sparse_tbl.size() * 7u)
				{
					const std::size_t       nc = sparse_tbl.size() * 2u;
					std::vector<SparseSlot> next(nc);
					const std::uint32_t     nm = static_cast<std::uint32_t>(nc - 1u);
					for (std::uint32_t i = 0; i < sparse_sums.size(); ++i)
					{
						const std::uint32_t sv = sparse_sums[i].first;
						std::uint32_t       h  = MixVar(sv) & nm;
						while (next[h].stamp == epoch)
							h = (h + 1u) & nm;
						next[h] = SparseSlot{sv, i, epoch};
					}
					sparse_tbl.swap(next);
					sparse_mask = nm;
				}
				std::uint32_t h = MixVar(var) & sparse_mask;
				for (;;)
				{
					SparseSlot& s = sparse_tbl[h];
					if (s.stamp != epoch)
					{
						const std::uint32_t idx = static_cast<std::uint32_t>(sparse_sums.size());
						s                       = SparseSlot{var, idx, epoch};
						sparse_sums.emplace_back(var, scaled);
						return true;
					}
					if (s.var == var)
						return CheckedAdd128(
							sparse_sums[s.idx].second, scaled, sparse_sums[s.idx].second
						);
					h = (h + 1u) & sparse_mask;
				}
			}

			void BeginNetTerms()
			{
				if (++net_epoch == 0u)
				{
					std::fill(net_stamp.begin(), net_stamp.end(), 0u);
					net_epoch = 1u;
				}
			}
		};

		// Exact 320-bit signed two's-complement accumulator (5 x uint64_t limbs, stack-only).
		// Handles exact dot products of up to 6 signed 128-bit terms without overflow or order dependence (F03!).
		struct WideInt320
		{
			std::array<std::uint64_t, 5> w{};

			static WideInt320 FromI128(KernelInt128 v) noexcept
			{
				WideInt320          r;
				const KernelUInt128 u   = static_cast<KernelUInt128>(v);
				const std::uint64_t sgn = (v < 0) ? ~std::uint64_t{0} : 0u;
				r.w[0]                  = static_cast<std::uint64_t>(u);
				r.w[1]                  = static_cast<std::uint64_t>(u >> 64u);
				r.w[2]                  = sgn;
				r.w[3]                  = sgn;
				r.w[4]                  = sgn;
				return r;
			}

			void AddMul128(KernelInt128 a, KernelInt128 b) noexcept
			{
				if (a == 0 || b == 0)
					return;
				const bool          neg = (a < 0) != (b < 0);
				const KernelUInt128 ua  = a < 0 ? (KernelUInt128{0} - static_cast<KernelUInt128>(a))
				                                : static_cast<KernelUInt128>(a);
				const KernelUInt128 ub  = b < 0 ? (KernelUInt128{0} - static_cast<KernelUInt128>(b))
				                                : static_cast<KernelUInt128>(b);
				const std::uint64_t a0  = static_cast<std::uint64_t>(ua);
				const std::uint64_t a1  = static_cast<std::uint64_t>(ua >> 64u);
				const std::uint64_t b0  = static_cast<std::uint64_t>(ub);
				const std::uint64_t b1  = static_cast<std::uint64_t>(ub >> 64u);

				const KernelUInt128 p00 = static_cast<KernelUInt128>(a0) * b0;
				const KernelUInt128 p01 = static_cast<KernelUInt128>(a0) * b1;
				const KernelUInt128 p10 = static_cast<KernelUInt128>(a1) * b0;
				const KernelUInt128 p11 = static_cast<KernelUInt128>(a1) * b1;

				std::array<std::uint64_t, 5> p{};
				p[0]                   = static_cast<std::uint64_t>(p00);
				const KernelUInt128 t1 = (p00 >> 64u)
				                       + static_cast<std::uint64_t>(p01)
				                       + static_cast<std::uint64_t>(p10);
				p[1]                   = static_cast<std::uint64_t>(t1);
				const KernelUInt128 t2 =
					(t1 >> 64u) + (p01 >> 64u) + (p10 >> 64u) + static_cast<std::uint64_t>(p11);
				p[2]                   = static_cast<std::uint64_t>(t2);
				const KernelUInt128 t3 = (t2 >> 64u) + (p11 >> 64u);
				p[3]                   = static_cast<std::uint64_t>(t3);
				p[4]                   = static_cast<std::uint64_t>(t3 >> 64u);

				if (neg)
				{
					KernelUInt128 carry = 1u;
					for (std::size_t i = 0; i < 5u; ++i)
					{
						const KernelUInt128 s = static_cast<KernelUInt128>(~p[i]) + carry;
						p[i]                  = static_cast<std::uint64_t>(s);
						carry                 = s >> 64u;
					}
				}
				KernelUInt128 carry = 0u;
				for (std::size_t i = 0; i < 5u; ++i)
				{
					const KernelUInt128 s =
						static_cast<KernelUInt128>(w[i]) + static_cast<KernelUInt128>(p[i]) + carry;
					w[i]  = static_cast<std::uint64_t>(s);
					carry = s >> 64u;
				}
			}

			bool GreaterThanI128(KernelInt128 rhs) const noexcept
			{
				const WideInt320   r  = FromI128(rhs);
				const std::int64_t s0 = static_cast<std::int64_t>(w[4]);
				const std::int64_t s1 = static_cast<std::int64_t>(r.w[4]);
				if (s0 != s1)
					return s0 > s1;
				for (std::size_t i = 4u; i > 0u; --i)
					if (w[i - 1u] != r.w[i - 1u])
						return w[i - 1u] > r.w[i - 1u];
				return false;
			}
		};

		// Zero-copy view of an active linear constraint inside `VerifyFarkasTree`.
		// Avoids heap-allocating or deep-copying `KernelLinearConstraint::terms` on every split!
		using KernelLinearTerm = std::pair<std::uint32_t, KernelInt128>;

		struct ActiveConstraintRef
		{
			const KernelLinearTerm* terms   = nullptr;
			std::size_t             n_terms = 0u;
			KernelInt128            rhs     = 0;
		};

		bool VerifyFarkasLeaf(
			const std::vector<ActiveConstraintRef>& active,
			const KernelFarkasLeaf&                 leaf,
			FarkasVerifyScratch&                    scratch,
			std::size_t&                            coeff_visits_remaining,
			std::string&                            error_out
		)
		{
			if (leaf.multipliers.empty())
			{
				error_out = "Farkas leaf has no multipliers";
				return false;
			}
			scratch.BeginLeaf();
			const std::uint32_t epoch   = scratch.epoch;
			KernelInt128        rhs_sum = 0;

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
				const ActiveConstraintRef& c = active[cid];
				// Aggregate coefficient-visit budget prevents amplification from repeating long rows (F08!).
				const std::size_t visit_cost = c.n_terms + 1u;
				if (__builtin_expect(visit_cost > coeff_visits_remaining, 0))
				{
					error_out = "Farkas proof verification exceeded coefficient-visit budget";
					return false;
				}
				coeff_visits_remaining -= visit_cost;
				KernelInt128 term_rhs = 0;
				if (!CheckedMul128(lambda, c.rhs, term_rhs)
				    || !CheckedAdd128(rhs_sum, term_rhs, rhs_sum))
				{
					error_out = "128-bit overflow while verifying Farkas RHS combination";
					return false;
				}
				const KernelLinearTerm* const tdata = c.terms;
				const std::size_t             tlen  = c.n_terms;
				for (std::size_t ti = 0; ti < tlen; ++ti)
				{
					const std::uint32_t var    = tdata[ti].first;
					const KernelInt128  coeff  = tdata[ti].second;
					KernelInt128        scaled = 0;
					if (!CheckedMul128(lambda, coeff, scaled))
					{
						error_out = "128-bit overflow while scaling Farkas variable coefficient";
						return false;
					}
					if (var < FarkasVerifyScratch::kDenseLimit)
					{
						if (var >= scratch.dense_stamp.size())
						{
							const std::size_t new_sz =
								std::min<std::size_t>(
									FarkasVerifyScratch::kDenseLimit,
									std::max<std::size_t>(
										static_cast<std::size_t>(var) + 1u,
										scratch.dense_stamp.size() * 2u + 64u
									)
								);
							scratch.dense_stamp.resize(new_sz, 0u);
							scratch.dense_sums.resize(new_sz, 0);
						}
						if (scratch.dense_stamp[var] != epoch)
						{
							scratch.dense_stamp[var] = epoch;
							scratch.dense_sums[var]  = scaled;
							scratch.touched_dense.push_back(var);
						}
						else if (!CheckedAdd128(
									 scratch.dense_sums[var], scaled, scratch.dense_sums[var]
								 ))
						{
							error_out = "128-bit overflow while summing Farkas variable coefficient";
							return false;
						}
					}
					else
					{
						if (!scratch.AddSparseVar(var, scaled))
						{
							error_out = "128-bit overflow while summing Farkas variable coefficient";
							return false;
						}
					}
				}
			}

			bool          has_residual = false;
			std::uint32_t min_res_var  = 0u;
			for (std::uint32_t var: scratch.touched_dense)
			{
				if (scratch.dense_sums[var] != 0)
				{
					if (!has_residual || var < min_res_var)
					{
						has_residual = true;
						min_res_var  = var;
					}
				}
			}
			for (const auto& [var, sum]: scratch.sparse_sums)
			{
				if (sum != 0)
				{
					if (!has_residual || var < min_res_var)
					{
						has_residual = true;
						min_res_var  = var;
					}
				}
			}
			if (has_residual)
			{
				error_out = "Farkas linear combination does not cancel variable v"
				          + std::to_string(min_res_var);
				return false;
			}
			if (rhs_sum >= 0)
			{
				error_out = "Farkas linear combination RHS is non-negative (no contradiction)";
				return false;
			}
			return true;
		}

		bool FloorDiv128(KernelInt128 a, KernelInt128 b, KernelInt128& out)
		{
			if (b <= 0)
				return false;
			KernelInt128 q = a / b;
			KernelInt128 r = a % b;
			if (r < 0)
			{
				if (q == kI128Min)
					return false;
				--q;
			}
			out = q;
			return true;
		}

		bool CeilDiv128(KernelInt128 a, KernelInt128 b, KernelInt128& out)
		{
			if (b <= 0)
				return false;
			KernelInt128 q = a / b;
			KernelInt128 r = a % b;
			if (r > 0)
			{
				if (q == kI128Max)
					return false;
				++q;
			}
			out = q;
			return true;
		}

		inline std::int64_t FloorDiv64(std::int64_t a, std::int64_t b) noexcept
		{
			// Precondition: b > 0, |a| <= INT64_MAX / 2.
			std::int64_t       q = a / b;
			const std::int64_t r = a % b;
			if (r < 0)
				--q;
			return q;
		}

		inline std::int64_t CeilDiv64(std::int64_t a, std::int64_t b) noexcept
		{
			// Precondition: b > 0, |a| <= INT64_MAX / 2.
			std::int64_t       q = a / b;
			const std::int64_t r = a % b;
			if (r > 0)
				++q;
			return q;
		}

		// Aggregate duplicate variable terms in a linear constraint using checked 128-bit
		// arithmetic in O(t) expected time while preserving exact first-occurrence order.
		// Used identically by `VerifySmallDomainNode` and `CollectUsedFarkasRefs` so cancelling
		// terms such as `x - x - y <= -256` can never contribute to enumeration bounds without
		// passing provenance checking.
		bool ComputeConstraintNetTermsWithScratch(
			const KernelLinearTerm*                              terms,
			std::size_t                                          n,
			FarkasVerifyScratch*                                 scratch,
			std::vector<std::pair<std::uint32_t, KernelInt128>>& out_net
		)
		{
			out_net.clear();
			if (n <= 8u)
			{
				for (std::size_t ti = 0; ti < n; ++ti)
				{
					const std::uint32_t v     = terms[ti].first;
					const KernelInt128  coeff = terms[ti].second;
					if (coeff == 0)
						continue;
					bool merged = false;
					for (auto& [nv, nc]: out_net)
					{
						if (nv == v)
						{
							if (!CheckedAdd128(nc, coeff, nc))
								return false;
							merged = true;
							break;
						}
					}
					if (!merged)
						out_net.emplace_back(v, coeff);
				}
			}
			else if (scratch != nullptr)
			{
				scratch->BeginNetTerms();
				const std::uint32_t                            ne = scratch->net_epoch;
				std::unordered_map<std::uint32_t, std::size_t> sparse_slot;
				for (std::size_t ti = 0; ti < n; ++ti)
				{
					const std::uint32_t v     = terms[ti].first;
					const KernelInt128  coeff = terms[ti].second;
					if (coeff == 0)
						continue;
					if (v < FarkasVerifyScratch::kDenseLimit)
					{
						if (v >= scratch->net_stamp.size())
						{
							const std::size_t new_sz =
								std::min<std::size_t>(
									FarkasVerifyScratch::kDenseLimit,
									std::max<std::size_t>(
										static_cast<std::size_t>(v) + 1u,
										scratch->net_stamp.size() * 2u + 64u
									)
								);
							scratch->net_stamp.resize(new_sz, 0u);
							scratch->net_slot.resize(new_sz, 0u);
						}
						if (scratch->net_stamp[v] != ne)
						{
							scratch->net_stamp[v] = ne;
							scratch->net_slot[v]  = static_cast<std::uint32_t>(out_net.size());
							out_net.emplace_back(v, coeff);
						}
						else
						{
							KernelInt128& nc = out_net[scratch->net_slot[v]].second;
							if (!CheckedAdd128(nc, coeff, nc))
								return false;
						}
					}
					else
					{
						auto [it, inserted] = sparse_slot.emplace(v, out_net.size());
						if (inserted)
							out_net.emplace_back(v, coeff);
						else if (!CheckedAdd128(
									 out_net[it->second].second, coeff, out_net[it->second].second
								 ))
							return false;
					}
				}
			}
			else
			{
				std::unordered_map<std::uint32_t, std::size_t> slot_map;
				slot_map.reserve(n);
				for (std::size_t ti = 0; ti < n; ++ti)
				{
					const std::uint32_t v     = terms[ti].first;
					const KernelInt128  coeff = terms[ti].second;
					if (coeff == 0)
						continue;
					auto [it, inserted] = slot_map.emplace(v, out_net.size());
					if (inserted)
						out_net.emplace_back(v, coeff);
					else if (!CheckedAdd128(
								 out_net[it->second].second, coeff, out_net[it->second].second
							 ))
						return false;
				}
			}
			out_net.erase(
				std::remove_if(
					out_net.begin(),
					out_net.end(),
					[](const auto& p) { return p.second == 0; }
				),
				out_net.end()
			);
			return true;
		}

		bool ComputeConstraintNetTerms(
			const KernelLinearConstraint&                        c,
			std::vector<std::pair<std::uint32_t, KernelInt128>>& out_net
		)
		{
			return ComputeConstraintNetTermsWithScratch(c.terms.data(), c.terms.size(), nullptr, out_net);
		}

		bool VerifySmallDomainNode(
			const std::vector<ActiveConstraintRef>& active,
			const KernelProofNode&                  node,
			FarkasVerifyScratch&                    scratch,
			std::string&                            error_out
		)
		{
			const std::size_t n_box = node.small_domain_boxes.size();
			if (n_box == 0u || n_box > 6u)
			{
				error_out = "small-domain witness has invalid variable count";
				return false;
			}

			// Validate box variables (<= 6), check duplicates and endpoints, and compute spans.
			std::array<std::uint32_t, 6>  box_vars{};
			std::array<KernelInterval, 6> box_ints{};
			std::array<std::uint64_t, 6>  box_spans{};
			std::uint64_t                 total_points = 1u;
			for (std::size_t i = 0; i < n_box; ++i)
			{
				const std::uint32_t  var = node.small_domain_boxes[i].first;
				const KernelInterval box = node.small_domain_boxes[i].second;
				for (std::size_t j = 0; j < i; ++j)
				{
					if (box_vars[j] == var)
					{
						error_out = "small-domain witness contains duplicate variable v"
						          + std::to_string(var);
						return false;
					}
				}
				if (box.lo > box.hi)
				{
					error_out = "small-domain witness has inverted box endpoints (lo > hi)";
					return false;
				}
				box_vars[i] = var;
				box_ints[i] = box;
			}

			// Place the variable with the largest span at the innermost slot (`n_box - 1`)
			// so exact 1D interval intersection eliminates the largest axis in O(1) per outer point!
			std::size_t best_last = n_box - 1u;
			for (std::size_t i = 0; i < n_box; ++i)
			{
				KernelInt128 span = 0;
				if (!CheckedSub128(box_ints[i].hi, box_ints[i].lo, span) || span < 0 || span > 4096)
				{
					box_spans[i] = 4097u;
				}
				else
				{
					box_spans[i] = static_cast<std::uint64_t>(span) + 1u;
				}
			}
			for (std::size_t i = 0; i + 1u < n_box; ++i)
			{
				if (box_spans[i] <= 4096u && box_spans[i] > box_spans[best_last])
					best_last = i;
			}
			if (best_last != n_box - 1u)
			{
				std::swap(box_vars[best_last], box_vars[n_box - 1u]);
				std::swap(box_ints[best_last], box_ints[n_box - 1u]);
				std::swap(box_spans[best_last], box_spans[n_box - 1u]);
			}

			auto find_box_slot = [&](std::uint32_t v) -> int
			{
				for (std::size_t i = 0; i < n_box; ++i)
					if (box_vars[i] == v)
						return static_cast<int>(i);
				return -1;
			};

			// Single pass over `active`: derive tightest unary bounds for the <= 6 box variables
			// AND compile every covered constraint into flat 6-slot arrays with pre-checked int64 fast path.
			struct DerivedVarBounds
			{
				bool         has_lo = false;
				bool         has_hi = false;
				KernelInt128 lo     = 0;
				KernelInt128 hi     = 0;
			};
			struct CompiledBoxCon
			{
				std::array<KernelInt128, 5> outer_coeffs{};
				std::array<std::int64_t, 5> outer_coeffs64{};
				std::array<std::uint8_t, 5> outer_slots{};
				std::uint8_t                n_outer      = 0;
				bool                        fast64       = false;
				KernelInt128                last_coeff   = 0;
				std::int64_t                last_coeff64 = 0;
				KernelInt128                rhs          = 0;
				std::int64_t                rhs64        = 0;
			};

			constexpr KernelInt128 kSafe64 = static_cast<KernelInt128>(INT64_MAX / 4);
			auto abs_le_safe64             = [](KernelInt128 v) noexcept -> bool
			{ return v >= -kSafe64 && v <= kSafe64; };

			std::array<KernelInt128, 6> box_max_abs{};
			bool                        all_boxes_safe64 = true;
			for (std::size_t i = 0; i < n_box; ++i)
			{
				if (!abs_le_safe64(box_ints[i].lo) || !abs_le_safe64(box_ints[i].hi))
				{
					all_boxes_safe64 = false;
					box_max_abs[i]   = kI128Max;
				}
				else
				{
					const KernelInt128 a0 = box_ints[i].lo < 0 ? -box_ints[i].lo : box_ints[i].lo;
					const KernelInt128 a1 = box_ints[i].hi < 0 ? -box_ints[i].hi : box_ints[i].hi;
					box_max_abs[i]        = a0 > a1 ? a0 : a1;
				}
			}

			std::array<DerivedVarBounds, 6>                     derived{};
			std::vector<CompiledBoxCon>                         outer_only;
			std::vector<CompiledBoxCon>                         with_last;
			outer_only.reserve(active.size());
			with_last.reserve(active.size());
			std::vector<std::pair<std::uint32_t, KernelInt128>> net_terms;
			const std::size_t                                   last_slot = n_box - 1u;

			for (const ActiveConstraintRef& c: active)
			{
				if (!ComputeConstraintNetTermsWithScratch(c.terms, c.n_terms, &scratch, net_terms))
					continue;
				if (net_terms.size() == 1u)
				{
					const int bslot = find_box_slot(net_terms[0].first);
					if (bslot >= 0)
					{
						const KernelInt128 single_coeff = net_terms[0].second;
						DerivedVarBounds&  db           = derived[static_cast<std::size_t>(bslot)];
						if (single_coeff > 0)
						{
							KernelInt128 hi = 0;
							if (FloorDiv128(c.rhs, single_coeff, hi))
							{
								if (!db.has_hi || hi < db.hi)
								{
									db.has_hi = true;
									db.hi     = hi;
								}
							}
						}
						else if (single_coeff != kI128Min && c.rhs != kI128Min)
						{
							KernelInt128 lo = 0;
							if (CeilDiv128(-c.rhs, -single_coeff, lo))
							{
								if (!db.has_lo || lo > db.lo)
								{
									db.has_lo = true;
									db.lo     = lo;
								}
							}
						}
					}
				}
				CompiledBoxCon cc;
				cc.rhs       = c.rhs;
				bool all_in  = true;
				bool can64   = all_boxes_safe64 && abs_le_safe64(c.rhs);
				KernelInt128 max_base = 0;
				for (const auto& [v, coeff]: net_terms)
				{
					if (coeff == 0)
						continue;
					const int bslot = find_box_slot(v);
					if (bslot < 0)
					{
						all_in = false;
						break;
					}
					if (!abs_le_safe64(coeff))
						can64 = false;
					if (static_cast<std::size_t>(bslot) == last_slot)
					{
						cc.last_coeff = coeff;
					}
					else
					{
						cc.outer_coeffs[cc.n_outer] = coeff;
						cc.outer_slots[cc.n_outer]  = static_cast<std::uint8_t>(bslot);
						if (can64)
						{
							const KernelInt128 ac = coeff < 0 ? -coeff : coeff;
							KernelInt128       p  = 0;
							if (!CheckedMul128(ac, box_max_abs[static_cast<std::size_t>(bslot)], p)
							    || !CheckedAdd128(max_base, p, max_base) || max_base > kSafe64)
								can64 = false;
						}
						++cc.n_outer;
					}
				}
				if (all_in)
				{
					if (can64)
					{
						cc.fast64       = true;
						cc.rhs64        = static_cast<std::int64_t>(cc.rhs);
						cc.last_coeff64 = static_cast<std::int64_t>(cc.last_coeff);
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
							cc.outer_coeffs64[k] = static_cast<std::int64_t>(cc.outer_coeffs[k]);
					}
					if (cc.last_coeff == 0)
						outer_only.push_back(cc);
					else
						with_last.push_back(cc);
				}
			}

			for (std::size_t i = 0; i < n_box; ++i)
			{
				const DerivedVarBounds& db  = derived[i];
				const KernelInterval    box = box_ints[i];
				if (!db.has_lo || !db.has_hi || db.lo < box.lo || db.hi > box.hi)
				{
					error_out = "small-domain witness box for v" + std::to_string(box_vars[i])
					          + " is not entailed by active unary constraints";
					return false;
				}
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

			if (outer_only.empty() && with_last.empty())
			{
				error_out = "small-domain witness has no covered constraints";
				return false;
			}

			std::array<KernelInt128, 6> vals{};
			std::array<std::int64_t, 6> vals64{};
			const CompiledBoxCon* const oo_data = outer_only.data();
			const std::size_t           oo_size = outer_only.size();
			const CompiledBoxCon* const wl_data = with_last.data();
			const std::size_t           wl_size = with_last.size();
			const KernelInterval        last_box = box_ints[last_slot];
			std::vector<std::size_t>    deferred_128;

			// Exact 1D interval-intersection check over the innermost variable `x_{last_slot}`:
			// checks all `span_{last}` values simultaneously in O(#constraints) with zero `__muloti4`
			// calls in the 64-bit fast path, and exact 128-bit fallback for extreme coefficients!
			auto check_inner_axis = [&]() -> bool
			{
				// 1. Check constraints independent of `x_{last}`: any violated one refutes ALL `x_{last}`!
				for (std::size_t ci = 0; ci < oo_size; ++ci)
				{
					const CompiledBoxCon& cc = oo_data[ci];
					if (cc.fast64)
					{
						std::int64_t base = 0;
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
							base += cc.outer_coeffs64[k] * vals64[cc.outer_slots[k]];
						if (base > cc.rhs64)
							return true;
					}
					else
					{
						KernelInt128 base = 0;
						bool         ok   = true;
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
						{
							KernelInt128 prod = 0;
							if (!CheckedMul128(cc.outer_coeffs[k], vals[cc.outer_slots[k]], prod)
							    || !CheckedAdd128(base, prod, base))
							{
								ok = false;
								break;
							}
						}
						if (ok)
						{
							if (base > cc.rhs)
								return true;
						}
						else
						{
							// Exact 320-bit fallback makes outer-only check 100% order-independent (F03!).
							WideInt320 acc;
							for (std::uint8_t k = 0; k < cc.n_outer; ++k)
								acc.AddMul128(cc.outer_coeffs[k], vals[cc.outer_slots[k]]);
							if (acc.GreaterThanI128(cc.rhs))
								return true;
						}
					}
				}

				// 2. Intersect exact integer intervals `[cur_lo, cur_hi]` for `x_{last}`!
				KernelInt128 cur_lo = last_box.lo;
				KernelInt128 cur_hi = last_box.hi;
				deferred_128.clear();

				for (std::size_t ci = 0; ci < wl_size; ++ci)
				{
					const CompiledBoxCon& cc = wl_data[ci];
					if (cc.fast64)
					{
						std::int64_t base = 0;
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
							base += cc.outer_coeffs64[k] * vals64[cc.outer_slots[k]];
						const std::int64_t rem = cc.rhs64 - base;
						if (cc.last_coeff64 > 0)
						{
							const KernelInt128 hi = FloorDiv64(rem, cc.last_coeff64);
							if (hi < cur_hi)
								cur_hi = hi;
						}
						else
						{
							const KernelInt128 lo = CeilDiv64(-rem, -cc.last_coeff64);
							if (lo > cur_lo)
								cur_lo = lo;
						}
						if (cur_lo > cur_hi)
							return true;
					}
					else
					{
						KernelInt128 base = 0;
						bool         ok   = true;
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
						{
							KernelInt128 prod = 0;
							if (!CheckedMul128(cc.outer_coeffs[k], vals[cc.outer_slots[k]], prod)
							    || !CheckedAdd128(base, prod, base))
							{
								ok = false;
								break;
							}
						}
						bool tightened = false;
						if (ok)
						{
							KernelInt128 rem = 0;
							if (CheckedSub128(cc.rhs, base, rem))
							{
								if (cc.last_coeff > 0)
								{
									KernelInt128 hi = 0;
									if (FloorDiv128(rem, cc.last_coeff, hi))
									{
										if (hi < cur_hi)
											cur_hi = hi;
										tightened = true;
									}
								}
								else if (cc.last_coeff != kI128Min && rem != kI128Min)
								{
									KernelInt128 lo = 0;
									if (CeilDiv128(-rem, -cc.last_coeff, lo))
									{
										if (lo > cur_lo)
											cur_lo = lo;
										tightened = true;
									}
								}
							}
						}
						if (!tightened)
							deferred_128.push_back(ci);
						if (cur_lo > cur_hi)
							return true;
					}
				}

				if (deferred_128.empty())
				{
					error_out = "small-domain witness failed: found satisfying integer point";
					return false;
				}
				// Exact 320-bit order-independent fallback for extreme-128-bit constraints over `[cur_lo, cur_hi]` (F03!).
				for (KernelInt128 x = cur_lo;; ++x)
				{
					bool refuted = false;
					for (std::size_t ci: deferred_128)
					{
						const CompiledBoxCon& cc = wl_data[ci];
						WideInt320            acc;
						for (std::uint8_t k = 0; k < cc.n_outer; ++k)
							acc.AddMul128(cc.outer_coeffs[k], vals[cc.outer_slots[k]]);
						acc.AddMul128(cc.last_coeff, x);
						if (acc.GreaterThanI128(cc.rhs))
						{
							refuted = true;
							break;
						}
					}
					if (!refuted)
					{
						error_out = "small-domain witness failed: found satisfying integer point";
						return false;
					}
					if (x == cur_hi)
						break;
				}
				return true;
			};

			auto recurse = [&](auto&& self, std::size_t idx) -> bool
			{
				if (idx == last_slot)
					return check_inner_axis();
				const KernelInterval box = box_ints[idx];
				for (KernelInt128 x = box.lo;; ++x)
				{
					vals[idx]   = x;
					vals64[idx] = static_cast<std::int64_t>(x);
					if (!self(self, idx + 1u))
						return false;
					if (x == box.hi)
						break;
				}
				return true;
			};
			return recurse(recurse, 0u);
		}

		bool VerifyFarkasNode(
			const KernelFarkasCertificate&    cert,
			std::uint32_t                     node_idx,
			std::vector<ActiveConstraintRef>& active,
			unsigned                          depth,
			std::size_t&                      steps_remaining,
			std::size_t&                      coeff_visits_remaining,
			FarkasVerifyScratch&              scratch,
			std::string&                      error_out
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
					return VerifyFarkasLeaf(
						active, node.farkas, scratch, coeff_visits_remaining, error_out
					);
				case KernelProofNode::Kind::SmallDomainCheck:
					return VerifySmallDomainNode(active, node, scratch, error_out);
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
						const std::size_t      saved      = active.size();
						const KernelLinearTerm left_term  = {node.split_var, 1};
						active.push_back(ActiveConstraintRef{&left_term, 1u, node.split_floor});
						if (!VerifyFarkasNode(
								cert,
								node.left_child,
								active,
								depth + 1,
								steps_remaining,
								coeff_visits_remaining,
								scratch,
								error_out
							))
						{
							active.resize(saved);
							return false;
						}
						active.resize(saved);
						const KernelLinearTerm right_term = {node.split_var, -1};
						active.push_back(ActiveConstraintRef{&right_term, 1u, neg_ceil});
						const bool right_ok = VerifyFarkasNode(
							cert,
							node.right_child,
							active,
							depth + 1,
							steps_remaining,
							coeff_visits_remaining,
							scratch,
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
						for (const KernelLinearConstraint& c: branch_a)
							active.push_back(ActiveConstraintRef{c.terms.data(), c.terms.size(), c.rhs});
						if (!VerifyFarkasNode(
								cert,
								node.left_child,
								active,
								depth + 1,
								steps_remaining,
								coeff_visits_remaining,
								scratch,
								error_out
							))
						{
							active.resize(saved);
							return false;
						}
						active.resize(saved);
						for (const KernelLinearConstraint& c: branch_b)
							active.push_back(ActiveConstraintRef{c.terms.data(), c.terms.size(), c.rhs});
						const bool right_ok = VerifyFarkasNode(
							cert,
							node.right_child,
							active,
							depth + 1,
							steps_remaining,
							coeff_visits_remaining,
							scratch,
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
				// Sound outward rounding to IEEE binary32: round `lo` downward and `hi`
				// upward so the verified box encloses every representable binary32 value.
				float f_lo = static_cast<float>(lo);
				if (std::isfinite(f_lo) && static_cast<double>(f_lo) > lo)
					f_lo = std::nextafterf(f_lo, -std::numeric_limits<float>::infinity());
				float f_hi = static_cast<float>(hi);
				if (std::isfinite(f_hi) && static_cast<double>(f_hi) < hi)
					f_hi = std::nextafterf(f_hi, std::numeric_limits<float>::infinity());
				lo = static_cast<double>(f_lo);
				hi = static_cast<double>(f_hi);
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
			std::uint32_t fn           = 0;
			std::uint32_t inst         = 0;
			std::uint8_t  kind         = 0;
			std::uint32_t clause_index = 0;

			bool operator==(const ObligationKey& other) const
			{
				return fn == other.fn && inst == other.inst && kind == other.kind
				    && clause_index == other.clause_index;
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
				HashU32(h, k.clause_index);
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
		constexpr std::uint32_t kCertVersion    = kProofCertificateVersion;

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
			void String(std::string_view s)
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

		// =========================================================================
		// Independent Forward RPO CFG + SSA IR Provenance Analyzer
		// =========================================================================

		std::string_view KernelModuleString(
			const VerificationModule& module,
			VerificationStringId      id
		)
		{
			if (!id.IsValid() || id.value >= module.strings.size())
				return {};
			const VerificationString& rec = module.strings[id.value];
			if (rec.offset > module.string_bytes.size()
			    || rec.length > module.string_bytes.size() - rec.offset)
				return {};
			return std::string_view(module.string_bytes.data() + rec.offset, rec.length);
		}

		bool ParseKernelFloatLiteral(
			std::string_view text,
			std::uint32_t    bit_width,
			double&          out
		)
		{
			for (std::string_view suffix: {"float128", "float64", "float32", "float16"})
			{
				if (text.size() > suffix.size()
				    && text.substr(text.size() - suffix.size()) == suffix)
				{
					text.remove_suffix(suffix.size());
					break;
				}
			}
			std::string cleaned;
			cleaned.reserve(text.size());
			for (char c: text)
				if (c != '_')
					cleaned.push_back(c);
			if (cleaned.empty())
				return false;
			char* end = nullptr;
			errno     = 0;
			if (bit_width == 32)
			{
				const float fv = std::strtof(cleaned.c_str(), &end);
				if (end == cleaned.c_str() || *end != '\0')
					return false;
				out = static_cast<double>(fv);
				return true;
			}
			const double dv = std::strtod(cleaned.c_str(), &end);
			if (end == cleaned.c_str() || *end != '\0')
				return false;
			out = dv;
			return true;
		}

		double KernelStepFloatDown(double v, std::uint32_t bit_width)
		{
			if (bit_width == 64)
				return std::nextafter(v, -std::numeric_limits<double>::infinity());
			if (bit_width == 32)
			{
				const float fv = static_cast<float>(v);
				if (static_cast<double>(fv) < v)
					return static_cast<double>(fv);
				return static_cast<double>(
					std::nextafterf(fv, -std::numeric_limits<float>::infinity())
				);
			}
			return v;
		}

		double KernelStepFloatUp(double v, std::uint32_t bit_width)
		{
			if (bit_width == 64)
				return std::nextafter(v, std::numeric_limits<double>::infinity());
			if (bit_width == 32)
			{
				const float fv = static_cast<float>(v);
				if (static_cast<double>(fv) > v)
					return static_cast<double>(fv);
				return static_cast<double>(
					std::nextafterf(fv, std::numeric_limits<float>::infinity())
				);
			}
			return v;
		}

		struct OptInterval
		{
			bool         known = false;
			KernelInt128 lo    = 0;
			KernelInt128 hi    = 0;

			static OptInterval Unknown() { return {}; }
			static OptInterval Exact(KernelInt128 v) { return {true, v, v}; }
			static OptInterval Range(KernelInt128 l, KernelInt128 h) { return {true, l, h}; }
		};

		OptInterval IntersectOptIv(OptInterval a, OptInterval b, bool& empty_out)
		{
			if (!a.known)
				return b;
			if (!b.known)
				return a;
			const KernelInt128 lo = std::max(a.lo, b.lo);
			const KernelInt128 hi = std::min(a.hi, b.hi);
			if (lo > hi)
			{
				empty_out = true;
				return OptInterval::Unknown();
			}
			return OptInterval::Range(lo, hi);
		}

		OptInterval JoinOptIv(OptInterval a, OptInterval b)
		{
			if (!a.known || !b.known)
				return OptInterval::Unknown();
			return OptInterval::Range(std::min(a.lo, b.lo), std::max(a.hi, b.hi));
		}

		OptInterval KernelDeclaredInterval(
			const VerificationModule& module,
			VerificationTypeId        tid
		)
		{
			if (!tid.IsValid() || tid.value >= module.types.size())
				return OptInterval::Unknown();
			const VerificationType& t = module.types[tid.value];
			if (t.kind == VerificationTypeKind::Bool)
				return OptInterval::Range(0, 1);
			if (t.kind == VerificationTypeKind::Integer || t.kind == VerificationTypeKind::Enum)
			{
				if (HasCompactIntBounds(t.bit_width, t.is_signed))
					return OptInterval::Range(
						TypeMin128(t.bit_width, t.is_signed),
						TypeMax128(t.bit_width, t.is_signed)
					);
				return OptInterval::Unknown();
			}
			if (t.kind == VerificationTypeKind::Vector && t.element.IsValid()
			    && t.element.value < module.types.size())
				return KernelDeclaredInterval(module, t.element);
			return OptInterval::Unknown();
		}

		OptInterval KernelConstElementRange(const VerificationRegion& region)
		{
			if (!region.has_const_element_range)
				return OptInterval::Unknown();
			const KernelInt128 lo = region.const_element_min_neg
			                          ? -static_cast<KernelInt128>(region.const_element_min_mag)
			                          : static_cast<KernelInt128>(region.const_element_min_mag);
			const KernelInt128 hi = region.const_element_max_neg
			                          ? -static_cast<KernelInt128>(region.const_element_max_mag)
			                          : static_cast<KernelInt128>(region.const_element_max_mag);
			if (lo > hi)
				return OptInterval::Unknown();
			return OptInterval::Range(lo, hi);
		}

		struct IrFloatBounds
		{
			bool   finite = false;
			bool   has_lo = false;
			bool   has_hi = false;
			double lo     = 0.0;
			double hi     = 0.0;
		};

		IrFloatBounds JoinFloatBounds(const IrFloatBounds& a, const IrFloatBounds& b)
		{
			IrFloatBounds out;
			out.finite = a.finite && b.finite;
			if (a.has_lo && b.has_lo)
			{
				out.has_lo = true;
				out.lo     = std::min(a.lo, b.lo);
			}
			if (a.has_hi && b.has_hi)
			{
				out.has_hi = true;
				out.hi     = std::max(a.hi, b.hi);
			}
			if (out.has_lo && out.has_hi && std::isfinite(out.lo) && std::isfinite(out.hi))
				out.finite = true;
			return out;
		}

		IrFloatBounds IntersectFloatBounds(
			const IrFloatBounds& a,
			const IrFloatBounds& b,
			bool&                empty_out
		)
		{
			IrFloatBounds out;
			out.finite = a.finite || b.finite;
			if (a.has_lo && b.has_lo)
			{
				out.has_lo = true;
				out.lo     = std::max(a.lo, b.lo);
			}
			else if (a.has_lo)
			{
				out.has_lo = true;
				out.lo     = a.lo;
			}
			else if (b.has_lo)
			{
				out.has_lo = true;
				out.lo     = b.lo;
			}
			if (a.has_hi && b.has_hi)
			{
				out.has_hi = true;
				out.hi     = std::min(a.hi, b.hi);
			}
			else if (a.has_hi)
			{
				out.has_hi = true;
				out.hi     = a.hi;
			}
			else if (b.has_hi)
			{
				out.has_hi = true;
				out.hi     = b.hi;
			}
			if (out.has_lo && out.has_hi)
			{
				if (out.lo > out.hi)
					empty_out = true;
				else if (std::isfinite(out.lo) && std::isfinite(out.hi))
					out.finite = true;
			}
			return out;
		}

		KernelLinearConstraint NormalizeLinearConstraint(const KernelLinearConstraint& in)
		{
			std::unordered_map<std::uint32_t, KernelInt128> acc;
			for (const auto& [v, c]: in.terms)
			{
				if (c == 0)
					continue;
				KernelInt128 sum = 0;
				if (!CheckedAdd128(acc[v], c, sum))
					return in;
				acc[v] = sum;
			}
			KernelLinearConstraint out;
			out.rhs = in.rhs;
			out.terms.reserve(acc.size());
			for (const auto& [v, c]: acc)
				if (c != 0)
					out.terms.emplace_back(v, c);
			std::sort(
				out.terms.begin(),
				out.terms.end(),
				[](const auto& a, const auto& b) { return a.first < b.first; }
			);
			return out;
		}

		bool LinearConstraintEqual(const KernelLinearConstraint& a, const KernelLinearConstraint& b)
		{
			return a.rhs == b.rhs && a.terms == b.terms;
		}

		std::optional<std::uint64_t> KernelAutomaticElementSize(
			VerificationTypeId        type_id,
			const VerificationModule& module,
			unsigned                  depth = 0u
		)
		{
			if (depth > 32u || !type_id.IsValid() || type_id.value >= module.types.size())
				return std::nullopt;
			const VerificationType& type = module.types[type_id.value];
			auto rounded_integer_bytes = [](std::uint32_t bit_width)
				-> std::optional<std::uint64_t>
			{
				if (bit_width == 0u)
					return std::nullopt;
				const std::uint64_t bytes =
					std::max<std::uint64_t>(1u, (static_cast<std::uint64_t>(bit_width) + 7u) / 8u);
				std::uint64_t rounded = 1u;
				while (rounded < bytes)
				{
					if (rounded > kU64Max / 2u)
						return std::nullopt;
					rounded *= 2u;
				}
				return rounded;
			};

			switch (type.kind)
			{
				case VerificationTypeKind::Bool: return 1u;
				case VerificationTypeKind::Integer:
				case VerificationTypeKind::Enum: return rounded_integer_bytes(type.bit_width);
				case VerificationTypeKind::Float:
					if (type.bit_width == 0u || (type.bit_width % 8u) != 0u)
						return std::nullopt;
					return static_cast<std::uint64_t>(type.bit_width / 8u);
				case VerificationTypeKind::Vector:
				case VerificationTypeKind::VectorMask:
					if (type.byte_size == 0u)
						return std::nullopt;
					return type.byte_size;
				case VerificationTypeKind::Pointer: return 8u;
				case VerificationTypeKind::Slice: return 16u;
				case VerificationTypeKind::Struct:
				case VerificationTypeKind::Union: return type.byte_size;
				case VerificationTypeKind::Array:
					{
						const auto elem =
							KernelAutomaticElementSize(type.element, module, depth + 1u);
						if (!elem
						    || (type.array_length != 0u && *elem > kU64Max / type.array_length))
							return std::nullopt;
						return *elem * type.array_length;
					}
				default: return std::nullopt;
			}
		}

		bool LinearConstraintImpliedBySingle(
			const KernelLinearConstraint& target,
			const KernelLinearConstraint& premise
		)
		{
			if (target.terms.size() != premise.terms.size())
				return false;
			if (target.terms.empty())
				return target.rhs >= premise.rhs;
			KernelInt128 scale_num = 0;
			KernelInt128 scale_den = 0;
			for (std::size_t i = 0; i < target.terms.size(); ++i)
			{
				if (target.terms[i].first != premise.terms[i].first)
					return false;
				const KernelInt128 tc = target.terms[i].second;
				const KernelInt128 pc = premise.terms[i].second;
				if ((tc < 0) != (pc < 0))
					return false;
				KernelInt128 atc = tc;
				KernelInt128 apc = pc;
				if (tc < 0 && !CheckedNeg128(tc, atc))
					return false;
				if (pc < 0 && !CheckedNeg128(pc, apc))
					return false;
				if (i == 0)
				{
					scale_num = atc;
					scale_den = apc;
					if (scale_den == 0 || scale_num == 0)
						return false;
				}
				else
				{
					KernelInt128 lhs_p = 0;
					KernelInt128 rhs_p = 0;
					if (!CheckedMul128(atc, scale_den, lhs_p)
					    || !CheckedMul128(apc, scale_num, rhs_p) || lhs_p != rhs_p)
						return false;
				}
			}
			KernelInt128 lhs_r = 0;
			KernelInt128 rhs_r = 0;
			if (!CheckedMul128(target.rhs, scale_den, lhs_r)
			    || !CheckedMul128(premise.rhs, scale_num, rhs_r))
				return false;
			return lhs_r >= rhs_r;
		}

		bool IsTautologicalLinearDisjunction(
			const std::vector<KernelLinearConstraint>& a,
			const std::vector<KernelLinearConstraint>& b
		)
		{
			// An empty conjunction is `True`: `True || B` and `A || True` are tautologies
			// (the empty branch adds zero constraints to its child, which must already be UNSAT).
			if (a.empty() || b.empty())
				return true;
			if (a.size() == 1)
			{
				const KernelLinearConstraint na = NormalizeLinearConstraint(a[0]);
				if (na.terms.empty() && na.rhs >= 0)
					return true;
			}
			if (b.size() == 1)
			{
				const KernelLinearConstraint nb = NormalizeLinearConstraint(b[0]);
				if (nb.terms.empty() && nb.rhs >= 0)
					return true;
			}
			if (a.size() != 1 || b.size() != 1)
				return false;
			const KernelLinearConstraint na = NormalizeLinearConstraint(a[0]);
			const KernelLinearConstraint nb = NormalizeLinearConstraint(b[0]);
			if (na.terms.size() != nb.terms.size() || na.terms.empty())
				return false;
			for (std::size_t i = 0; i < na.terms.size(); ++i)
			{
				KernelInt128 neg_c = 0;
				if (na.terms[i].first != nb.terms[i].first
				    || !CheckedNeg128(na.terms[i].second, neg_c) || nb.terms[i].second != neg_c)
					return false;
			}
			KernelInt128 sum_rhs = 0;
			if (!CheckedAdd128(na.rhs, nb.rhs, sum_rhs))
				return false;
			return sum_rhs >= -1;
		}

		class IrProvenanceAnalyzer
		{
		public:
			struct IrState
			{
				bool                                            reachable     = false;
				bool                                            contradictory = false;
				std::unordered_map<std::uint32_t, OptInterval>  val_iv;
				std::unordered_map<std::uint32_t, OptInterval>  place_iv;
				std::unordered_map<std::uint32_t, OptInterval>  val_len_iv;
				std::unordered_map<std::uint32_t, OptInterval>  place_len_iv;
				std::unordered_map<std::uint32_t, OptInterval>  region_elem_iv;
				std::unordered_map<std::uint32_t, IrFloatBounds> val_float;
				std::unordered_map<std::uint32_t, IrFloatBounds> place_float;
				std::unordered_map<std::uint32_t, std::uint32_t> val_place_alias;
				std::unordered_map<std::uint32_t, std::uint32_t> val_len_of_val;
				std::unordered_map<std::uint32_t, std::uint32_t> val_len_of_place;
				std::unordered_map<std::uint32_t, std::uint32_t> place_alias;
				std::unordered_map<std::uint32_t, std::uint32_t> place_len_alias;
				std::unordered_map<std::uint32_t, std::uint32_t> val_saved_place;
				std::vector<KernelLinearConstraint>             linear_facts;
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>
				                                                disj_facts;
				std::vector<std::pair<std::uint32_t, bool>>     raw_assumptions;
				bool                                            has_unmodeled_assumption = false;
				struct StateDisj
				{
					std::unordered_map<std::uint32_t, OptInterval>      place_iv_a;
					std::unordered_map<std::uint32_t, OptInterval>      place_iv_b;
					std::vector<std::pair<std::uint32_t, KernelInt128>> excl_a;
					std::vector<std::pair<std::uint32_t, KernelInt128>> excl_b;
					std::vector<KernelLinearConstraint>                 lin_a;
					std::vector<KernelLinearConstraint>                 lin_b;
				};
				std::vector<StateDisj>                          state_disjs;
				// Element-fact cache for constant-index loads `(place_id << 32 | idx) -> iv`,
				// invalidated on any write to the region.
				std::unordered_map<std::uint64_t, OptInterval>  const_elem_iv;
				std::unordered_map<std::uint32_t, std::uint64_t> val_elem_key;
				// Exact constant-step congruence tracking `place_id -> (modulus, residue)`
				// (e.g. `i = 0; i += 2` => `i % 2 == 0`).
				std::unordered_map<std::uint32_t, std::pair<KernelInt128, KernelInt128>> place_mod;
				// Tracked pure `((arg + bias) / d) * m` helper return relations so a later
				// `arg % d == 0` guard can soundly sharpen `d * ret == m * arg`.
				struct ScaledDivRel
				{
					std::uint32_t ret_aid = 0;
					std::uint32_t arg_aid = 0;
					KernelInt128  bias    = 0;
					KernelInt128  d       = 1;
					KernelInt128  m       = 1;
				};
				std::vector<ScaledDivRel> scaled_div_rels;
				// Block-local write tracking (reset at every block entry, not joined across
				// CFG merges) so Phi predecessor-state refinement never reimports facts about
				// places written between the Phi definition and its use.
				std::uint32_t                     cur_block            = ~0u;
				bool                              mem_written_in_block = false;
				std::unordered_set<std::uint32_t> written_places_in_block;
			};

			struct AtomKey
			{
				KernelIrVarKind kind = KernelIrVarKind::Aux;
				std::uint32_t   id   = 0;
				bool            operator==(const AtomKey& o) const
				{
					return kind == o.kind && id == o.id;
				}
			};
			struct AtomKeyHash
			{
				std::size_t operator()(const AtomKey& k) const
				{
					return (static_cast<std::size_t>(k.kind) << 32) ^ k.id;
				}
			};

			struct LinearForm
			{
				bool                                                valid = false;
				std::vector<std::pair<std::uint32_t, KernelInt128>> terms;
				KernelInt128                                        constant = 0;
			};

			IrProvenanceAnalyzer(
				const VerificationModule&                module,
				const VerificationFunction&              fn,
				const std::unordered_set<std::uint32_t>& needed_insts
			)
				: m_module(module), m_fn(fn)
			{
				Build(needed_insts);
			}

			const IrState* PreInstState(std::uint32_t inst_idx) const
			{
				const auto it = m_pre_inst.find(inst_idx);
				return it == m_pre_inst.end() ? nullptr : &it->second;
			}

			bool IsInstUnreachable(std::uint32_t inst_idx) const
			{
				return m_unreachable_insts.count(inst_idx) != 0;
			}

			OptInterval EvalValIv(ValueId v, const IrState& st) const
			{
				if (!v.IsValid() || v.value >= m_fn.values.size())
					return OptInterval::Unknown();
				OptInterval out = OptInterval::Unknown();
				if (auto it = st.val_iv.find(v.value); it != st.val_iv.end() && it->second.known)
					out = it->second;
				const VerificationValue& val = m_fn.values[v.value];
				if (!out.known && val.definition.IsValid()
				    && val.definition.value < m_fn.instructions.size())
				{
					const VerificationInstruction& def = m_fn.instructions[val.definition.value];
					if (def.operation == VerificationOperation::IntegerConstant)
					{
						const KernelInt128 c = def.immediate_negative
						                         ? -static_cast<KernelInt128>(def.immediate)
						                         : static_cast<KernelInt128>(def.immediate);
						return OptInterval::Exact(c);
					}
					if (def.operation == VerificationOperation::BoolConstant)
						return OptInterval::Exact(def.immediate != 0 ? 1 : 0);
				}
				if (!out.known)
					out = KernelDeclaredInterval(m_module, val.type);
				// Sound 1-step linear-fact bound tightening for linear expressions (e.g.
				// `i + j` when `i + j - w <= -1` is in `st.linear_facts`).
				if (out.known && !st.linear_facts.empty() && val.definition.IsValid()
				    && val.definition.value < m_fn.instructions.size())
				{
					const VerificationOperation op =
						m_fn.instructions[val.definition.value].operation;
					if (op == VerificationOperation::CheckedAdd
					    || op == VerificationOperation::CheckedSubtract
					    || op == VerificationOperation::CheckedMultiply
					    || op == VerificationOperation::CheckedNegate
					    || op == VerificationOperation::Convert
					    || op == VerificationOperation::Load)
					{
						const LinearForm lf = ExtractLinearFormConst(v, st);
						if (lf.valid && !lf.terms.empty() && lf.terms.size() <= 4)
						{
							KernelLinearConstraint norm_lf;
							norm_lf.terms = lf.terms;
							norm_lf       = NormalizeLinearConstraint(norm_lf);
							if (!norm_lf.terms.empty())
							{
								auto get_aiv = [&](std::uint32_t aid) -> OptInterval
								{
									if (aid >= m_atoms.size())
										return OptInterval::Unknown();
									const AtomKey& ak = m_atoms[aid];
									switch (ak.kind)
									{
										case KernelIrVarKind::Value:
											{
												if (auto it = st.val_iv.find(ak.id);
												    it != st.val_iv.end() && it->second.known)
													return it->second;
												if (ak.id < m_fn.values.size())
													return KernelDeclaredInterval(
														m_module, m_fn.values[ak.id].type);
												return OptInterval::Unknown();
											}
										case KernelIrVarKind::Place:
											return EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
										case KernelIrVarKind::ValueLength:
											return EvalLenIv(ValueId::FromIndex(ak.id), st);
										case KernelIrVarKind::PlaceLength:
											return EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
										default: return OptInterval::Unknown();
									}
								};
								auto try_sign = [&](KernelInt128 sign)
								{
									// For each `c` in `st.linear_facts`:
									// sign * lf.terms = c.terms - rem  =>
									// sign * lf.terms <= c.rhs - min(rem)
									for (const KernelLinearConstraint& c: st.linear_facts)
									{
										if (c.terms.size() < norm_lf.terms.size()
										    || c.terms.size() > 6)
											continue;
										// Check that every term in `norm_lf` appears in `c` with
										// matching sign so we don't waste work on unrelated facts.
										bool shares_all = true;
										for (const auto& [vid, coeff]: norm_lf.terms)
										{
											KernelInt128 target_c = 0;
											if (!CheckedMul128(sign, coeff, target_c))
											{
												shares_all = false;
												break;
											}
											bool found = false;
											for (const auto& [cv, cc]: c.terms)
												if (cv == vid && cc == target_c)
												{
													found = true;
													break;
												}
											if (!found)
											{
												shares_all = false;
												break;
											}
										}
										if (!shares_all)
											continue;
										KernelInt128 rem_min = 0;
										bool         rem_ok  = true;
										for (const auto& [cv, cc]: c.terms)
										{
											bool matched = false;
											for (const auto& [vid, coeff]: norm_lf.terms)
												if (vid == cv)
												{
													matched = true;
													break;
												}
											if (matched)
												continue;
											const OptInterval aiv = get_aiv(cv);
											if (!aiv.known)
											{
												rem_ok = false;
												break;
											}
											const KernelInt128 ep = cc > 0 ? aiv.lo : aiv.hi;
											KernelInt128       p  = 0;
											if (!CheckedMul128(cc, ep, p)
											    || !CheckedAdd128(rem_min, p, rem_min))
											{
												rem_ok = false;
												break;
											}
										}
										if (!rem_ok)
											continue;
										KernelInt128 rhs_bound = 0;
										if (!CheckedSub128(c.rhs, rem_min, rhs_bound))
											continue;
										if (sign > 0)
										{
											KernelInt128 hi = 0;
											if (CheckedAdd128(rhs_bound, lf.constant, hi)
											    && hi < out.hi)
												out.hi = std::max(out.lo, hi);
										}
										else
										{
											// -lf.terms <= rhs_bound => lf.terms >= -rhs_bound
											KernelInt128 neg_b = 0;
											KernelInt128 lo    = 0;
											if (CheckedNeg128(rhs_bound, neg_b)
											    && CheckedAdd128(neg_b, lf.constant, lo)
											    && lo > out.lo)
												out.lo = std::min(out.hi, lo);
										}
									}
								};
								try_sign(1);
								try_sign(-1);
							}
						}
					}
				}
				return out;
			}

			OptInterval EvalPlaceIv(PlaceId p, const IrState& st) const
			{
				if (!p.IsValid() || p.value >= m_fn.places.size())
					return OptInterval::Unknown();
				if (auto it = st.place_iv.find(p.value);
				    it != st.place_iv.end() && it->second.known)
					return it->second;
				return KernelDeclaredInterval(m_module, m_fn.places[p.value].type);
			}

			OptInterval EvalLenIv(ValueId seq, const IrState& st) const
			{
				if (!seq.IsValid() || seq.value >= m_fn.values.size())
					return OptInterval::Unknown();
				const VerificationTypeId tid = m_fn.values[seq.value].type;
				if (tid.IsValid() && tid.value < m_module.types.size())
				{
					const VerificationType& t = m_module.types[tid.value];
					if (t.kind == VerificationTypeKind::Array)
						return OptInterval::Exact(static_cast<KernelInt128>(t.array_length));
				}
				if (auto it = st.val_len_iv.find(seq.value);
				    it != st.val_len_iv.end() && it->second.known)
					return it->second;
				if (auto ait = st.val_place_alias.find(seq.value);
				    ait != st.val_place_alias.end())
					if (auto pit = st.place_len_iv.find(ait->second);
					    pit != st.place_len_iv.end() && pit->second.known)
						return pit->second;
				return OptInterval::Range(0, static_cast<KernelInt128>(kU64Max));
			}

			OptInterval EvalPlaceLenIv(PlaceId p, const IrState& st) const
			{
				if (!p.IsValid() || p.value >= m_fn.places.size())
					return OptInterval::Unknown();
				const VerificationTypeId tid = m_fn.places[p.value].type;
				if (tid.IsValid() && tid.value < m_module.types.size())
				{
					const VerificationType& t = m_module.types[tid.value];
					if (t.kind == VerificationTypeKind::Array)
						return OptInterval::Exact(static_cast<KernelInt128>(t.array_length));
				}
				if (auto it = st.place_len_iv.find(p.value);
				    it != st.place_len_iv.end() && it->second.known)
					return it->second;
				return OptInterval::Range(0, static_cast<KernelInt128>(kU64Max));
			}

			IrFloatBounds EvalFloat(ValueId v, const IrState& st) const
			{
				if (!v.IsValid() || v.value >= m_fn.values.size())
					return {};
				IrFloatBounds out;
				bool          found = false;
				if (auto it = st.val_float.find(v.value); it != st.val_float.end())
				{
					out   = it->second;
					found = true;
				}
				if (auto ait = st.val_place_alias.find(v.value);
				    ait != st.val_place_alias.end())
				{
					if (auto pit = st.place_float.find(ait->second);
					    pit != st.place_float.end())
					{
						bool dummy = false;
						out        = found ? IntersectFloatBounds(out, pit->second, dummy)
						                   : pit->second;
						found      = true;
					}
				}
				if (found)
					return out;
				const VerificationValue& val = m_fn.values[v.value];
				if (val.definition.IsValid() && val.definition.value < m_fn.instructions.size())
				{
					const VerificationInstruction& def = m_fn.instructions[val.definition.value];
					if (def.operation == VerificationOperation::FloatConstant)
					{
						const std::uint32_t bw =
							(def.type.IsValid() && def.type.value < m_module.types.size()
							 && m_module.types[def.type.value].bit_width > 0)
								? m_module.types[def.type.value].bit_width
								: 64u;
						double d = 0.0;
						if (ParseKernelFloatLiteral(
								KernelModuleString(m_module, def.member), bw, d))
						{
							IrFloatBounds fb;
							fb.finite = std::isfinite(d);
							fb.has_lo = fb.finite;
							fb.has_hi = fb.finite;
							fb.lo     = d;
							fb.hi     = d;
							return fb;
						}
					}
				}
				return {};
			}

			OptInterval EvalAtomIvConst(std::uint32_t aid, const IrState& st) const
			{
				if (aid >= m_atoms.size())
					return OptInterval::Unknown();
				const AtomKey& ak = m_atoms[aid];
				switch (ak.kind)
				{
					case KernelIrVarKind::Value:
						return EvalValIv(ValueId::FromIndex(ak.id), st);
					case KernelIrVarKind::Place:
						return EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
					case KernelIrVarKind::ValueLength:
						return EvalLenIv(ValueId::FromIndex(ak.id), st);
					case KernelIrVarKind::PlaceLength:
						return EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
					default: return OptInterval::Unknown();
				}
			}

			bool IsLinearConEntailedByIr(
				const KernelLinearConstraint& raw_target,
				const IrState&                st
			) const
			{
				const KernelLinearConstraint target = NormalizeLinearConstraint(raw_target);
				if (target.terms.empty())
					return target.rhs >= 0;
				auto expr_max = [&](const std::vector<std::pair<std::uint32_t, KernelInt128>>& terms,
				                    KernelInt128& out_hi) -> bool
				{
					KernelInt128 hi = 0;
					for (const auto& [aid, c]: terms)
					{
						if (c == 0)
							continue;
						const OptInterval iv = EvalAtomIvConst(aid, st);
						if (!iv.known)
							return false;
						const KernelInt128 ep = c > 0 ? iv.hi : iv.lo;
						KernelInt128       p  = 0;
						if (!CheckedMul128(c, ep, p) || !CheckedAdd128(hi, p, hi))
							return false;
					}
					out_hi = hi;
					return true;
				};
				{
					KernelInt128 direct_hi = 0;
					if (expr_max(target.terms, direct_hi) && direct_hi <= target.rhs)
						return true;
				}
				// Check single fact implication AND `target = lf + rem` where `lf.rhs + max(rem) <= target.rhs`.
				for (const KernelLinearConstraint& lf: st.linear_facts)
				{
					if (LinearConstraintImpliedBySingle(target, lf))
						return true;
					KernelLinearConstraint rem;
					rem.terms = target.terms;
					bool ok_r = true;
					for (const auto& [aid, c]: lf.terms)
					{
						KernelInt128 nc = 0;
						if (!CheckedNeg128(c, nc))
						{
							ok_r = false;
							break;
						}
						rem.terms.emplace_back(aid, nc);
					}
					if (!ok_r)
						continue;
					rem = NormalizeLinearConstraint(rem);
					if (rem.terms.size() <= 3)
					{
						KernelInt128 rhi   = 0;
						KernelInt128 total = 0;
						if (expr_max(rem.terms, rhi) && CheckedAdd128(lf.rhs, rhi, total)
						    && total <= target.rhs)
							return true;
					}
				}
				// Check 2-fact sum `lf1 + lf2` (e.g. `i <= j` + `j < len` => `i < len`,
				// `off + cnt <= len` + `i < cnt` => `off + i < len`).
				if (target.terms.size() <= 3)
				{
					const std::size_t lim = std::min<std::size_t>(st.linear_facts.size(), 64u);
					for (std::size_t a = 0; a < lim; ++a)
					{
						const auto& f1 = st.linear_facts[a];
						if (f1.terms.size() < 2 || f1.terms.size() > 3)
							continue;
						// Quick filter: f1 must share at least one atom with target.
						bool shares = false;
						for (const auto& [v, _]: target.terms)
						{
							for (const auto& [fv, _fc]: f1.terms)
								if (fv == v)
								{
									shares = true;
									break;
								}
							if (shares)
								break;
						}
						if (!shares)
							continue;
						for (std::size_t b = 0; b < lim; ++b)
						{
							if (b == a)
								continue;
							const auto& f2 = st.linear_facts[b];
							if (f2.terms.size() != 2)
								continue;
							KernelInt128 srhs = 0;
							if (!CheckedAdd128(f1.rhs, f2.rhs, srhs))
								continue;
							KernelLinearConstraint sum;
							sum.rhs   = srhs;
							sum.terms = f1.terms;
							sum.terms.push_back(f2.terms[0]);
							sum.terms.push_back(f2.terms[1]);
							sum = NormalizeLinearConstraint(sum);
							if (LinearConstraintImpliedBySingle(target, sum))
								return true;
						}
					}
				}
				// Bounded 8-hop shortest-path difference check over `st.linear_facts`
				// (including 3-term facts reduced to 2-term edges via a sound lower bound
				// on the 3rd atom, e.g. `data_pos + payload.len == data_end` with
				// `payload.len >= 0` => `data_pos - data_end <= 0`).
				if (target.terms.size() == 2)
				{
					std::optional<std::uint32_t> src_a;
					std::optional<std::uint32_t> dst_a;
					if (target.terms[0].second == 1 && target.terms[1].second == -1)
					{
						src_a = target.terms[0].first;
						dst_a = target.terms[1].first;
					}
					else if (target.terms[0].second == -1 && target.terms[1].second == 1)
					{
						src_a = target.terms[1].first;
						dst_a = target.terms[0].first;
					}
					if (src_a && dst_a)
					{
						struct DiffEdge
						{
							std::uint32_t u;
							std::uint32_t v;
							KernelInt128  w;
						};
						std::vector<DiffEdge> edges;
						edges.reserve(st.linear_facts.size());
						for (const auto& f: st.linear_facts)
						{
							if (f.terms.size() == 2)
							{
								if (f.terms[0].second == 1 && f.terms[1].second == -1)
									edges.push_back(DiffEdge{f.terms[0].first, f.terms[1].first, f.rhs});
								else if (f.terms[0].second == -1 && f.terms[1].second == 1)
									edges.push_back(DiffEdge{f.terms[1].first, f.terms[0].first, f.rhs});
							}
							else if (f.terms.size() == 3)
							{
								for (int drop = 0; drop < 3; ++drop)
								{
									const int i0 = (drop == 0) ? 1 : 0;
									const int i1 = (drop == 2) ? 1 : 2;
									std::uint32_t u = 0;
									std::uint32_t v = 0;
									if (f.terms[i0].second == 1 && f.terms[i1].second == -1)
									{
										u = f.terms[i0].first;
										v = f.terms[i1].first;
									}
									else if (f.terms[i0].second == -1 && f.terms[i1].second == 1)
									{
										u = f.terms[i1].first;
										v = f.terms[i0].first;
									}
									else
										continue;
									const OptInterval wiv =
										EvalAtomIvConst(f.terms[drop].first, st);
									if (!wiv.known)
										continue;
									const KernelInt128 c3 = f.terms[drop].second;
									const KernelInt128 ep = c3 > 0 ? wiv.lo : wiv.hi;
									KernelInt128       min_c3 = 0;
									KernelInt128       ew     = 0;
									if (CheckedMul128(c3, ep, min_c3)
									    && CheckedSub128(f.rhs, min_c3, ew))
										edges.push_back(DiffEdge{u, v, ew});
								}
							}
						}
						std::unordered_map<std::uint32_t, KernelInt128> dist;
						dist[*src_a] = 0;
						for (unsigned hop = 0; hop < 8; ++hop)
						{
							bool updated = false;
							for (const DiffEdge& e: edges)
							{
								auto it = dist.find(e.u);
								if (it == dist.end())
									continue;
								KernelInt128 cand = 0;
								if (!CheckedAdd128(it->second, e.w, cand))
									continue;
								auto dit = dist.find(e.v);
								if (dit == dist.end() || cand < dit->second)
								{
									dist[e.v] = cand;
									updated = true;
									if (e.v == *dst_a && cand <= target.rhs)
										return true;
								}
							}
							if (!updated)
								break;
						}
					}
				}
				return false;
			}

			static std::uint32_t CanonicalPlace(std::uint32_t pid, const IrState& st)
			{
				std::uint32_t cur = pid;
				for (int step = 0; step < 8; ++step)
				{
					auto it = st.place_alias.find(cur);
					if (it == st.place_alias.end() || it->second == cur || it->second == pid)
						break;
					cur = it->second;
				}
				return cur;
			}

			static std::uint32_t CanonicalPlaceLen(std::uint32_t pid, const IrState& st)
			{
				std::uint32_t cur = pid;
				for (int step = 0; step < 8; ++step)
				{
					auto it = st.place_len_alias.find(cur);
					if (it == st.place_len_alias.end() || it->second == cur || it->second == pid)
						break;
					cur = it->second;
				}
				return cur;
			}

			bool ExtractLenLinearFormConst(
				ValueId        seq,
				const IrState& st,
				LinearForm&    out,
				bool           allow_intern = false
			) const
			{
				out = LinearForm{};
				if (!seq.IsValid() || seq.value >= m_fn.values.size())
					return false;
				const VerificationTypeId stid = m_fn.values[seq.value].type;
				if (stid.IsValid() && stid.value < m_module.types.size()
				    && m_module.types[stid.value].kind == VerificationTypeKind::Array)
				{
					out.valid    = true;
					out.constant = static_cast<KernelInt128>(
						m_module.types[stid.value].array_length);
					return true;
				}
				if (auto ait = st.val_place_alias.find(seq.value); ait != st.val_place_alias.end())
				{
					const std::uint32_t cp = CanonicalPlaceLen(ait->second, st);
					const AtomKey       ak{KernelIrVarKind::PlaceLength, cp};
					if (allow_intern)
					{
						out.valid = true;
						out.terms = {{InternAtom(ak), 1}};
						return true;
					}
					if (auto aid = FindAtom(ak))
					{
						out.valid = true;
						out.terms = {{*aid, 1}};
						return true;
					}
				}
				const AtomKey ak{KernelIrVarKind::ValueLength, seq.value};
				if (allow_intern)
				{
					out.valid = true;
					out.terms = {{InternAtom(ak), 1}};
					return true;
				}
				if (auto aid = FindAtom(ak))
				{
					out.valid = true;
					out.terms = {{*aid, 1}};
					return true;
				}
				return false;
			}

			std::optional<bool> EvalBool(ValueId v, const IrState& st, unsigned depth = 0) const
			{
				if (depth > 64 || !v.IsValid() || v.value >= m_fn.values.size())
					return std::nullopt;
				if (auto it = st.val_iv.find(v.value);
				    it != st.val_iv.end() && it->second.known && it->second.lo == it->second.hi)
					return it->second.lo != 0;
				const InstructionId def_id = m_fn.values[v.value].definition;
				if (!def_id.IsValid() || def_id.value >= m_fn.instructions.size())
					return std::nullopt;
				const VerificationInstruction& def = m_fn.instructions[def_id.value];
				if (def.operation == VerificationOperation::BoolConstant)
					return def.immediate != 0;
				if (def.operation == VerificationOperation::LogicalNot && def.operand_count == 1
				    && def.first_operand < m_fn.operands.size())
				{
					const auto inner = EvalBool(m_fn.operands[def.first_operand], st, depth + 1);
					return inner ? std::optional<bool>(!*inner) : std::nullopt;
				}
				if (def.operand_count == 2 && def.first_operand + 1 < m_fn.operands.size())
				{
					const ValueId lv = m_fn.operands[def.first_operand];
					const ValueId rv = m_fn.operands[def.first_operand + 1];
					const OptInterval li = EvalValIv(lv, st);
					const OptInterval ri = EvalValIv(rv, st);
					if (li.known && ri.known)
					{
						switch (def.operation)
						{
							case VerificationOperation::Equal:
								if (li.lo == li.hi && ri.lo == ri.hi)
									return li.lo == ri.lo;
								if (li.hi < ri.lo || ri.hi < li.lo)
									return false;
								break;
							case VerificationOperation::NotEqual:
								if (li.lo == li.hi && ri.lo == ri.hi)
									return li.lo != ri.lo;
								if (li.hi < ri.lo || ri.hi < li.lo)
									return true;
								break;
							case VerificationOperation::Less:
								if (li.hi < ri.lo)
									return true;
								if (li.lo >= ri.hi)
									return false;
								break;
							case VerificationOperation::LessEqual:
								if (li.hi <= ri.lo)
									return true;
								if (li.lo > ri.hi)
									return false;
								break;
							case VerificationOperation::Greater:
								if (li.lo > ri.hi)
									return true;
								if (li.hi <= ri.lo)
									return false;
								break;
							case VerificationOperation::GreaterEqual:
								if (li.lo >= ri.hi)
									return true;
								if (li.hi < ri.lo)
									return false;
								break;
							default: break;
						}
					}
					// Relational linear-fact check over `st.linear_facts`:
					const LinearForm lf = ExtractLinearFormConst(lv, st);
					const LinearForm rf = ExtractLinearFormConst(rv, st);
					if (lf.valid && rf.valid)
					{
						KernelLinearConstraint c1;
						KernelLinearConstraint c2;
						switch (def.operation)
						{
							case VerificationOperation::Equal:
								if (MakeDiffLe(lf, rf, 0, c1) && MakeDiffLe(rf, lf, 0, c2)
								    && IsLinearConEntailedByIr(c1, st)
								    && IsLinearConEntailedByIr(c2, st))
									return true;
								if ((MakeDiffLe(lf, rf, -1, c1) && IsLinearConEntailedByIr(c1, st))
								    || (MakeDiffLe(rf, lf, -1, c2)
								        && IsLinearConEntailedByIr(c2, st)))
									return false;
								break;
							case VerificationOperation::NotEqual:
								if ((MakeDiffLe(lf, rf, -1, c1) && IsLinearConEntailedByIr(c1, st))
								    || (MakeDiffLe(rf, lf, -1, c2)
								        && IsLinearConEntailedByIr(c2, st)))
									return true;
								if (MakeDiffLe(lf, rf, 0, c1) && MakeDiffLe(rf, lf, 0, c2)
								    && IsLinearConEntailedByIr(c1, st)
								    && IsLinearConEntailedByIr(c2, st))
									return false;
								break;
							case VerificationOperation::Less:
								if (MakeDiffLe(lf, rf, -1, c1) && IsLinearConEntailedByIr(c1, st))
									return true;
								if (MakeDiffLe(rf, lf, 0, c2) && IsLinearConEntailedByIr(c2, st))
									return false;
								break;
							case VerificationOperation::LessEqual:
								if (MakeDiffLe(lf, rf, 0, c1) && IsLinearConEntailedByIr(c1, st))
									return true;
								if (MakeDiffLe(rf, lf, -1, c2) && IsLinearConEntailedByIr(c2, st))
									return false;
								break;
							case VerificationOperation::Greater:
								if (MakeDiffLe(rf, lf, -1, c1) && IsLinearConEntailedByIr(c1, st))
									return true;
								if (MakeDiffLe(lf, rf, 0, c2) && IsLinearConEntailedByIr(c2, st))
									return false;
								break;
							case VerificationOperation::GreaterEqual:
								if (MakeDiffLe(rf, lf, 0, c1) && IsLinearConEntailedByIr(c1, st))
									return true;
								if (MakeDiffLe(lf, rf, -1, c2) && IsLinearConEntailedByIr(c2, st))
									return false;
								break;
							default: break;
						}
					}
				}
				if (def.operation == VerificationOperation::FloatingIsFinite
				    && def.operand_count == 1 && def.first_operand < m_fn.operands.size())
				{
					const IrFloatBounds fb = EvalFloat(m_fn.operands[def.first_operand], st);
					if (fb.finite)
						return true;
				}
				return std::nullopt;
			}

			std::optional<bool> EvalCalleeBool(
				const VerificationFunction&                       callee,
				ValueId                                           cond_val,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				const IrState&                                    caller_st,
				unsigned                                          depth = 0
			) const
			{
				if (depth > 32 || !cond_val.IsValid() || cond_val.value >= callee.values.size())
					return std::nullopt;
				const OptInterval iv = EvalCalleeExprIv(callee, cond_val, param_map, caller_st, 0);
				if (iv.known && iv.lo == iv.hi)
					return iv.lo != 0;
				const InstructionId did = callee.values[cond_val.value].definition;
				if (!did.IsValid() || did.value >= callee.instructions.size())
					return std::nullopt;
				const VerificationInstruction& def = callee.instructions[did.value];
				auto cop = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < callee.operands.size())
					         ? callee.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				if (def.operation == VerificationOperation::LogicalNot)
				{
					const auto inner = EvalCalleeBool(callee, cop(0), param_map, caller_st, depth + 1);
					return inner ? std::optional<bool>(!*inner) : std::nullopt;
				}
				if (def.operand_count == 2 && def.first_operand + 1 < callee.operands.size())
				{
					const LinearForm lf =
						ExtractCalleeLinearForm(callee, cop(0), param_map, caller_st, false);
					const LinearForm rf =
						ExtractCalleeLinearForm(callee, cop(1), param_map, caller_st, false);
					if (lf.valid && rf.valid)
					{
						KernelLinearConstraint c1;
						KernelLinearConstraint c2;
						switch (def.operation)
						{
							case VerificationOperation::Equal:
								if (MakeDiffLe(lf, rf, 0, c1) && MakeDiffLe(rf, lf, 0, c2)
								    && IsLinearConEntailedByIr(c1, caller_st)
								    && IsLinearConEntailedByIr(c2, caller_st))
									return true;
								break;
							case VerificationOperation::NotEqual:
								if ((MakeDiffLe(lf, rf, -1, c1)
								     && IsLinearConEntailedByIr(c1, caller_st))
								    || (MakeDiffLe(rf, lf, -1, c2)
								        && IsLinearConEntailedByIr(c2, caller_st)))
									return true;
								break;
							case VerificationOperation::Less:
								if (MakeDiffLe(lf, rf, -1, c1)
								    && IsLinearConEntailedByIr(c1, caller_st))
									return true;
								break;
							case VerificationOperation::LessEqual:
								if (MakeDiffLe(lf, rf, 0, c1)
								    && IsLinearConEntailedByIr(c1, caller_st))
									return true;
								break;
							case VerificationOperation::Greater:
								if (MakeDiffLe(rf, lf, -1, c1)
								    && IsLinearConEntailedByIr(c1, caller_st))
									return true;
								break;
							case VerificationOperation::GreaterEqual:
								if (MakeDiffLe(rf, lf, 0, c1)
								    && IsLinearConEntailedByIr(c1, caller_st))
									return true;
								break;
							default: break;
						}
					}
				}
				return std::nullopt;
			}

			std::optional<bool> EvalCalleeRequiresClause(
				const VerificationFunction&    callee,
				const VerificationInstruction& call_inst,
				std::uint32_t                  clause_index,
				const IrState&                 caller_st
			) const
			{
				const VerificationInstruction* target_assume = FindCalleeAssume(callee, clause_index);
				if (!target_assume || target_assume->operand_count != 1
				    || target_assume->first_operand >= callee.operands.size())
					return std::nullopt;
				const auto    param_map = BuildCalleeParamMap(callee, call_inst);
				const ValueId cond_val  = callee.operands[target_assume->first_operand];
				return EvalCalleeBool(callee, cond_val, param_map, caller_st);
			}

			std::optional<bool> EvalObligationProposition(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const IrState&                 st
			) const
			{
				auto op = [&](std::uint32_t i) -> ValueId
				{
					if (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
						return m_fn.operands[inst.first_operand + i];
					return ValueId::Invalid();
				};
				switch (kind)
				{
					case VerificationObligationKind::Assert:
					case VerificationObligationKind::EnsuresClause:
					case VerificationObligationKind::LoopInvariant:
					case VerificationObligationKind::StructInvariant:
					case VerificationObligationKind::RefinementHolds:
						return EvalBool(op(0), st);
					case VerificationObligationKind::RequiresClause:
						if (inst.callee.IsValid() && inst.callee.value < m_module.functions.size())
							return EvalCalleeRequiresClause(
								m_module.functions[inst.callee.value], inst, clause_index, st);
						return std::nullopt;
					case VerificationObligationKind::DivisorNonzero:
						{
							const OptInterval d = EvalValIv(op(1), st);
							if (d.known)
							{
								if (d.hi < 0 || d.lo > 0)
									return true;
								if (d.lo == 0 && d.hi == 0)
									return false;
							}
							return std::nullopt;
						}
					case VerificationObligationKind::SignedDivisionFits:
						{
							if (!inst.type.IsValid() || inst.type.value >= m_module.types.size())
								return std::nullopt;
							const VerificationType& t = m_module.types[inst.type.value];
							if (!HasCompactIntBounds(t.bit_width, true))
								return std::nullopt;
							const KernelInt128 tmin = TypeMin128(t.bit_width, true);
							const OptInterval  a    = EvalValIv(op(0), st);
							const OptInterval  b    = EvalValIv(op(1), st);
							if (a.known && b.known)
							{
								if (a.lo > tmin || b.hi < -1 || b.lo > -1)
									return true;
								if (a.lo == tmin && a.hi == tmin && b.lo == -1 && b.hi == -1)
									return false;
							}
							return std::nullopt;
						}
					case VerificationObligationKind::ShiftCountInRange:
						{
							const ValueId lv = op(0);
							if (!lv.IsValid() || lv.value >= m_fn.values.size())
								return std::nullopt;
							const VerificationTypeId ltid = m_fn.values[lv.value].type;
							if (!ltid.IsValid() || ltid.value >= m_module.types.size())
								return std::nullopt;
							const VerificationType* lt = &m_module.types[ltid.value];
							if (lt->kind == VerificationTypeKind::Vector && lt->element.IsValid()
							    && lt->element.value < m_module.types.size())
								lt = &m_module.types[lt->element.value];
							const OptInterval s = EvalValIv(op(1), st);
							if (lt->bit_width > 0 && s.known)
							{
								if (s.lo >= 0 && s.hi < static_cast<KernelInt128>(lt->bit_width))
									return true;
								if (s.hi < 0 || s.lo >= static_cast<KernelInt128>(lt->bit_width))
									return false;
							}
							return std::nullopt;
						}
					case VerificationObligationKind::IndexInBounds:
						{
							const OptInterval idx = EvalValIv(op(1), st);
							OptInterval       len = OptInterval::Unknown();
							if (inst.operation == VerificationOperation::VectorExtract
							    || inst.operation == VerificationOperation::VectorInsert)
							{
								const ValueId vv = op(0);
								if (vv.IsValid() && vv.value < m_fn.values.size())
								{
									const VerificationTypeId vtid = m_fn.values[vv.value].type;
									if (vtid.IsValid() && vtid.value < m_module.types.size())
										len = OptInterval::Exact(static_cast<KernelInt128>(
											m_module.types[vtid.value].array_length));
								}
							}
							else
								len = EvalLenIv(op(0), st);
							if (idx.known && len.known)
							{
								if (idx.lo >= 0 && idx.hi < len.lo)
									return true;
								if (idx.hi < 0 || idx.lo >= len.hi)
									return false;
							}
							if (idx.known && idx.lo >= 0)
							{
								const LinearForm ilf = ExtractLinearFormConst(op(1), st);
								LinearForm       llf;
								if (ilf.valid && ExtractLenLinearFormConst(op(0), st, llf))
								{
									KernelLinearConstraint c_lt;
									if (MakeDiffLe(ilf, llf, -1, c_lt)
									    && IsLinearConEntailedByIr(c_lt, st))
										return true;
								}
							}
							return std::nullopt;
						}
					case VerificationObligationKind::SubSliceInBounds:
						{
							const OptInterval s   = EvalValIv(op(1), st);
							const OptInterval e   = EvalValIv(op(2), st);
							const OptInterval len = EvalLenIv(op(0), st);
							if (s.known && e.known && len.known)
							{
								if (s.lo >= 0 && s.hi <= e.lo && e.hi <= len.lo)
									return true;
								if (s.hi < 0 || s.lo > e.hi || e.lo > len.hi)
									return false;
							}
							if (s.known && s.lo >= 0)
							{
								const LinearForm slf = ExtractLinearFormConst(op(1), st);
								const LinearForm elf = ExtractLinearFormConst(op(2), st);
								LinearForm       llf;
								KernelLinearConstraint c_se;
								KernelLinearConstraint c_el;
								if (slf.valid && elf.valid
								    && ExtractLenLinearFormConst(op(0), st, llf)
								    && MakeDiffLe(slf, elf, 0, c_se)
								    && MakeDiffLe(elf, llf, 0, c_el)
								    && IsLinearConEntailedByIr(c_se, st)
								    && IsLinearConEntailedByIr(c_el, st))
									return true;
							}
							return std::nullopt;
						}
					case VerificationObligationKind::ArithmeticFits:
						{
							const OptInterval td = KernelDeclaredInterval(m_module, inst.type);
							if (!td.known)
								return std::nullopt;
							if (inst.operation == VerificationOperation::CheckedAdd
							    || inst.operation == VerificationOperation::CheckedSubtract)
							{
								const LinearForm a = ExtractLinearFormConst(op(0), st);
								const LinearForm b = ExtractLinearFormConst(op(1), st);
								if (a.valid && b.valid)
								{
									const bool is_sub =
										inst.operation == VerificationOperation::CheckedSubtract;
									LinearForm expr = a;
									bool       ok_e =
										is_sub ? CheckedSub128(a.constant, b.constant, expr.constant)
										       : CheckedAdd128(a.constant, b.constant, expr.constant);
									for (const auto& [aid, c]: b.terms)
									{
										if (!ok_e)
											break;
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
										{
											ok_e = false;
											break;
										}
										expr.terms.emplace_back(aid, sc);
									}
									if (ok_e)
									{
										LinearForm lo_lf;
										lo_lf.valid    = true;
										lo_lf.constant = td.lo;
										LinearForm hi_lf;
										hi_lf.valid    = true;
										hi_lf.constant = td.hi;
										KernelLinearConstraint c_lo;
										KernelLinearConstraint c_hi;
										if (MakeDiffLe(lo_lf, expr, 0, c_lo)
										    && MakeDiffLe(expr, hi_lf, 0, c_hi)
										    && IsLinearConEntailedByIr(c_lo, st)
										    && IsLinearConEntailedByIr(c_hi, st))
											return true;
									}
								}
							}
							return std::nullopt;
						}
					case VerificationObligationKind::TerminationDecreases:
						{
							const OptInterval m0 = EvalValIv(op(0), st);
							if (inst.immediate == 0)
							{
								if (m0.known)
								{
									if (m0.lo >= 0)
										return true;
									if (m0.hi < 0)
										return false;
								}
								const LinearForm lf0 = ExtractLinearFormConst(op(0), st);
								LinearForm       zlf;
								zlf.valid = true;
								KernelLinearConstraint c_ge0;
								if (lf0.valid && MakeDiffLe(zlf, lf0, 0, c_ge0)
								    && IsLinearConEntailedByIr(c_ge0, st))
									return true;
							}
							else if (inst.immediate == 1)
							{
								const OptInterval m1 = EvalValIv(op(1), st);
								if (m0.known && m1.known)
								{
									if (m0.lo >= 0 && m0.hi < m1.lo)
										return true;
									if (m0.hi < 0 || m0.lo >= m1.hi)
										return false;
								}
								const LinearForm lf0 = ExtractLinearFormConst(op(0), st);
								const LinearForm lf1 = ExtractLinearFormConst(op(1), st);
								LinearForm       zlf;
								zlf.valid = true;
								KernelLinearConstraint c_ge0;
								KernelLinearConstraint c_lt;
								if (lf0.valid && lf1.valid && MakeDiffLe(zlf, lf0, 0, c_ge0)
								    && MakeDiffLe(lf0, lf1, -1, c_lt)
								    && IsLinearConEntailedByIr(c_ge0, st)
								    && IsLinearConEntailedByIr(c_lt, st))
									return true;
							}
							return std::nullopt;
						}
					default: return std::nullopt;
				}
			}

			bool VerifyIntervalProvenance(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				const ProofWitness&            w,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				auto op = [&](std::uint32_t i) -> ValueId
				{
					if (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
						return m_fn.operands[inst.first_operand + i];
					return ValueId::Invalid();
				};
				auto check_encloses = [&](const KernelInterval& wit, const OptInterval& ir) -> bool
				{
					return ir.known && wit.lo <= ir.lo && wit.hi >= ir.hi;
				};
				auto check_with_ir_fallback = [&](const OptInterval& ir_lhs,
				                                  bool               need_rhs,
				                                  const OptInterval& ir_rhs,
				                                  bool               need_third,
				                                  const OptInterval& ir_third) -> bool
				{
					if (!ir_lhs.known || (need_rhs && (!w.has_rhs || !ir_rhs.known))
					    || (need_third && (!w.has_third || !ir_third.known)))
					{
						err = "interval witness lacks independently derived IR operand bounds";
						return false;
					}
					const bool enclosed = check_encloses(w.lhs, ir_lhs)
					                   && (!need_rhs || check_encloses(w.rhs, ir_rhs))
					                   && (!need_third || check_encloses(w.third, ir_third));
					if (enclosed)
						return true;
					// Soundly accept when the prover emitted a tighter sub-interval iff the
					// kernel's own independently derived IR intervals directly satisfy
					// `VerifyIntervalWitness` (S_true <= I_kernel <= Safe).
					ProofWitness ir_w = w;
					ir_w.lhs          = KernelInterval{ir_lhs.lo, ir_lhs.hi};
					if (need_rhs)
						ir_w.rhs = KernelInterval{ir_rhs.lo, ir_rhs.hi};
					if (need_third)
						ir_w.third = KernelInterval{ir_third.lo, ir_third.hi};
					std::string ir_err;
					if (VerifyIntervalWitness(kind, ir_w, ir_err))
						return true;
					err = "interval witness does not enclose IR-derived operand interval ("
					    + ir_err + ")";
					return false;
				};
				switch (kind)
				{
					case VerificationObligationKind::ArithmeticFits:
						if (inst.operation == VerificationOperation::CheckedSubtract)
						{
							const LinearForm  lfa = ExtractLinearFormConst(op(0), st);
							const LinearForm  lfb = ExtractLinearFormConst(op(1), st);
							const OptInterval td  = KernelDeclaredInterval(m_module, inst.type);
							if (lfa.valid && lfb.valid && lfa.terms == lfb.terms
							    && lfa.constant == lfb.constant && td.known && td.lo <= 0
							    && td.hi >= 0)
								return true;
							const OptInterval iva = EvalValIv(op(0), st);
							const OptInterval ivb = EvalValIv(op(1), st);
							if (td.known && iva.known && ivb.known && lfa.valid && lfb.valid)
							{
								KernelInt128 iv_lo = 0;
								KernelInt128 iv_hi = 0;
								bool         lo_ok =
									CheckedSub128(iva.lo, ivb.hi, iv_lo) && iv_lo >= td.lo;
								bool hi_ok =
									CheckedSub128(iva.hi, ivb.lo, iv_hi) && iv_hi <= td.hi;
								if (!lo_ok && td.lo != kI128Min)
								{
									KernelLinearConstraint c_lo;
									if (MakeDiffLe(lfb, lfa, -td.lo, c_lo)
									    && IsLinearConEntailedByIr(c_lo, st))
										lo_ok = true;
								}
								if (!hi_ok)
								{
									KernelLinearConstraint c_hi;
									if (MakeDiffLe(lfa, lfb, td.hi, c_hi)
									    && IsLinearConEntailedByIr(c_hi, st))
										hi_ok = true;
								}
								if (lo_ok && hi_ok)
									return true;
							}
						}
						return check_with_ir_fallback(
							EvalValIv(op(0), st),
							inst.operation != VerificationOperation::CheckedNegate,
							inst.operation != VerificationOperation::CheckedNegate
								? EvalValIv(op(1), st)
								: OptInterval::Unknown(),
							false,
							OptInterval::Unknown());
					case VerificationObligationKind::DivisorNonzero:
						return check_with_ir_fallback(
							EvalValIv(op(1), st), false, OptInterval::Unknown(), false,
							OptInterval::Unknown());
					case VerificationObligationKind::SignedDivisionFits:
						return check_with_ir_fallback(
							EvalValIv(op(0), st), true, EvalValIv(op(1), st), false,
							OptInterval::Unknown());
					case VerificationObligationKind::ShiftCountInRange:
						return check_with_ir_fallback(
							EvalValIv(op(1), st), false, OptInterval::Unknown(), false,
							OptInterval::Unknown());
					case VerificationObligationKind::ConversionPreservesValue:
						return check_with_ir_fallback(
							EvalValIv(op(0), st), false, OptInterval::Unknown(), false,
							OptInterval::Unknown());
					case VerificationObligationKind::IndexInBounds:
						{
							OptInterval len_ir = OptInterval::Unknown();
							if (inst.operation == VerificationOperation::VectorExtract
							    || inst.operation == VerificationOperation::VectorInsert)
							{
								const ValueId vv = op(0);
								if (vv.IsValid() && vv.value < m_fn.values.size())
								{
									const VerificationTypeId vtid = m_fn.values[vv.value].type;
									if (vtid.IsValid() && vtid.value < m_module.types.size())
										len_ir = OptInterval::Exact(static_cast<KernelInt128>(
											m_module.types[vtid.value].array_length));
								}
							}
							else
								len_ir = EvalLenIv(op(0), st);
							if (check_with_ir_fallback(
									EvalValIv(op(1), st), true, len_ir, false,
									OptInterval::Unknown()))
								return true;
							// Relational fallback: `0 <= idx < seq.len` entailed by `st.linear_facts`
							// (e.g. `if (node < static_lens.len) static_lens[node]`).
							if (inst.operation != VerificationOperation::VectorExtract
							    && inst.operation != VerificationOperation::VectorInsert)
							{
								const OptInterval idx_iv = EvalValIv(op(1), st);
								const LinearForm  idx_lf = ExtractLinearFormConst(op(1), st);
								const ValueId     seq_v  = op(0);
								if (idx_iv.known && idx_iv.lo >= 0 && idx_lf.valid
								    && seq_v.IsValid())
								{
									LinearForm len_lf;
									if (auto ait = st.val_place_alias.find(seq_v.value);
									    ait != st.val_place_alias.end())
									{
										const std::uint32_t cp =
											CanonicalPlaceLen(ait->second, st);
										if (auto aid = FindAtom(
												AtomKey{KernelIrVarKind::PlaceLength, cp}))
										{
											len_lf.valid = true;
											len_lf.terms = {{*aid, 1}};
										}
									}
									if (!len_lf.valid)
									{
										if (auto aid = FindAtom(
												AtomKey{KernelIrVarKind::ValueLength, seq_v.value}))
										{
											len_lf.valid = true;
											len_lf.terms = {{*aid, 1}};
										}
									}
									KernelLinearConstraint lt_c;
									if (len_lf.valid && MakeDiffLe(idx_lf, len_lf, -1, lt_c)
									    && IsLinearConEntailedByIr(lt_c, st))
									{
										err.clear();
										return true;
									}
								}
							}
							return false;
						}
					case VerificationObligationKind::SubSliceInBounds:
						return check_with_ir_fallback(
							EvalValIv(op(1), st), true, EvalValIv(op(2), st), true,
							EvalLenIv(op(0), st));
					case VerificationObligationKind::AutomaticAllocationFits:
						{
							if (!inst.type.IsValid() || inst.type.value >= m_module.types.size())
							{
								err = "allocation instruction missing valid VerificationIR type";
								return false;
							}
							const VerificationType& dt = m_module.types[inst.type.value];
							if ((dt.kind != VerificationTypeKind::DynamicArray
							     && dt.kind != VerificationTypeKind::Array
							     && dt.kind != VerificationTypeKind::Slice)
							    || !dt.element.IsValid()
							    || dt.element.value >= m_module.types.size())
							{
								err = "allocation instruction missing valid element type";
								return false;
							}
							const auto esz = KernelAutomaticElementSize(dt.element, m_module);
							if (!esz.has_value())
							{
								err = "cannot independently determine allocation element storage size";
								return false;
							}
							if (w.element_size != *esz)
							{
								err = "allocation witness element_size does not match "
								      "VerificationIR element type";
								return false;
							}
							return check_with_ir_fallback(
								EvalValIv(op(0), st), false, OptInterval::Unknown(), false,
								OptInterval::Unknown());
						}
					default: return true;
				}
			}

			bool VerifyFloatProvenance(
				const VerificationInstruction& inst,
				const ProofWitness&            w,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				if (inst.operand_count < 1 || inst.first_operand >= m_fn.operands.size())
				{
					err = "float instruction missing source operand";
					return false;
				}
				const IrFloatBounds fb = EvalFloat(m_fn.operands[inst.first_operand], st);
				if (!fb.finite || !fb.has_lo || !fb.has_hi)
				{
					err = "float interval witness source is not proven finite and bounded in IR";
					return false;
				}
				if (w.float_lo > fb.lo || w.float_hi < fb.hi)
				{
					ProofWitness ir_w  = w;
					ir_w.float_lo      = fb.lo;
					ir_w.float_hi      = fb.hi;
					ir_w.float_is_finite = true;
					std::string ir_err;
					if (VerifyFloatIntervalWitness(ir_w, ir_err))
						return true;
					err = "float interval witness does not enclose IR-derived float bounds ("
					    + ir_err + ")";
					return false;
				}
				return true;
			}

			bool VerifyEnumProvenance(
				const VerificationInstruction& inst,
				const ProofWitness&            w,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				if (inst.operand_count < 1 || inst.first_operand >= m_fn.operands.size())
				{
					err = "enum conversion missing source operand";
					return false;
				}
				const OptInterval src_iv = EvalValIv(m_fn.operands[inst.first_operand], st);
				if (!src_iv.known)
				{
					err = "enum membership witness lacks independently derived IR operand interval";
					return false;
				}
				if (w.enum_interval.lo > src_iv.lo || w.enum_interval.hi < src_iv.hi)
				{
					ProofWitness ir_w  = w;
					ir_w.enum_interval = KernelInterval{src_iv.lo, src_iv.hi};
					std::string ir_err;
					if (VerifyEnumWitness(&m_module, ir_w, ir_err))
						return true;
					err = "enum membership witness interval does not enclose IR operand interval ("
					    + ir_err + ")";
					return false;
				}
				return true;
			}

			bool VerifyConstantEvalProvenance(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				if (kind == VerificationObligationKind::ConversionProducesValidEnum)
				{
					if (inst.operand_count < 1 || inst.first_operand >= m_fn.operands.size())
					{
						err = "enum conversion missing source operand";
						return false;
					}
					const ValueId sv = m_fn.operands[inst.first_operand];
					if (sv.IsValid() && sv.value < m_fn.values.size()
					    && inst.type.IsValid() && inst.type.value < m_module.types.size())
					{
						const VerificationTypeId stid = m_fn.values[sv.value].type;
						if (stid.IsValid() && stid.value < m_module.types.size())
						{
							const VerificationType& src_t = m_module.types[stid.value];
							const VerificationType& dst_t = m_module.types[inst.type.value];
							if (src_t.kind == VerificationTypeKind::Enum
							    && dst_t.kind == VerificationTypeKind::Enum
							    && src_t.name == dst_t.name)
								return true;
						}
						const OptInterval iv = EvalValIv(sv, st);
						if (iv.known && iv.lo == iv.hi)
						{
							const VerificationType& dst_t = m_module.types[inst.type.value];
							if (inst.in_wrapping
							    || (iv.lo >= 0 && static_cast<KernelUInt128>(iv.lo) <= kU64Max))
							{
								std::uint64_t cand = static_cast<std::uint64_t>(iv.lo);
								if (inst.in_wrapping && dst_t.bit_width > 0
								    && dst_t.bit_width < 64)
									cand &= (std::uint64_t{1} << dst_t.bit_width) - 1u;
								for (const VerificationEnum& e: m_module.enums)
									if (e.type == inst.type
									    && e.first_case + e.case_count
									           <= m_module.enum_case_values.size())
										for (std::uint32_t k = 0; k < e.case_count; ++k)
											if (m_module.enum_case_values[e.first_case + k] == cand)
												return true;
							}
						}
					}
					err = "constant enum conversion witness is not justified by VerificationIR";
					return false;
				}
				if (kind == VerificationObligationKind::RequiresClause)
				{
					const auto res = EvalObligationProposition(inst, kind, clause_index, st);
					if (res && *res)
						return true;
					err = "constant requires witness does not evaluate to true in VerificationIR";
					return false;
				}
				if (kind == VerificationObligationKind::PossibleCondition)
				{
					if (inst.operand_count >= 1 && inst.first_operand < m_fn.operands.size())
					{
						const auto res = EvalBool(m_fn.operands[inst.first_operand], st);
						if (res && !*res)
						{
							err = "condition evaluates to constant false in VerificationIR";
							return false;
						}
					}
					return true;
				}
				err = "constant witness is not admissible for this obligation kind";
				return false;
			}

			bool MapValueToSmtLinearForm(
				ValueId                                                 v,
				const IrState&                                          st,
				const std::unordered_map<std::uint32_t, std::uint32_t>& atom_to_smt_var,
				LinearForm&                                             out,
				bool                                                    force_expand = false,
				unsigned                                                depth        = 0
			) const
			{
				out = LinearForm{};
				if (depth > 16 || !v.IsValid() || v.value >= m_fn.values.size())
					return false;
				if (!force_expand)
				{
					if (auto vid = FindAtom(AtomKey{KernelIrVarKind::Value, v.value}))
						if (auto sit = atom_to_smt_var.find(*vid); sit != atom_to_smt_var.end())
						{
							out.valid = true;
							out.terms = {{sit->second, 1}};
							return true;
						}
					if (auto ait = st.val_place_alias.find(v.value);
					    ait != st.val_place_alias.end())
					{
						if (auto paid = FindAtom(AtomKey{KernelIrVarKind::Place, ait->second}))
							if (auto sit = atom_to_smt_var.find(*paid);
							    sit != atom_to_smt_var.end())
							{
								out.valid = true;
								out.terms = {{sit->second, 1}};
								return true;
							}
						const std::uint32_t cp = CanonicalPlace(ait->second, st);
						if (cp != ait->second)
							if (auto paid = FindAtom(AtomKey{KernelIrVarKind::Place, cp}))
								if (auto sit = atom_to_smt_var.find(*paid);
								    sit != atom_to_smt_var.end())
								{
									out.valid = true;
									out.terms = {{sit->second, 1}};
									return true;
								}
					}
				}
				const InstructionId did = m_fn.values[v.value].definition;
				if (!did.IsValid() || did.value >= m_fn.instructions.size())
					return false;
				const VerificationInstruction& def = m_fn.instructions[did.value];
				auto dop = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				switch (def.operation)
				{
					case VerificationOperation::IntegerConstant:
						out.valid    = true;
						out.constant = def.immediate_negative
						                 ? -static_cast<KernelInt128>(def.immediate)
						                 : static_cast<KernelInt128>(def.immediate);
						return true;
					case VerificationOperation::BoolConstant:
						out.valid    = true;
						out.constant = def.immediate != 0 ? 1 : 0;
						return true;
					case VerificationOperation::Declassify:
						return MapValueToSmtLinearForm(
							dop(0), st, atom_to_smt_var, out, false, depth + 1);
					case VerificationOperation::Convert:
						if (!def.in_wrapping && def.type.IsValid()
						    && def.type.value < m_module.types.size()
						    && m_module.types[def.type.value].kind != VerificationTypeKind::Bool)
							return MapValueToSmtLinearForm(
								dop(0), st, atom_to_smt_var, out, false, depth + 1);
						return false;
					case VerificationOperation::Length:
						{
							const ValueId seq = dop(0);
							if (!seq.IsValid() || seq.value >= m_fn.values.size())
								return false;
							const VerificationTypeId stid = m_fn.values[seq.value].type;
							if (stid.IsValid() && stid.value < m_module.types.size()
							    && m_module.types[stid.value].kind == VerificationTypeKind::Array)
							{
								out.valid    = true;
								out.constant = static_cast<KernelInt128>(
									m_module.types[stid.value].array_length);
								return true;
							}
							if (auto ait = st.val_place_alias.find(seq.value);
							    ait != st.val_place_alias.end())
							{
								if (auto paid = FindAtom(
										AtomKey{KernelIrVarKind::PlaceLength, ait->second}))
									if (auto sit = atom_to_smt_var.find(*paid);
									    sit != atom_to_smt_var.end())
									{
										out.valid = true;
										out.terms = {{sit->second, 1}};
										return true;
									}
								const std::uint32_t cp = CanonicalPlaceLen(ait->second, st);
								if (cp != ait->second)
									if (auto paid = FindAtom(
											AtomKey{KernelIrVarKind::PlaceLength, cp}))
										if (auto sit = atom_to_smt_var.find(*paid);
										    sit != atom_to_smt_var.end())
										{
											out.valid = true;
											out.terms = {{sit->second, 1}};
											return true;
										}
							}
							if (auto vaid = FindAtom(AtomKey{KernelIrVarKind::ValueLength, seq.value}))
								if (auto sit = atom_to_smt_var.find(*vaid);
								    sit != atom_to_smt_var.end())
								{
									out.valid = true;
									out.terms = {{sit->second, 1}};
									return true;
								}
							return false;
						}
					case VerificationOperation::CheckedNegate:
						{
							LinearForm a;
							if (!MapValueToSmtLinearForm(
									dop(0), st, atom_to_smt_var, a, false, depth + 1))
								return false;
							KernelInt128 nc = 0;
							if (!CheckedNeg128(a.constant, nc))
								return false;
							a.constant = nc;
							for (auto& [sv, c]: a.terms)
							{
								KernelInt128 neg = 0;
								if (!CheckedNeg128(c, neg))
									return false;
								c = neg;
							}
							out = std::move(a);
							return true;
						}
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::CheckedSubtract:
						{
							LinearForm a;
							LinearForm b;
							if (!MapValueToSmtLinearForm(
									dop(0), st, atom_to_smt_var, a, false, depth + 1)
							    || !MapValueToSmtLinearForm(
									dop(1), st, atom_to_smt_var, b, false, depth + 1))
								return false;
							const bool is_sub =
								def.operation == VerificationOperation::CheckedSubtract;
							KernelInt128 csum = 0;
							if (is_sub ? !CheckedSub128(a.constant, b.constant, csum)
							           : !CheckedAdd128(a.constant, b.constant, csum))
								return false;
							a.constant = csum;
							for (const auto& [sv, c]: b.terms)
							{
								KernelInt128 sc = c;
								if (is_sub && !CheckedNeg128(c, sc))
									return false;
								a.terms.emplace_back(sv, sc);
							}
							out = std::move(a);
							return true;
						}
					case VerificationOperation::CheckedMultiply:
						{
							LinearForm a;
							LinearForm b;
							if (!MapValueToSmtLinearForm(
									dop(0), st, atom_to_smt_var, a, false, depth + 1)
							    || !MapValueToSmtLinearForm(
									dop(1), st, atom_to_smt_var, b, false, depth + 1))
								return false;
							if (a.terms.empty())
								std::swap(a, b);
							if (b.terms.empty())
							{
								const KernelInt128 k  = b.constant;
								KernelInt128       nc = 0;
								if (!CheckedMul128(a.constant, k, nc))
									return false;
								a.constant = nc;
								for (auto& [sv, c]: a.terms)
								{
									KernelInt128 p = 0;
									if (!CheckedMul128(c, k, p))
										return false;
									c = p;
								}
								out = std::move(a);
								return true;
							}
							return false;
						}
					default: return false;
				}
			}

			bool VerifyFarkasProvenance(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const ProofWitness&            w,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				if (!w.has_ir_bindings)
				{
					err = "Farkas witness missing IR variable provenance bindings";
					return false;
				}

				const auto prop_val = EvalObligationProposition(inst, kind, clause_index, st);
				if (prop_val && *prop_val)
					return true;

				std::unordered_map<std::uint32_t, KernelIrVarBinding> var_bind;
				std::unordered_map<std::uint32_t, std::uint32_t>      atom_to_smt_var;
				std::unordered_map<std::uint32_t, OptInterval>        smt_var_iv;
				for (const KernelIrVarBinding& b: w.ir_bindings)
				{
					if (!var_bind.emplace(b.var_id, b).second)
					{
						err = "Farkas witness contains duplicate IR variable binding for v"
						    + std::to_string(b.var_id);
						return false;
					}
					if (b.kind == KernelIrVarKind::Value || b.kind == KernelIrVarKind::ValueLength)
					{
						if (b.ir_id >= m_fn.values.size())
						{
							err = "Farkas IR binding references out-of-range ValueId";
							return false;
						}
						smt_var_iv[b.var_id] =
							b.kind == KernelIrVarKind::Value
								? EvalValIv(ValueId::FromIndex(b.ir_id), st)
								: EvalLenIv(ValueId::FromIndex(b.ir_id), st);
					}
					else if (b.kind == KernelIrVarKind::Place
					         || b.kind == KernelIrVarKind::PlaceLength)
					{
						if (b.ir_id >= m_fn.places.size())
						{
							err = "Farkas IR binding references out-of-range PlaceId";
							return false;
						}
						smt_var_iv[b.var_id] =
							b.kind == KernelIrVarKind::Place
								? EvalPlaceIv(PlaceId::FromIndex(b.ir_id), st)
								: EvalPlaceLenIv(PlaceId::FromIndex(b.ir_id), st);
					}
					if (b.kind != KernelIrVarKind::Aux)
					{
						const std::uint32_t aid = InternAtom(AtomKey{b.kind, b.ir_id});
						atom_to_smt_var[aid]    = b.var_id;
					}
				}

				// Propagate `Value <-> Place` and `ValueLength <-> PlaceLength` aliases in
				// `atom_to_smt_var` so IR linear facts referencing `Place(p)` / `PlaceLength(p)`
				// match SMT bindings referencing an aliased `Parameter`/`Load` value (and vice versa).
				for (const auto& [svid, b]: var_bind)
				{
					if (b.kind == KernelIrVarKind::Value)
					{
						if (auto ait = st.val_place_alias.find(b.ir_id);
						    ait != st.val_place_alias.end())
						{
							atom_to_smt_var.emplace(
								InternAtom(AtomKey{KernelIrVarKind::Place, ait->second}), svid);
							for (const auto& [v2, p2]: st.val_place_alias)
								if (p2 == ait->second)
									atom_to_smt_var.emplace(
										InternAtom(AtomKey{KernelIrVarKind::Value, v2}), svid);
						}
					}
					else if (b.kind == KernelIrVarKind::ValueLength)
					{
						if (auto ait = st.val_place_alias.find(b.ir_id);
						    ait != st.val_place_alias.end())
						{
							atom_to_smt_var.emplace(
								InternAtom(AtomKey{KernelIrVarKind::PlaceLength, ait->second}),
								svid);
							for (const auto& [v2, p2]: st.val_place_alias)
								if (p2 == ait->second)
									atom_to_smt_var.emplace(
										InternAtom(AtomKey{KernelIrVarKind::ValueLength, v2}),
										svid);
						}
					}
					else if (b.kind == KernelIrVarKind::Place)
					{
						for (const auto& [v2, p2]: st.val_place_alias)
							if (p2 == b.ir_id)
								atom_to_smt_var.emplace(
									InternAtom(AtomKey{KernelIrVarKind::Value, v2}), svid);
						const std::uint32_t cp = CanonicalPlace(b.ir_id, st);
						atom_to_smt_var.emplace(
							InternAtom(AtomKey{KernelIrVarKind::Place, cp}), svid);
						for (const auto& [qp, rp]: st.place_alias)
							if (CanonicalPlace(qp, st) == cp)
								atom_to_smt_var.emplace(
									InternAtom(AtomKey{KernelIrVarKind::Place, qp}), svid);
					}
					else if (b.kind == KernelIrVarKind::PlaceLength)
					{
						for (const auto& [v2, p2]: st.val_place_alias)
							if (p2 == b.ir_id)
								atom_to_smt_var.emplace(
									InternAtom(AtomKey{KernelIrVarKind::ValueLength, v2}), svid);
						const std::uint32_t clp = CanonicalPlaceLen(b.ir_id, st);
						atom_to_smt_var.emplace(
							InternAtom(AtomKey{KernelIrVarKind::PlaceLength, clp}), svid);
						for (const auto& [qp, rp]: st.place_len_alias)
							if (CanonicalPlaceLen(qp, st) == clp)
								atom_to_smt_var.emplace(
									InternAtom(AtomKey{KernelIrVarKind::PlaceLength, qp}), svid);
					}
				}

				// Ground solver-internal `OP_ITE` aux variables (not in `var_bind`) to matching
				// unmapped IR `Phi` atoms in `st.disj_facts`!
				std::unordered_set<std::uint32_t> grounded_aux;
				if (!st.disj_facts.empty() && !w.farkas.disjunctions.empty())
				{
					std::unordered_set<std::uint32_t> cand_aux;
					for (const auto& [da_w, db_w]: w.farkas.disjunctions)
					{
						for (const auto& c: da_w)
							for (const auto& [v, coeff]: c.terms)
								if (coeff != 0 && var_bind.count(v) == 0)
									cand_aux.insert(v);
						for (const auto& c: db_w)
							for (const auto& [v, coeff]: c.terms)
								if (coeff != 0 && var_bind.count(v) == 0)
									cand_aux.insert(v);
					}
					for (const auto& [da_ir, db_ir]: st.disj_facts)
					{
						std::optional<std::uint32_t> missing_aid;
						bool                         multiple = false;
						auto scan_side = [&](const std::vector<KernelLinearConstraint>& side)
						{
							for (const auto& c: side)
								for (const auto& [aid, coeff]: c.terms)
									if (coeff != 0 && atom_to_smt_var.count(aid) == 0)
									{
										if (!missing_aid)
											missing_aid = aid;
										else if (*missing_aid != aid)
											multiple = true;
									}
						};
						scan_side(da_ir);
						scan_side(db_ir);
						if (!missing_aid || multiple || *missing_aid >= m_atoms.size())
							continue;
						for (std::uint32_t v_aux: cand_aux)
						{
							if (grounded_aux.count(v_aux) != 0)
								continue;
							auto try_remap = [&](const KernelLinearConstraint& in,
							                     KernelLinearConstraint&       out) -> bool
							{
								out.terms.clear();
								out.rhs = in.rhs;
								for (const auto& [aid, coeff]: in.terms)
								{
									if (coeff == 0)
										continue;
									std::uint32_t sv = 0;
									if (aid == *missing_aid)
										sv = v_aux;
									else if (auto it = atom_to_smt_var.find(aid);
									         it != atom_to_smt_var.end())
										sv = it->second;
									else
										return false;
									out.terms.emplace_back(sv, coeff);
								}
								out = NormalizeLinearConstraint(out);
								return true;
							};
							std::vector<KernelLinearConstraint> ma;
							std::vector<KernelLinearConstraint> mb;
							bool                                ok_r = true;
							for (const auto& c: da_ir)
							{
								KernelLinearConstraint mc;
								if (!try_remap(c, mc))
								{
									ok_r = false;
									break;
								}
								ma.push_back(std::move(mc));
							}
							for (const auto& c: db_ir)
							{
								KernelLinearConstraint mc;
								if (!try_remap(c, mc))
								{
									ok_r = false;
									break;
								}
								mb.push_back(std::move(mc));
							}
							if (!ok_r || ma.empty() || mb.empty())
								continue;
							auto arm_subset = [&](const std::vector<KernelLinearConstraint>& w_arm,
							                      const std::vector<KernelLinearConstraint>& ir_arm)
								-> bool
							{
								if (w_arm.empty())
									return false;
								for (const auto& wc: w_arm)
								{
									const auto nwc = NormalizeLinearConstraint(wc);
									bool       hit = false;
									for (const auto& ic: ir_arm)
										if (LinearConstraintImpliedBySingle(nwc, ic))
										{
											hit = true;
											break;
										}
									if (!hit)
										return false;
								}
								return true;
							};
							bool matched_aux = false;
							for (const auto& [da_w, db_w]: w.farkas.disjunctions)
							{
								if ((arm_subset(da_w, ma) && arm_subset(db_w, mb))
								    || (arm_subset(da_w, mb) && arm_subset(db_w, ma)))
								{
									matched_aux = true;
									break;
								}
							}
							if (matched_aux)
							{
								atom_to_smt_var[*missing_aid] = v_aux;
								grounded_aux.insert(v_aux);
								const AtomKey& ak = m_atoms[*missing_aid];
								var_bind[v_aux]   = KernelIrVarBinding{v_aux, ak.kind, ak.id};
								if (ak.kind == KernelIrVarKind::Value)
									smt_var_iv[v_aux] =
										EvalValIv(ValueId::FromIndex(ak.id), st);
								else if (ak.kind == KernelIrVarKind::Place)
									smt_var_iv[v_aux] =
										EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
								break;
							}
						}
					}
				}

				for (const KernelLinearConstraint& raw_c: w.farkas.base_constraints)
				{
					const KernelLinearConstraint nc = NormalizeLinearConstraint(raw_c);
					if (nc.terms.empty() && nc.rhs < 0 && !(prop_val && *prop_val))
					{
						err = "Farkas witness injects forged constant contradiction `0 <= -1`";
						return false;
					}
				}

				std::unordered_set<std::uint32_t> used_base;
				std::unordered_set<std::uint32_t> used_disj;
				CollectUsedFarkasRefs(w.farkas, used_base, used_disj);

				std::vector<KernelLinearConstraint> J;
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>
				    D;

				for (const auto& [svid, iv]: smt_var_iv)
				{
					if (!iv.known)
						continue;
					J.push_back(KernelLinearConstraint{{{svid, 1}}, iv.hi});
					KernelInt128 neg_lo = 0;
					if (CheckedNeg128(iv.lo, neg_lo))
						J.push_back(KernelLinearConstraint{{{svid, -1}}, neg_lo});
				}

				auto remap_constraint = [&](const KernelLinearConstraint& c,
				                            KernelLinearConstraint&       out) -> bool
				{
					out.terms.clear();
					out.rhs = c.rhs;
					for (const auto& [aid, coeff]: c.terms)
					{
						if (coeff == 0)
							continue;
						auto it = atom_to_smt_var.find(aid);
						if (it == atom_to_smt_var.end())
							return false;
						out.terms.emplace_back(it->second, coeff);
					}
					out = NormalizeLinearConstraint(out);
					return true;
				};

				for (const KernelLinearConstraint& lf: st.linear_facts)
				{
					KernelLinearConstraint mapped;
					if (remap_constraint(lf, mapped))
						J.push_back(std::move(mapped));
				}
				for (const auto& [da, db]: st.disj_facts)
				{
					// Sound propositional weakening: `(A1 /\ A2) \/ (B1 /\ B2)` implies
					// `A1 \/ B1`, so dropping individual conjuncts referencing unmapped IR
					// atoms preserves validity as long as both arms remain non-empty!
					std::vector<KernelLinearConstraint> ma;
					std::vector<KernelLinearConstraint> mb;
					for (const auto& c: da)
					{
						KernelLinearConstraint mc;
						if (remap_constraint(c, mc))
							ma.push_back(std::move(mc));
					}
					for (const auto& c: db)
					{
						KernelLinearConstraint mc;
						if (remap_constraint(c, mc))
							mb.push_back(std::move(mc));
					}
					if (!ma.empty() && !mb.empty())
						D.emplace_back(std::move(ma), std::move(mb));
				}

				for (const auto& [svid, b]: var_bind)
				{
					if (b.kind == KernelIrVarKind::Value)
					{
						if (auto ait = st.val_place_alias.find(b.ir_id);
						    ait != st.val_place_alias.end())
						{
							if (auto paid = FindAtom(AtomKey{KernelIrVarKind::Place, ait->second}))
								if (auto ps = atom_to_smt_var.find(*paid);
								    ps != atom_to_smt_var.end() && ps->second != svid)
								{
									J.push_back(NormalizeLinearConstraint(
										KernelLinearConstraint{{{svid, 1}, {ps->second, -1}}, 0}));
									J.push_back(NormalizeLinearConstraint(
										KernelLinearConstraint{{{svid, -1}, {ps->second, 1}}, 0}));
								}
						}
						// Sound IR definition identity: for any bound SSA value `v` defined by a
						// linear IR op (e.g. `m_old = n - i_old`, `i_new = i_old + 1`, `len = dst.len`),
						// `svid == def(v)` is an exact definitional tautology in VerificationIR!
						LinearForm def_lf;
						if (MapValueToSmtLinearForm(
								ValueId::FromIndex(b.ir_id), st, atom_to_smt_var, def_lf, true))
						{
							LinearForm sv_lf;
							sv_lf.valid = true;
							sv_lf.terms = {{svid, 1}};
							KernelLinearConstraint eq1;
							KernelLinearConstraint eq2;
							if (MakeDiffLe(sv_lf, def_lf, 0, eq1) && !eq1.terms.empty())
								J.push_back(std::move(eq1));
							if (MakeDiffLe(def_lf, sv_lf, 0, eq2) && !eq2.terms.empty())
								J.push_back(std::move(eq2));
						}
						// Also tighten scalar bounds on `svid` from `st.linear_facts` matching
						// `svid`'s linear IR expression (e.g. `m_old = n - i_old` + `i_old < n`
						// => `m_old >= 1`).
						const InstructionId did = m_fn.values[b.ir_id].definition;
						if (did.IsValid() && did.value < m_fn.instructions.size())
						{
							const VerificationOperation dop =
								m_fn.instructions[did.value].operation;
							if (dop == VerificationOperation::CheckedAdd
							    || dop == VerificationOperation::CheckedSubtract
							    || dop == VerificationOperation::CheckedNegate
							    || dop == VerificationOperation::CheckedMultiply)
							{
								const LinearForm ir_lf =
									ExtractLinearFormConst(ValueId::FromIndex(b.ir_id), st);
								if (ir_lf.valid && !ir_lf.terms.empty() && ir_lf.terms.size() <= 3)
								{
									KernelLinearConstraint norm_ir;
									norm_ir.terms = ir_lf.terms;
									norm_ir       = NormalizeLinearConstraint(norm_ir);
									auto floor_div = [](KernelInt128 num, KernelInt128 den)
										-> KernelInt128
									{
										KernelInt128 q = num / den;
										KernelInt128 r = num % den;
										if (r < 0)
											--q;
										return q;
									};
									for (const KernelLinearConstraint& lf: st.linear_facts)
									{
										if (lf.terms.size() != norm_ir.terms.size())
											continue;
										bool         same = true;
										bool         opp  = true;
										KernelInt128 k    = 0;
										for (std::size_t ti = 0; ti < lf.terms.size(); ++ti)
										{
											if (lf.terms[ti].first != norm_ir.terms[ti].first
											    || norm_ir.terms[ti].second == 0)
											{
												same = opp = false;
												break;
											}
											const KernelInt128 a = lf.terms[ti].second;
											const KernelInt128 c = norm_ir.terms[ti].second;
											if (a % c != 0)
											{
												same = opp = false;
												break;
											}
											const KernelInt128 ratio = a / c;
											if (ti == 0)
											{
												if (ratio > 0)
												{
													opp = false;
													k   = ratio;
												}
												else if (ratio < 0 && ratio != kI128Min)
												{
													same = false;
													k    = -ratio;
												}
												else
												{
													same = opp = false;
													break;
												}
											}
											else
											{
												if (same && ratio != k)
													same = false;
												if (opp && ratio != -k)
													opp = false;
											}
										}
										if (same && k > 0)
										{
											// `k * (svid - c) <= lf.rhs` => `svid <= floor((lf.rhs + k*c)/k)`
											KernelInt128 kc  = 0;
											KernelInt128 num = 0;
											if (CheckedMul128(k, ir_lf.constant, kc)
											    && CheckedAdd128(lf.rhs, kc, num))
											{
												const KernelInt128 ub = floor_div(num, k);
												J.push_back(KernelLinearConstraint{{{svid, 1}}, ub});
											}
										}
										else if (opp && k > 0)
										{
											// `-k * (svid - c) <= lf.rhs` => `-svid <= floor((lf.rhs - k*c)/k)`
											KernelInt128 kc  = 0;
											KernelInt128 num = 0;
											if (CheckedMul128(k, ir_lf.constant, kc)
											    && CheckedSub128(lf.rhs, kc, num))
											{
												const KernelInt128 neg_lb = floor_div(num, k);
												J.push_back(
													KernelLinearConstraint{{{svid, -1}}, neg_lb});
											}
										}
									}
								}
							}
						}
					}
					else if (b.kind == KernelIrVarKind::ValueLength)
					{
						if (auto ait = st.val_place_alias.find(b.ir_id);
						    ait != st.val_place_alias.end())
						{
							if (auto paid =
							        FindAtom(AtomKey{KernelIrVarKind::PlaceLength, ait->second}))
								if (auto ps = atom_to_smt_var.find(*paid);
								    ps != atom_to_smt_var.end() && ps->second != svid)
								{
									J.push_back(NormalizeLinearConstraint(
										KernelLinearConstraint{{{svid, 1}, {ps->second, -1}}, 0}));
									J.push_back(NormalizeLinearConstraint(
										KernelLinearConstraint{{{svid, -1}, {ps->second, 1}}, 0}));
								}
						}
					}
				}

				AddNegatedObligationConstraints(
					inst, kind, clause_index, st, atom_to_smt_var, J, D);

				for (auto& c: J)
					c = NormalizeLinearConstraint(c);
				ExpandTransitiveDiffs(J, D);

				auto is_entailed_by_ir = [&](const KernelLinearConstraint& target) -> bool
				{
					auto smt_expr_max =
						[&](const std::vector<std::pair<std::uint32_t, KernelInt128>>& terms,
						    KernelInt128& out_hi) -> bool
					{
						KernelInt128 upper = 0;
						for (const auto& [v, coeff]: terms)
						{
							if (coeff == 0)
								continue;
							auto it = smt_var_iv.find(v);
							if (it == smt_var_iv.end() || !it->second.known)
								return false;
							const KernelInt128 ep   = coeff > 0 ? it->second.hi : it->second.lo;
							KernelInt128       prod = 0;
							if (!CheckedMul128(coeff, ep, prod)
							    || !CheckedAdd128(upper, prod, upper))
								return false;
						}
						out_hi = upper;
						return true;
					};
					{
						KernelInt128 upper = 0;
						if (!target.terms.empty() && smt_expr_max(target.terms, upper)
						    && upper <= target.rhs)
							return true;
					}
					for (const KernelLinearConstraint& j: J)
					{
						if (LinearConstraintImpliedBySingle(target, j))
							return true;
						if (target.terms.size() <= 3 && j.terms.size() <= 4)
						{
							KernelLinearConstraint rem;
							rem.terms = target.terms;
							bool ok_r = true;
							for (const auto& [v, c]: j.terms)
							{
								KernelInt128 nc = 0;
								if (!CheckedNeg128(c, nc))
								{
									ok_r = false;
									break;
								}
								rem.terms.emplace_back(v, nc);
							}
							if (!ok_r)
								continue;
							rem = NormalizeLinearConstraint(rem);
							if (rem.terms.size() <= 2)
							{
								KernelInt128 rhi   = 0;
								KernelInt128 total = 0;
								if (smt_expr_max(rem.terms, rhi)
								    && CheckedAdd128(j.rhs, rhi, total) && total <= target.rhs)
									return true;
							}
						}
					}
					// Fallback: lift bound SMT variables back to IR atoms and check multi-hop
					// entailment directly in `st.linear_facts` (handles intermediate IR variables
					// eliminated by `RunSmtFallback`, e.g. `i < node_count <= nodes.len == live.len`).
					if (!target.terms.empty() && target.terms.size() <= 3)
					{
						KernelLinearConstraint ir_target;
						ir_target.rhs = target.rhs;
						bool all_bound = true;
						for (const auto& [sv, coeff]: target.terms)
						{
							auto bit = var_bind.find(sv);
							if (bit == var_bind.end() || bit->second.kind == KernelIrVarKind::Aux)
							{
								all_bound = false;
								break;
							}
							const std::uint32_t aid =
								InternAtom(AtomKey{bit->second.kind, bit->second.ir_id});
							ir_target.terms.emplace_back(aid, coeff);
						}
						if (all_bound && IsLinearConEntailedByIr(ir_target, st))
							return true;
					}
					return false;
				};

				// Identify strictly conservative linear definitions `v_aux == E` in
				// `base_constraints` (emitted by `apply_gcd_cuts` or when `lia_solver`
				// lowers `x == Ite(...)` via `x == v_aux`).
				// Soundness invariants:
				//   1. Only an unbound/Aux variable `v_aux` may be defined, and AT MOST ONCE.
				//   2. Only the exact opposite pair `(+v_aux + R <= rhs, -v_aux - R <= -rhs)`
				//      is marked as a conservative definition (`def_constraint_ids`).
				//   3. The definition graph over all defined aux variables MUST be acyclic
				//      and expand solely to bound non-Aux IR variables.
				//   4. Every OTHER base constraint and every disjunction arm has `v_aux -> E`
				//      substituted uniformly and MUST still be independently entailed by IR!
				//      Incompatible definitions (`v_aux == x` and `v_aux == y`) or forged
				//      bounds (`v_aux <= 0 && -v_aux <= -1`) therefore fail entailment.
				auto is_bound_ir_var = [&](std::uint32_t v) -> bool
				{
					auto it = var_bind.find(v);
					return it != var_bind.end() && it->second.kind != KernelIrVarKind::Aux;
				};
				struct RawAuxDef
				{
					std::vector<std::pair<std::uint32_t, KernelInt128>> terms;
					KernelInt128                                        cnst = 0;
					std::uint32_t                                       cid0 = 0;
					std::uint32_t                                       cid1 = 0;
				};
				std::unordered_map<std::uint32_t, RawAuxDef> raw_aux_defs;
				std::unordered_set<std::uint32_t>            def_constraint_ids;
				{
					std::vector<KernelLinearConstraint> norm_base;
					norm_base.reserve(w.farkas.base_constraints.size());
					for (const auto& raw_c: w.farkas.base_constraints)
						norm_base.push_back(NormalizeLinearConstraint(raw_c));
					for (std::size_t i = 0; i < norm_base.size(); ++i)
					{
						if (def_constraint_ids.count(static_cast<std::uint32_t>(i)) != 0)
							continue;
						const auto& c = norm_base[i];
						if (c.terms.empty())
							continue;
						// Find matching opposite inequality `-c.terms <= -c.rhs`.
						KernelInt128 neg_rhs = 0;
						if (!CheckedNeg128(c.rhs, neg_rhs))
							continue;
						std::optional<std::size_t> opp_idx;
						for (std::size_t j = i + 1; j < norm_base.size(); ++j)
						{
							if (def_constraint_ids.count(static_cast<std::uint32_t>(j)) != 0)
								continue;
							const auto& o = norm_base[j];
							if (o.rhs != neg_rhs || o.terms.size() != c.terms.size())
								continue;
							bool exact_opp = true;
							for (std::size_t t = 0; t < c.terms.size(); ++t)
							{
								KernelInt128 nk = 0;
								if (o.terms[t].first != c.terms[t].first
								    || !CheckedNeg128(c.terms[t].second, nk)
								    || o.terms[t].second != nk)
								{
									exact_opp = false;
									break;
								}
							}
							if (exact_opp)
							{
								opp_idx = j;
								break;
							}
						}
						if (!opp_idx)
							continue;
						// Find a single still-undefined unbound/Aux variable with |coeff| == 1.
						std::optional<std::pair<std::uint32_t, KernelInt128>> cand_aux;
						std::size_t                                           unbound_cnt = 0;
						for (const auto& [v, k]: c.terms)
						{
							if (!is_bound_ir_var(v) && raw_aux_defs.count(v) == 0)
							{
								++unbound_cnt;
								if (k == 1 || k == -1)
									cand_aux = {v, k};
							}
						}
						if (unbound_cnt != 1 || !cand_aux)
							continue;
						const auto [va, va_k] = *cand_aux;
						// From `va_k * va + sum_{u != va} k_u * u == c.rhs`:
						// `va = (-va_k) * sum_{u != va} k_u * u + va_k * c.rhs`.
						RawAuxDef def;
						def.cid0 = static_cast<std::uint32_t>(i);
						def.cid1 = static_cast<std::uint32_t>(*opp_idx);
						bool ok  = CheckedMul128(va_k, c.rhs, def.cnst);
						for (const auto& [u, ku]: c.terms)
						{
							if (u == va)
								continue;
							KernelInt128 nk = 0;
							if (!CheckedMul128(-va_k, ku, nk))
							{
								ok = false;
								break;
							}
							def.terms.emplace_back(u, nk);
						}
						if (ok)
						{
							raw_aux_defs.emplace(va, std::move(def));
							def_constraint_ids.insert(static_cast<std::uint32_t>(i));
							def_constraint_ids.insert(static_cast<std::uint32_t>(*opp_idx));
						}
					}
				}
				// Transitively expand acyclic definitions onto bound IR variables only.
				std::unordered_map<std::uint32_t, LinearForm> aux_defs;
				{
					std::unordered_map<std::uint32_t, std::uint8_t> color;
					auto expand = [&](const auto& self, std::uint32_t v, LinearForm& out) -> bool
					{
						if (is_bound_ir_var(v))
						{
							out.valid    = true;
							out.constant = 0;
							out.terms    = {{v, 1}};
							return true;
						}
						if (auto it = aux_defs.find(v); it != aux_defs.end())
						{
							out = it->second;
							return true;
						}
						auto rit = raw_aux_defs.find(v);
						if (rit == raw_aux_defs.end() || color[v] == 1u)
							return false;
						color[v] = 1u;
						std::unordered_map<std::uint32_t, KernelInt128> acc;
						KernelInt128                                    cnst = rit->second.cnst;
						for (const auto& [u, ku]: rit->second.terms)
						{
							LinearForm sub;
							if (!self(self, u, sub))
								return false;
							KernelInt128 cp = 0;
							if (!CheckedMul128(ku, sub.constant, cp)
							    || !CheckedAdd128(cnst, cp, cnst))
								return false;
							for (const auto& [bv, bk]: sub.terms)
							{
								KernelInt128 tp  = 0;
								KernelInt128 sum = 0;
								if (!CheckedMul128(ku, bk, tp)
								    || !CheckedAdd128(acc[bv], tp, sum))
									return false;
								acc[bv] = sum;
							}
						}
						color[v]     = 2u;
						out.valid    = true;
						out.constant = cnst;
						out.terms.clear();
						for (const auto& [bv, bk]: acc)
							if (bk != 0)
								out.terms.emplace_back(bv, bk);
						std::sort(out.terms.begin(), out.terms.end());
						aux_defs[v] = out;
						return true;
					};
					for (const auto& [va, def]: raw_aux_defs)
					{
						LinearForm expanded;
						if (!expand(expand, va, expanded))
						{
							// Cyclic or ungrounded definition: revoke its definition exemption!
							def_constraint_ids.erase(def.cid0);
							def_constraint_ids.erase(def.cid1);
						}
					}
				}
				auto subst_aux_constraint = [&](const KernelLinearConstraint& in,
				                                KernelLinearConstraint&       out) -> bool
				{
					if (aux_defs.empty())
					{
						out = NormalizeLinearConstraint(in);
						return true;
					}
					KernelInt128                                    rhs = in.rhs;
					std::unordered_map<std::uint32_t, KernelInt128> acc;
					for (const auto& [v, coeff]: in.terms)
					{
						if (coeff == 0)
							continue;
						auto ait = aux_defs.find(v);
						if (ait == aux_defs.end())
						{
							KernelInt128 sum = 0;
							if (!CheckedAdd128(acc[v], coeff, sum))
								return false;
							acc[v] = sum;
							continue;
						}
						KernelInt128 cp = 0;
						if (!CheckedMul128(coeff, ait->second.constant, cp)
						    || !CheckedSub128(rhs, cp, rhs))
							return false;
						for (const auto& [bv, bk]: ait->second.terms)
						{
							KernelInt128 tp  = 0;
							KernelInt128 sum = 0;
							if (!CheckedMul128(coeff, bk, tp)
							    || !CheckedAdd128(acc[bv], tp, sum))
								return false;
							acc[bv] = sum;
						}
					}
					out.rhs = rhs;
					out.terms.clear();
					for (const auto& [v, c]: acc)
						if (c != 0)
							out.terms.emplace_back(v, c);
					std::sort(out.terms.begin(), out.terms.end());
					return true;
				};
				auto subst_aux_arm =
					[&](const std::vector<KernelLinearConstraint>& arm,
					    std::vector<KernelLinearConstraint>&       out) -> bool
				{
					out.clear();
					out.reserve(arm.size());
					for (const auto& c: arm)
					{
						KernelLinearConstraint sc;
						if (!subst_aux_constraint(c, sc))
							return false;
						out.push_back(std::move(sc));
					}
					return true;
				};

				for (std::uint32_t didx: used_disj)
				{
					if (didx >= w.farkas.disjunctions.size())
						continue;
					const auto& [raw_da, raw_db] = w.farkas.disjunctions[didx];
					std::vector<KernelLinearConstraint> da;
					std::vector<KernelLinearConstraint> db;
					if (!subst_aux_arm(raw_da, da) || !subst_aux_arm(raw_db, db))
					{
						err = "Farkas witness arithmetic overflow substituting aux variable in "
						      "disjunction #"
						    + std::to_string(didx);
						return false;
					}
					if (IsTautologicalLinearDisjunction(da, db))
						continue;
					// Sound existential tautology for fresh unbound solver ITE aux variables:
					// if a single unbound variable `v_aux` appears ONLY in this disjunction
					// (never in `var_bind`, `used_base`, or any other `used_disj`), and each
					// arm defines `v_aux == E_i` via opposite inequalities `v_aux - E_i <= 0`
					// and `E_i - v_aux <= 0`, and the remaining arm guards form a tautological
					// partition `C || !C`, then `exists v_aux. (C /\ v_aux = E1) \/ (!C /\ v_aux = E2)`
					// is a pure first-order tautology!
					{
						std::optional<std::uint32_t> fresh_aux;
						bool                         single_aux = true;
						auto scan_unbound = [&](const std::vector<KernelLinearConstraint>& arm)
						{
							for (const auto& c: arm)
								for (const auto& [v, k]: c.terms)
									if (k != 0 && var_bind.count(v) == 0)
									{
										if (!fresh_aux)
											fresh_aux = v;
										else if (*fresh_aux != v)
											single_aux = false;
									}
						};
						scan_unbound(da);
						scan_unbound(db);
						if (single_aux && fresh_aux)
						{
							const std::uint32_t va       = *fresh_aux;
							bool                isolated = true;
							for (std::uint32_t cid: used_base)
							{
								if (cid >= w.farkas.base_constraints.size())
									continue;
								for (const auto& [v, k]: w.farkas.base_constraints[cid].terms)
									if (k != 0 && v == va)
									{
										isolated = false;
										break;
									}
								if (!isolated)
									break;
							}
							if (isolated)
							{
								for (std::uint32_t od: used_disj)
								{
									if (od == didx || od >= w.farkas.disjunctions.size())
										continue;
									for (const auto& c: w.farkas.disjunctions[od].first)
										for (const auto& [v, k]: c.terms)
											if (k != 0 && v == va)
												isolated = false;
									for (const auto& c: w.farkas.disjunctions[od].second)
										for (const auto& [v, k]: c.terms)
											if (k != 0 && v == va)
												isolated = false;
									if (!isolated)
										break;
								}
							}
							if (isolated)
							{
								auto strip_aux_def =
									[&](const std::vector<KernelLinearConstraint>& arm,
									    std::vector<KernelLinearConstraint>&       rest) -> bool
								{
									rest.clear();
									std::vector<KernelLinearConstraint> pos_defs;
									std::vector<KernelLinearConstraint> neg_defs;
									for (const auto& raw_c: arm)
									{
										const auto   nc = NormalizeLinearConstraint(raw_c);
										KernelInt128 ac = 0;
										for (const auto& [v, k]: nc.terms)
											if (v == va)
												ac = k;
										if (ac == 0)
											rest.push_back(nc);
										else if (ac == 1)
											pos_defs.push_back(nc);
										else if (ac == -1)
											neg_defs.push_back(nc);
										else
											return false;
									}
									if (pos_defs.size() != 1 || neg_defs.size() != 1)
										return false;
									// Verify `pos_defs[0]` and `neg_defs[0]` are exact opposites
									// (`v_aux - E <= c` and `-v_aux + E <= -c`, i.e. `v_aux == E + c`).
									KernelLinearConstraint sum;
									sum.terms = pos_defs[0].terms;
									sum.terms.insert(
										sum.terms.end(),
										neg_defs[0].terms.begin(),
										neg_defs[0].terms.end());
									if (!CheckedAdd128(
											pos_defs[0].rhs, neg_defs[0].rhs, sum.rhs))
										return false;
									sum = NormalizeLinearConstraint(sum);
									return sum.terms.empty() && sum.rhs == 0;
								};
								std::vector<KernelLinearConstraint> ra;
								std::vector<KernelLinearConstraint> rb;
								if (strip_aux_def(da, ra) && strip_aux_def(db, rb)
								    && IsTautologicalLinearDisjunction(ra, rb))
									continue;
							}
						}
					}
					// Sound propositional weakening: if every constraint in `da` (or in `db`)
					// is already entailed by `J` (e.g. `xs.len != 0` split into `xs.len <= -1 ||
					// xs.len >= 1` when `J => xs.len >= 1`), then `J => (da || db)` holds!
					auto arm_entailed_by_ir =
						[&](const std::vector<KernelLinearConstraint>& arm) -> bool
					{
						for (const auto& cc: arm)
							if (!is_entailed_by_ir(NormalizeLinearConstraint(cc)))
								return false;
						return true;
					};
					if (arm_entailed_by_ir(da) || arm_entailed_by_ir(db))
						continue;
					bool matched = false;
					// Helper: check if `cand` is entailed by `ref U J` (and optionally the
					// negation of a single-constraint sibling branch `other_branch`).
					auto side_ok = [&](const std::vector<KernelLinearConstraint>& cand,
					                   const std::vector<KernelLinearConstraint>& ref,
					                   const std::vector<KernelLinearConstraint>& other_branch)
						-> bool
					{
						if (cand.empty() || ref.empty())
							return false;
						for (const auto& cc: cand)
						{
							const auto nc = NormalizeLinearConstraint(cc);
							if (is_entailed_by_ir(nc))
								continue;
							bool ok = false;
							for (const auto& rc: ref)
								if (LinearConstraintImpliedBySingle(
										nc, NormalizeLinearConstraint(rc)))
								{
									ok = true;
									break;
								}
							// Boolean tautology: `(P || Q)` implies `(P || (!P && Q))`.
							if (!ok && other_branch.size() == 1
							    && IsTautologicalLinearDisjunction({nc}, other_branch))
								ok = true;
							if (!ok)
								return false;
						}
						return true;
					};
					for (const auto& [ja, jb]: D)
					{
						if ((side_ok(da, ja, db) && side_ok(db, jb, da))
						    || (side_ok(da, jb, db) && side_ok(db, ja, da)))
						{
							matched = true;
							break;
						}
					}
					if (!matched && !st.state_disjs.empty())
					{
						// Check if `st.state_disjs` (derived directly from IR `Assume(Phi)`)
						// already proves BOTH arms contradictory with `J` (IR facts + negated
						// obligation, e.g. `requires a != i64.min || b != -1` vs `a == i64.min
						// && b == -1`).
						std::unordered_map<std::uint32_t, OptInterval> j_place_iv;
						for (const auto& [svid, b]: var_bind)
						{
							std::optional<std::uint32_t> pid;
							if (b.kind == KernelIrVarKind::Place)
								pid = CanonicalPlace(b.ir_id, st);
							else if (b.kind == KernelIrVarKind::Value)
							{
								if (auto ait = st.val_place_alias.find(b.ir_id);
								    ait != st.val_place_alias.end())
									pid = CanonicalPlace(ait->second, st);
							}
							if (!pid)
								continue;
							OptInterval iv = EvalPlaceIv(PlaceId::FromIndex(*pid), st);
							for (const KernelLinearConstraint& jc: J)
							{
								if (jc.terms.size() != 1 || jc.terms[0].first != svid)
									continue;
								const KernelInt128 c = jc.terms[0].second;
								if (c == 1)
								{
									bool contr = false;
									iv = IntersectOptIv(
										iv, OptInterval::Range(kI128Min, jc.rhs), contr);
								}
								else if (c == -1 && jc.rhs != kI128Min)
								{
									bool contr = false;
									iv = IntersectOptIv(
										iv, OptInterval::Range(-jc.rhs, kI128Max), contr);
								}
							}
							if (iv.known)
							{
								auto it = j_place_iv.find(*pid);
								if (it == j_place_iv.end())
									j_place_iv[*pid] = iv;
								else
								{
									bool contr = false;
									it->second = IntersectOptIv(it->second, iv, contr);
								}
							}
						}
						auto arm_contradicted =
							[&](const std::unordered_map<std::uint32_t, OptInterval>& arm_iv,
							    const std::vector<std::pair<std::uint32_t, KernelInt128>>& arm_excl)
							-> bool
						{
							for (const auto& [pid, aiv]: arm_iv)
							{
								if (!aiv.known)
									continue;
								const std::uint32_t cp = CanonicalPlace(pid, st);
								auto                it = j_place_iv.find(cp);
								if (it != j_place_iv.end() && it->second.known
								    && (aiv.hi < it->second.lo || it->second.hi < aiv.lo))
									return true;
							}
							for (const auto& [pid, c]: arm_excl)
							{
								const std::uint32_t cp = CanonicalPlace(pid, st);
								auto                it = j_place_iv.find(cp);
								if (it != j_place_iv.end() && it->second.known
								    && it->second.lo == c && it->second.hi == c)
									return true;
							}
							return false;
						};
						for (const auto& sd: st.state_disjs)
						{
							if (arm_contradicted(sd.place_iv_a, sd.excl_a)
							    && arm_contradicted(sd.place_iv_b, sd.excl_b))
							{
								matched = true;
								break;
							}
						}
					}
					if (!matched)
					{
						err = "Farkas witness uses disjunction #" + std::to_string(didx)
						    + " not justified by VerificationIR";
						return false;
					}
				}

				for (std::uint32_t cid: used_base)
				{
					if (cid >= w.farkas.base_constraints.size())
						continue;
					if (def_constraint_ids.count(cid) != 0)
						continue;
					KernelLinearConstraint nc;
					if (!subst_aux_constraint(w.farkas.base_constraints[cid], nc))
					{
						err = "Farkas witness arithmetic overflow substituting aux variable in "
						      "base constraint #"
						    + std::to_string(cid);
						return false;
					}
					if (nc.terms.empty())
					{
						if (nc.rhs < 0 && !(prop_val && *prop_val))
						{
							err = "Farkas witness uses forged constant contradiction";
							return false;
						}
						continue;
					}
					if (!is_entailed_by_ir(nc))
					{
						err = "Farkas witness base constraint #" + std::to_string(cid)
						    + " is not entailed by VerificationIR facts or negated obligation";
						return false;
					}
				}

				if (HasConcreteIrCounterexample(inst, kind, clause_index, st))
				{
					err = "Farkas witness refuted by concrete VerificationIR counterexample";
					return false;
				}
				return true;
			}

			bool VerifyRupProvenance(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const ProofWitness&            w,
				const IrState&                 st,
				std::string&                   err
			) const
			{
				if (st.contradictory)
					return true;
				if (!w.has_ir_bindings)
				{
					err = "RUP witness missing IR variable provenance bindings";
					return false;
				}
				const auto prop_val = EvalObligationProposition(inst, kind, clause_index, st);
				if (prop_val && *prop_val)
					return true;
				if (prop_val && !*prop_val)
				{
					err = "RUP witness cannot discharge an obligation that evaluates to constant "
					      "false in VerificationIR";
					return false;
				}
				for (const KernelRupClause& c: w.rup.initial_clauses)
				{
					if (c.lits.empty())
					{
						err = "RUP witness contains forged empty initial clause `{}`";
						return false;
					}
				}
				if (HasConcreteIrCounterexample(inst, kind, clause_index, st))
				{
					err = "RUP witness refuted by concrete VerificationIR counterexample";
					return false;
				}
				// Independently reconstruct the canonical propositional Tseitin CNF from
				// VerificationIR (`st.raw_assumptions` + negated IR obligation) using
				// `w.ir_bindings` and require EVERY initial clause in `w.rup` to belong to
				// that IR-derived CNF! Fail closed for unbound/arbitrary CNF clauses.
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[inst.first_operand + i]
					         : ValueId::Invalid();
				};
				ValueId goal_val = ValueId::Invalid();
				if (kind == VerificationObligationKind::Assert
				    || kind == VerificationObligationKind::EnsuresClause
				    || kind == VerificationObligationKind::LoopInvariant
				    || kind == VerificationObligationKind::StructInvariant
				    || kind == VerificationObligationKind::RefinementHolds)
				{
					goal_val = op(0);
				}
				if (!goal_val.IsValid() || goal_val.value >= m_fn.values.size())
				{
					err = "RUP witness initial clauses cannot be independently reconstructed from "
					      "this VerificationIR obligation";
					return false;
				}
				std::unordered_map<std::uint32_t, std::uint32_t> place_to_sat_var;
				std::unordered_map<std::uint32_t, std::uint32_t> val_to_sat_var;
				std::unordered_set<std::uint32_t>                used_sat_vars;
				std::uint32_t                                    max_bound_var = 0u;
				for (const KernelIrVarBinding& b: w.ir_bindings)
				{
					// Bound `b.var_id` well below `(UINT32_MAX >> 1) - 1` so `1u + b.var_id`
					// and `sat_var << 1u` can never overflow or alias reserved literal 0/1.
					if (b.var_id >= 0x3FFFFFFEu)
					{
						err = "RUP witness IR binding var_id out of safe range";
						return false;
					}
					const std::uint32_t sat_var = 1u + b.var_id;
					// Enforce strict injectivity: two distinct IR atoms may never map to the
					// same SAT variable (prevents collapsing independent booleans `a` and `d`
					// into contradictory units `p` and `!p`).
					if (!used_sat_vars.insert(sat_var).second)
					{
						err = "RUP witness IR bindings map multiple IR atoms to the same SAT "
						      "variable";
						return false;
					}
					if (b.kind == KernelIrVarKind::Place)
					{
						if (b.ir_id >= m_fn.places.size()
						    || !place_to_sat_var.emplace(b.ir_id, sat_var).second)
						{
							err = "RUP witness has invalid or duplicate Place IR binding";
							return false;
						}
					}
					else if (b.kind == KernelIrVarKind::Value)
					{
						if (b.ir_id >= m_fn.values.size()
						    || !val_to_sat_var.emplace(b.ir_id, sat_var).second)
						{
							err = "RUP witness has invalid or duplicate Value IR binding";
							return false;
						}
					}
					max_bound_var = std::max(max_bound_var, sat_var);
				}
				std::uint32_t                        next_var = max_bound_var + 1u;
				std::set<std::vector<std::uint32_t>> trusted_clauses;
				auto add_cl = [&](std::initializer_list<std::uint32_t> ls)
				{
					std::vector<std::uint32_t> v(ls);
					std::sort(v.begin(), v.end());
					v.erase(std::unique(v.begin(), v.end()), v.end());
					trusted_clauses.insert(std::move(v));
				};
				add_cl({0u});  // Unit literal var 0 = TRUE.
				std::unordered_map<std::uint32_t, std::uint32_t> val_lit_memo;
				auto encode_bool = [&](const auto& self, ValueId v, unsigned depth,
				                       std::uint32_t& out_lit) -> bool
				{
					if (depth > 32u || !v.IsValid() || v.value >= m_fn.values.size())
						return false;
					if (auto it = val_lit_memo.find(v.value); it != val_lit_memo.end())
					{
						out_lit = it->second;
						return true;
					}
					if (auto vit = val_to_sat_var.find(v.value); vit != val_to_sat_var.end())
					{
						out_lit               = vit->second << 1u;
						val_lit_memo[v.value] = out_lit;
						return true;
					}
					const InstructionId did = m_fn.values[v.value].definition;
					if (!did.IsValid() || did.value >= m_fn.instructions.size())
						return false;
					const VerificationInstruction& d = m_fn.instructions[did.value];
					auto dop = [&](std::uint32_t i) -> ValueId
					{
						return (i < d.operand_count && d.first_operand + i < m_fn.operands.size())
						         ? m_fn.operands[d.first_operand + i]
						         : ValueId::Invalid();
					};
					if (d.operation == VerificationOperation::BoolConstant)
					{
						out_lit               = (d.immediate != 0) ? 0u : 1u;
						val_lit_memo[v.value] = out_lit;
						return true;
					}
					if ((d.operation == VerificationOperation::Parameter
					     || d.operation == VerificationOperation::Load)
					    && d.place.IsValid())
					{
						// Only map a `Load`/`Parameter` value to a mutable `Place`'s SAT
						// variable when `st.val_place_alias` proves that the place still holds
						// this SSA value (never conflate historical loads across a store!).
						const auto ait = st.val_place_alias.find(v.value);
						if (ait == st.val_place_alias.end())
							return false;
						const std::uint32_t live_p = ait->second;
						const std::uint32_t cp     = CanonicalPlace(live_p, st);
						if (auto pit = place_to_sat_var.find(cp); pit != place_to_sat_var.end())
						{
							out_lit               = pit->second << 1u;
							val_lit_memo[v.value] = out_lit;
							return true;
						}
						if (auto pit = place_to_sat_var.find(live_p);
						    pit != place_to_sat_var.end())
						{
							out_lit               = pit->second << 1u;
							val_lit_memo[v.value] = out_lit;
							return true;
						}
						return false;
					}
					if (d.operation == VerificationOperation::LogicalNot)
					{
						std::uint32_t a = 0;
						if (!self(self, dop(0), depth + 1u, a))
							return false;
						out_lit               = a ^ 1u;
						val_lit_memo[v.value] = out_lit;
						return true;
					}
					if (d.operation == VerificationOperation::Declassify)
					{
						std::uint32_t a = 0;
						if (!self(self, dop(0), depth + 1u, a))
							return false;
						out_lit               = a;
						val_lit_memo[v.value] = out_lit;
						return true;
					}
					if (d.operation == VerificationOperation::Equal
					    || d.operation == VerificationOperation::NotEqual)
					{
						const ValueId lhs = dop(0);
						const ValueId rhs = dop(1);
						if (!lhs.IsValid() || lhs.value >= m_fn.values.size() || !rhs.IsValid()
						    || rhs.value >= m_fn.values.size())
							return false;
						const VerificationTypeId ltid = m_fn.values[lhs.value].type;
						if (!ltid.IsValid() || ltid.value >= m_module.types.size()
						    || m_module.types[ltid.value].kind != VerificationTypeKind::Bool)
							return false;
						std::uint32_t a = 0;
						std::uint32_t b = 0;
						if (!self(self, lhs, depth + 1u, a) || !self(self, rhs, depth + 1u, b))
							return false;
						if (next_var >= 0x7FFFFFFEu)
							return false;
						const std::uint32_t z = (next_var++) << 1u;
						if (d.operation == VerificationOperation::Equal)
						{
							add_cl({z ^ 1u, a ^ 1u, b});
							add_cl({z ^ 1u, a, b ^ 1u});
							add_cl({z, a, b});
							add_cl({z, a ^ 1u, b ^ 1u});
						}
						else
						{
							add_cl({z ^ 1u, a, b});
							add_cl({z ^ 1u, a ^ 1u, b ^ 1u});
							add_cl({z, a ^ 1u, b});
							add_cl({z, a, b ^ 1u});
						}
						out_lit               = z;
						val_lit_memo[v.value] = out_lit;
						return true;
					}
					return false;
				};
				std::uint32_t goal_lit = 0;
				if (!encode_bool(encode_bool, goal_val, 0u, goal_lit))
				{
					err = "RUP witness initial clauses cannot be independently grounded in "
					      "VerificationIR propositional structure";
					return false;
				}
				add_cl({goal_lit ^ 1u});
				for (const auto& [cv, wt]: st.raw_assumptions)
				{
					std::uint32_t alit = 0;
					if (encode_bool(encode_bool, ValueId::FromIndex(cv), 0u, alit))
						add_cl({wt ? alit : (alit ^ 1u)});
				}
				for (const KernelRupClause& cl: w.rup.initial_clauses)
				{
					std::vector<std::uint32_t> sorted = cl.lits;
					std::sort(sorted.begin(), sorted.end());
					sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
					if (trusted_clauses.find(sorted) == trusted_clauses.end())
					{
						err = "RUP witness contains initial clause not derived from "
						      "VerificationIR obligation CNF";
						return false;
					}
				}
				return true;
			}

		private:
			const VerificationModule&                                       m_module;
			const VerificationFunction&                                     m_fn;
			mutable std::vector<AtomKey>                                    m_atoms;
			mutable std::unordered_map<AtomKey, std::uint32_t, AtomKeyHash> m_atom_ids;
			std::unordered_map<std::uint32_t, IrState>                      m_pre_inst;
			std::unordered_set<std::uint32_t>                               m_unreachable_insts;

			std::uint32_t InternAtom(AtomKey k) const
			{
				if (auto it = m_atom_ids.find(k); it != m_atom_ids.end())
					return it->second;
				const std::uint32_t id = static_cast<std::uint32_t>(m_atoms.size());
				m_atoms.push_back(k);
				m_atom_ids.emplace(k, id);
				return id;
			}

			std::optional<std::uint32_t> FindAtom(AtomKey k) const
			{
				if (auto it = m_atom_ids.find(k); it != m_atom_ids.end())
					return it->second;
				return std::nullopt;
			}

			LinearForm ExtractLinearForm(
				ValueId        v,
				const IrState& st,
				bool           allow_intern,
				unsigned       depth = 0
			)
			{
				LinearForm lf;
				if (depth > 16 || !v.IsValid() || v.value >= m_fn.values.size())
					return lf;
				const InstructionId def_id = m_fn.values[v.value].definition;
				if (def_id.IsValid() && def_id.value < m_fn.instructions.size())
				{
					const VerificationInstruction& def = m_fn.instructions[def_id.value];
					auto op = [&](std::uint32_t i) -> ValueId
					{
						return (i < def.operand_count && def.first_operand + i < m_fn.operands.size())
						         ? m_fn.operands[def.first_operand + i]
						         : ValueId::Invalid();
					};
					switch (def.operation)
					{
						case VerificationOperation::IntegerConstant:
							lf.valid    = true;
							lf.constant = def.immediate_negative
							                ? -static_cast<KernelInt128>(def.immediate)
							                : static_cast<KernelInt128>(def.immediate);
							return lf;
						case VerificationOperation::BoolConstant:
							lf.valid    = true;
							lf.constant = def.immediate != 0 ? 1 : 0;
							return lf;
						case VerificationOperation::Declassify:
							return ExtractLinearForm(op(0), st, allow_intern, depth + 1);
						case VerificationOperation::Convert:
							if (!def.in_wrapping && def.type.IsValid()
							    && def.type.value < m_module.types.size()
							    && m_module.types[def.type.value].kind != VerificationTypeKind::Bool)
								return ExtractLinearForm(op(0), st, allow_intern, depth + 1);
							break;
						case VerificationOperation::Load:
						case VerificationOperation::Parameter:
							if (def.place.IsValid())
							{
								// Resolve a `Load`/`Parameter` value to its current aliased place
								// in `st.val_place_alias` (either `def.place` while unmodified, or
								// a surviving unmodified snapshot place after `InvalidatePlace`
								// re-pointed it). Unaliased pre-mutation snapshots stay `Value(v)`.
								const auto ait = st.val_place_alias.find(v.value);
								if (ait != st.val_place_alias.end())
								{
									const std::uint32_t cp = CanonicalPlace(ait->second, st);
									const AtomKey       ak{KernelIrVarKind::Place, cp};
									if (allow_intern)
									{
										lf.valid = true;
										lf.terms.emplace_back(InternAtom(ak), 1);
										return lf;
									}
									if (auto aid = FindAtom(ak))
									{
										lf.valid = true;
										lf.terms.emplace_back(*aid, 1);
										return lf;
									}
								}
							}
							break;
						case VerificationOperation::Length:
							{
								const ValueId seq = op(0);
								if (seq.IsValid() && seq.value < m_fn.values.size())
								{
									const VerificationTypeId stid = m_fn.values[seq.value].type;
									if (stid.IsValid() && stid.value < m_module.types.size()
									    && m_module.types[stid.value].kind
									           == VerificationTypeKind::Array)
									{
										lf.valid    = true;
										lf.constant = static_cast<KernelInt128>(
											m_module.types[stid.value].array_length);
										return lf;
									}
									if (auto ait = st.val_place_alias.find(seq.value);
									    ait != st.val_place_alias.end())
									{
										const std::uint32_t cp =
											CanonicalPlaceLen(ait->second, st);
										const AtomKey ak{KernelIrVarKind::PlaceLength, cp};
										if (allow_intern)
										{
											lf.valid = true;
											lf.terms.emplace_back(InternAtom(ak), 1);
											return lf;
										}
										if (auto aid = FindAtom(ak))
										{
											lf.valid = true;
											lf.terms.emplace_back(*aid, 1);
											return lf;
										}
									}
									const AtomKey ak{KernelIrVarKind::ValueLength, seq.value};
									if (allow_intern)
									{
										lf.valid = true;
										lf.terms.emplace_back(InternAtom(ak), 1);
										return lf;
									}
									if (auto aid = FindAtom(ak))
									{
										lf.valid = true;
										lf.terms.emplace_back(*aid, 1);
										return lf;
									}
								}
								break;
							}
						case VerificationOperation::CheckedNegate:
							{
								LinearForm a = ExtractLinearForm(op(0), st, allow_intern, depth + 1);
								if (a.valid)
								{
									KernelInt128 nc = 0;
									if (!CheckedNeg128(a.constant, nc))
										return lf;
									a.constant = nc;
									for (auto& [id, c]: a.terms)
									{
										KernelInt128 neg = 0;
										if (!CheckedNeg128(c, neg))
											return lf;
										c = neg;
									}
									return a;
								}
								break;
							}
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
							{
								LinearForm a = ExtractLinearForm(op(0), st, allow_intern, depth + 1);
								LinearForm b = ExtractLinearForm(op(1), st, allow_intern, depth + 1);
								if (a.valid && b.valid)
								{
									const bool is_sub =
										def.operation == VerificationOperation::CheckedSubtract;
									KernelInt128 csum = 0;
									if (is_sub ? !CheckedSub128(a.constant, b.constant, csum)
									           : !CheckedAdd128(a.constant, b.constant, csum))
										return lf;
									a.constant = csum;
									for (const auto& [id, c]: b.terms)
									{
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
											return lf;
										a.terms.emplace_back(id, sc);
									}
									return a;
								}
								break;
							}
						case VerificationOperation::CheckedMultiply:
							{
								LinearForm a = ExtractLinearForm(op(0), st, allow_intern, depth + 1);
								LinearForm b = ExtractLinearForm(op(1), st, allow_intern, depth + 1);
								if (a.valid && b.valid)
								{
									if (a.terms.empty())
										std::swap(a, b);
									if (b.terms.empty())
									{
										const KernelInt128 k  = b.constant;
										KernelInt128       nc = 0;
										if (!CheckedMul128(a.constant, k, nc))
											return lf;
										a.constant = nc;
										for (auto& [id, c]: a.terms)
										{
											KernelInt128 p = 0;
											if (!CheckedMul128(c, k, p))
												return lf;
											c = p;
										}
										return a;
									}
								}
								break;
							}
						default: break;
					}
				}
				const AtomKey ak{KernelIrVarKind::Value, v.value};
				if (allow_intern)
				{
					lf.valid = true;
					lf.terms.emplace_back(InternAtom(ak), 1);
					return lf;
				}
				if (auto aid = FindAtom(ak))
				{
					lf.valid = true;
					lf.terms.emplace_back(*aid, 1);
				}
				return lf;
			}

			LinearForm ExtractLinearFormConst(
				ValueId        v,
				const IrState& st,
				unsigned       depth = 0
			) const
			{
				return const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
					v, st, false, depth);
			}

			static bool MakeDiffLe(
				const LinearForm&       lhs,
				const LinearForm&       rhs,
				KernelInt128            extra_rhs,
				KernelLinearConstraint& out
			)
			{
				KernelInt128 r = 0;
				if (!CheckedAdd128(extra_rhs, rhs.constant, r)
				    || !CheckedSub128(r, lhs.constant, r))
					return false;
				out.terms = lhs.terms;
				for (const auto& [id, c]: rhs.terms)
				{
					KernelInt128 nc = 0;
					if (!CheckedNeg128(c, nc))
						return false;
					out.terms.emplace_back(id, nc);
				}
				out.rhs = r;
				out     = NormalizeLinearConstraint(out);
				return true;
			}

			void AddLinearFact(IrState& st, const KernelLinearConstraint& raw) const
			{
				const KernelLinearConstraint c = NormalizeLinearConstraint(raw);
				if (c.terms.empty())
				{
					if (c.rhs < 0)
						st.contradictory = true;
					return;
				}
				for (auto& existing: st.linear_facts)
					if (existing.terms == c.terms)
					{
						if (c.rhs < existing.rhs)
							existing.rhs = c.rhs;
						return;
					}
				if (st.linear_facts.size() >= 512)
					return;
				st.linear_facts.push_back(c);
			}

			void PropagateLinearBounds(IrState& st) const
			{
				auto get_atom_iv = [&](std::uint32_t aid) -> OptInterval
				{
					if (aid >= m_atoms.size())
						return OptInterval::Unknown();
					const AtomKey& ak = m_atoms[aid];
					switch (ak.kind)
					{
						case KernelIrVarKind::Value:
							return EvalValIv(ValueId::FromIndex(ak.id), st);
						case KernelIrVarKind::Place:
							return EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
						case KernelIrVarKind::ValueLength:
							return EvalLenIv(ValueId::FromIndex(ak.id), st);
						case KernelIrVarKind::PlaceLength:
							return EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
						default: return OptInterval::Unknown();
					}
				};
				auto tighten_atom_iv = [&](std::uint32_t aid, OptInterval iv)
				{
					if (aid >= m_atoms.size() || !iv.known)
						return;
					const AtomKey& ak = m_atoms[aid];
					switch (ak.kind)
					{
						case KernelIrVarKind::Value:
							{
								const OptInterval cur = EvalValIv(ValueId::FromIndex(ak.id), st);
								st.val_iv[ak.id]      = IntersectOptIv(cur, iv, st.contradictory);
								if (auto pit = st.val_place_alias.find(ak.id);
								    pit != st.val_place_alias.end())
								{
									const OptInterval pcur =
										EvalPlaceIv(PlaceId::FromIndex(pit->second), st);
									st.place_iv[pit->second] =
										IntersectOptIv(pcur, iv, st.contradictory);
								}
								break;
							}
						case KernelIrVarKind::Place:
							{
								const OptInterval cur =
									EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
								st.place_iv[ak.id] = IntersectOptIv(cur, iv, st.contradictory);
								break;
							}
						case KernelIrVarKind::ValueLength:
							{
								const OptInterval cur = EvalLenIv(ValueId::FromIndex(ak.id), st);
								st.val_len_iv[ak.id]  = IntersectOptIv(cur, iv, st.contradictory);
								break;
							}
						case KernelIrVarKind::PlaceLength:
							{
								const OptInterval cur =
									EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
								st.place_len_iv[ak.id] = IntersectOptIv(cur, iv, st.contradictory);
								break;
							}
						default: break;
					}
				};

				auto apply_linear_bound_constraint = [&](const KernelLinearConstraint& c)
				{
					if (c.terms.empty() || c.terms.size() > 4)
						return;
					for (std::size_t j = 0; j < c.terms.size() && !st.contradictory; ++j)
					{
						KernelInt128 other_min = 0;
						bool         ok        = true;
						for (std::size_t i = 0; i < c.terms.size(); ++i)
						{
							if (i == j)
								continue;
							const OptInterval iv = get_atom_iv(c.terms[i].first);
							if (!iv.known)
							{
								ok = false;
								break;
							}
							const KernelInt128 ep = c.terms[i].second > 0 ? iv.lo : iv.hi;
							KernelInt128       p  = 0;
							if (!CheckedMul128(c.terms[i].second, ep, p)
							    || !CheckedAdd128(other_min, p, other_min))
							{
								ok = false;
								break;
							}
						}
						if (!ok)
							continue;
						KernelInt128 bound = 0;
						if (!CheckedSub128(c.rhs, other_min, bound))
							continue;
						const KernelInt128 cj = c.terms[j].second;
						if (cj > 0)
						{
							KernelInt128 hi = 0;
							if (FloorDiv128(bound, cj, hi))
							{
								const OptInterval cur = get_atom_iv(c.terms[j].first);
								if (cur.known)
									tighten_atom_iv(
										c.terms[j].first,
										OptInterval::Range(cur.lo, std::min(cur.hi, hi)));
							}
						}
						else if (cj < 0 && cj != kI128Min && bound != kI128Min)
						{
							KernelInt128 lo = 0;
							if (CeilDiv128(-bound, -cj, lo))
							{
								const OptInterval cur = get_atom_iv(c.terms[j].first);
								if (cur.known)
									tighten_atom_iv(
										c.terms[j].first,
										OptInterval::Range(std::max(cur.lo, lo), cur.hi));
							}
						}
					}
				};

				for (int pass = 0; pass < 2 && !st.contradictory; ++pass)
				{
					for (const KernelLinearConstraint& c: st.linear_facts)
						apply_linear_bound_constraint(c);
				}
				// Fast sound 2-step Fourier-Motzkin pair elimination on compact linear-fact
				// sets (`<= 24` constraints): eliminates intermediate variables in chains such as
				// `selected <= k && selected <= n - k => 2*selected <= n` or scaled cursors
				// `3*dest_pos == 4*src_pos && src_pos < src.len && 4*src.len <= 3*dest.len`
				// without quadratic blowup on large functions!
				if (!st.contradictory && st.linear_facts.size() >= 2
				    && st.linear_facts.size() <= 24)
				{
					std::vector<KernelLinearConstraint> pool;
					pool.reserve(48);
					for (const auto& c: st.linear_facts)
						if (c.terms.size() >= 2 && c.terms.size() <= 3)
							pool.push_back(c);
					for (int fm_step = 0; fm_step < 2 && !st.contradictory; ++fm_step)
					{
						const std::size_t cur_n = pool.size();
						std::vector<KernelLinearConstraint> next_derived;
						for (std::size_t a = 0; a < cur_n && !st.contradictory; ++a)
						{
							const KernelLinearConstraint& c1 = pool[a];
							for (std::size_t b = a + 1; b < cur_n && !st.contradictory; ++b)
							{
								const KernelLinearConstraint& c2 = pool[b];
								for (const auto& [v1, k1]: c1.terms)
								{
									for (const auto& [v2, k2]: c2.terms)
									{
										if (v1 != v2 || (k1 > 0) == (k2 > 0) || k1 == 0 || k2 == 0)
											continue;
										if (k1 == kI128Min || k2 == kI128Min)
											continue;
										const KernelInt128 m1 = k2 < 0 ? -k2 : k2;
										const KernelInt128 m2 = k1 < 0 ? -k1 : k1;
										KernelInt128       r1 = 0;
										KernelInt128       r2 = 0;
										KernelInt128       rr = 0;
										if (!CheckedMul128(m1, c1.rhs, r1)
										    || !CheckedMul128(m2, c2.rhs, r2)
										    || !CheckedAdd128(r1, r2, rr))
											continue;
										KernelLinearConstraint comb;
										comb.rhs = rr;
										bool ok  = true;
										for (const auto& [vv, cc]: c1.terms)
										{
											KernelInt128 p = 0;
											if (!CheckedMul128(m1, cc, p))
											{
												ok = false;
												break;
											}
											comb.terms.emplace_back(vv, p);
										}
										for (const auto& [vv, cc]: c2.terms)
										{
											if (!ok)
												break;
											KernelInt128 p = 0;
											if (!CheckedMul128(m2, cc, p))
											{
												ok = false;
												break;
											}
											comb.terms.emplace_back(vv, p);
										}
										if (!ok)
											continue;
										comb = NormalizeLinearConstraint(comb);
										if (comb.terms.empty())
										{
											if (comb.rhs < 0)
												st.contradictory = true;
										}
										else if (comb.terms.size() <= 3)
										{
											apply_linear_bound_constraint(comb);
											if (fm_step == 0 && comb.terms.size() == 2
											    && pool.size() + next_derived.size() < 48)
											{
												bool dup = false;
												for (const auto& ex: pool)
													if (LinearConstraintEqual(ex, comb))
													{
														dup = true;
														break;
													}
												if (!dup)
													for (const auto& ex: next_derived)
														if (LinearConstraintEqual(ex, comb))
														{
															dup = true;
															break;
														}
												if (!dup)
													next_derived.push_back(std::move(comb));
											}
										}
									}
								}
							}
						}
						if (next_derived.empty())
							break;
						for (auto& nc: next_derived)
							pool.push_back(std::move(nc));
					}
				}
			}

			void TightenValAndAlias(ValueId v, OptInterval iv, IrState& st, unsigned depth = 0) const
			{
				if (depth > 8 || !v.IsValid() || v.value >= m_fn.values.size() || !iv.known)
					return;
				const OptInterval cur = EvalValIv(v, st);
				st.val_iv[v.value]    = IntersectOptIv(cur, iv, st.contradictory);
				if (auto pit = st.val_place_alias.find(v.value); pit != st.val_place_alias.end())
				{
					const OptInterval pcur = EvalPlaceIv(PlaceId::FromIndex(pit->second), st);
					st.place_iv[pit->second] = IntersectOptIv(pcur, iv, st.contradictory);
				}
				if (auto lit = st.val_len_of_val.find(v.value); lit != st.val_len_of_val.end())
				{
					const OptInterval lcur = EvalLenIv(ValueId::FromIndex(lit->second), st);
					st.val_len_iv[lit->second] = IntersectOptIv(lcur, iv, st.contradictory);
				}
				if (auto lpit = st.val_len_of_place.find(v.value);
				    lpit != st.val_len_of_place.end())
				{
					const OptInterval lpcur = EvalPlaceLenIv(PlaceId::FromIndex(lpit->second), st);
					st.place_len_iv[lpit->second] = IntersectOptIv(lpcur, iv, st.contradictory);
				}
				if (auto eit = st.val_elem_key.find(v.value); eit != st.val_elem_key.end())
				{
					const auto cit = st.const_elem_iv.find(eit->second);
					const OptInterval ecur =
						cit != st.const_elem_iv.end() ? cit->second : OptInterval::Unknown();
					st.const_elem_iv[eit->second] = IntersectOptIv(ecur, iv, st.contradictory);
				}
				// Value-preserving non-wrapping `Convert`, `Declassify`, and positive constant
				// `Divide(x, k)` inverse tightening (`x / k in [qlo, qhi]` for `x >= 0, k > 0`
				// => `x in [qlo * k, qhi * k + k - 1]`).
				const InstructionId did = m_fn.values[v.value].definition;
				if (did.IsValid() && did.value < m_fn.instructions.size())
				{
					const VerificationInstruction& def = m_fn.instructions[did.value];
					if (def.operand_count >= 1 && def.first_operand < m_fn.operands.size())
					{
						if (def.operation == VerificationOperation::Declassify
						    || (def.operation == VerificationOperation::Convert && !def.in_wrapping
						        && def.type.IsValid() && def.type.value < m_module.types.size()
						        && m_module.types[def.type.value].kind
						               != VerificationTypeKind::Bool))
						{
							TightenValAndAlias(
								m_fn.operands[def.first_operand], iv, st, depth + 1);
						}
						else if (def.operation == VerificationOperation::Divide
						         && def.operand_count >= 2
						         && def.first_operand + 1 < m_fn.operands.size())
						{
							const ValueId     num_v = m_fn.operands[def.first_operand];
							const OptInterval num_i = EvalValIv(num_v, st);
							const OptInterval den_i =
								EvalValIv(m_fn.operands[def.first_operand + 1], st);
							if (num_i.known && num_i.lo >= 0 && den_i.known
							    && den_i.lo == den_i.hi && den_i.lo > 0 && iv.lo >= 0)
							{
								const KernelInt128 k = den_i.lo;
								KernelInt128       xlo = 0;
								KernelInt128       xhi = 0;
								if (CheckedMul128(iv.lo, k, xlo) && CheckedMul128(iv.hi, k, xhi)
								    && CheckedAdd128(xhi, k - 1, xhi))
									TightenValAndAlias(
										num_v, OptInterval::Range(xlo, xhi), st, depth + 1);
							}
						}
					}
				}
			}

			void TightenFloatAndAlias(ValueId v, const IrFloatBounds& fb, IrState& st) const
			{
				if (!v.IsValid() || v.value >= m_fn.values.size())
					return;
				const IrFloatBounds cur = EvalFloat(v, st);
				st.val_float[v.value]   = IntersectFloatBounds(cur, fb, st.contradictory);
				if (auto pit = st.val_place_alias.find(v.value); pit != st.val_place_alias.end())
				{
					const IrFloatBounds pcur =
						st.place_float.count(pit->second) ? st.place_float[pit->second]
						                                  : IrFloatBounds{};
					st.place_float[pit->second] =
						IntersectFloatBounds(pcur, fb, st.contradictory);
				}
			}

			IrState JoinStates(
				const IrState& a,
				const IrState& b,
				bool           widen,
				bool           drop_relational = false
			) const
			{
				if (!a.reachable || a.contradictory)
					return b;
				if (!b.reachable || b.contradictory)
					return a;
				IrState out;
				out.reachable     = true;
				out.contradictory = false;
				out.has_unmodeled_assumption =
					a.has_unmodeled_assumption || b.has_unmodeled_assumption;

				auto join_iv_map = [&](const std::unordered_map<std::uint32_t, OptInterval>& ma,
				                       const std::unordered_map<std::uint32_t, OptInterval>& mb,
				                       std::unordered_map<std::uint32_t, OptInterval>&       mo)
				{
					for (const auto& [k, va]: ma)
					{
						auto it = mb.find(k);
						if (it == mb.end() || !va.known || !it->second.known)
							continue;
						if (widen && (it->second.lo < va.lo || it->second.hi > va.hi))
							continue;
						mo[k] = JoinOptIv(va, it->second);
					}
				};
				join_iv_map(a.val_iv, b.val_iv, out.val_iv);
				for (const auto& [k, va]: a.place_iv)
				{
					auto it = b.place_iv.find(k);
					if (it == b.place_iv.end() || !va.known || !it->second.known)
						continue;
					const OptInterval& vb = it->second;
					if (!widen || (vb.lo >= va.lo && vb.hi <= va.hi))
					{
						out.place_iv[k] = JoinOptIv(va, vb);
						continue;
					}
					if (!drop_relational && k < m_fn.places.size())
					{
						const OptInterval decl =
							KernelDeclaredInterval(m_module, m_fn.places[k].type);
						if (decl.known)
						{
							const KernelInt128 lo = vb.lo < va.lo ? decl.lo : va.lo;
							const KernelInt128 hi = vb.hi > va.hi ? decl.hi : va.hi;
							if (lo <= hi && (lo > decl.lo || hi < decl.hi))
								out.place_iv[k] = OptInterval::Range(lo, hi);
						}
					}
				}
				join_iv_map(a.val_len_iv, b.val_len_iv, out.val_len_iv);
				join_iv_map(a.place_len_iv, b.place_len_iv, out.place_len_iv);
				join_iv_map(a.region_elem_iv, b.region_elem_iv, out.region_elem_iv);

				auto join_f_map = [&](const std::unordered_map<std::uint32_t, IrFloatBounds>& ma,
				                      const std::unordered_map<std::uint32_t, IrFloatBounds>& mb,
				                      std::unordered_map<std::uint32_t, IrFloatBounds>&       mo)
				{
					for (const auto& [k, fa]: ma)
					{
						auto it = mb.find(k);
						if (it == mb.end())
							continue;
						if (widen
						    && ((fa.has_lo && (!it->second.has_lo || it->second.lo < fa.lo))
						        || (fa.has_hi && (!it->second.has_hi || it->second.hi > fa.hi))))
						{
							if (fa.finite && it->second.finite)
							{
								IrFloatBounds fin_only;
								fin_only.finite = true;
								mo[k]           = fin_only;
							}
							continue;
						}
						const IrFloatBounds jf = JoinFloatBounds(fa, it->second);
						if (jf.finite || jf.has_lo || jf.has_hi)
							mo[k] = jf;
					}
				};
				join_f_map(a.val_float, b.val_float, out.val_float);
				join_f_map(a.place_float, b.place_float, out.place_float);

				auto join_u32_map = [&](const std::unordered_map<std::uint32_t, std::uint32_t>& ma,
				                        const std::unordered_map<std::uint32_t, std::uint32_t>& mb,
				                        std::unordered_map<std::uint32_t, std::uint32_t>&       mo)
				{
					for (const auto& [k, va]: ma)
						if (auto it = mb.find(k); it != mb.end() && it->second == va)
							mo[k] = va;
				};
				join_u32_map(a.val_place_alias, b.val_place_alias, out.val_place_alias);
				join_u32_map(a.val_len_of_val, b.val_len_of_val, out.val_len_of_val);
				join_u32_map(a.val_len_of_place, b.val_len_of_place, out.val_len_of_place);
				join_u32_map(a.place_alias, b.place_alias, out.place_alias);
				join_u32_map(a.place_len_alias, b.place_len_alias, out.place_len_alias);
				join_u32_map(a.val_saved_place, b.val_saved_place, out.val_saved_place);

				if (drop_relational)
				{
					// Even under aggressive widening (`drop_relational`), exact-equal
					// intersection of `linear_facts` (`a ∩ b`) is strictly shrinking and
					// finite-height, while preserving immutable entry `requires` equalities
					// (e.g. `num_vars == vars.len`, `trail.len == vars.len`) across big loops.
					for (const auto& la: a.linear_facts)
						for (const auto& lb: b.linear_facts)
							if (LinearConstraintEqual(la, lb))
							{
								AddLinearFact(out, la);
								break;
							}
					return out;
				}

				auto canon_constraint_in = [&](const KernelLinearConstraint& c,
				                               const IrState&                st_ref,
				                               KernelLinearConstraint&       res) -> bool
				{
					res.rhs = c.rhs;
					res.terms.clear();
					bool changed = false;
					for (const auto& [aid, coeff]: c.terms)
					{
						std::uint32_t naid = aid;
						if (aid < m_atoms.size())
						{
							const AtomKey& ak = m_atoms[aid];
							if (ak.kind == KernelIrVarKind::Place)
							{
								const std::uint32_t cp = CanonicalPlace(ak.id, st_ref);
								if (cp != ak.id)
								{
									naid    = InternAtom(AtomKey{KernelIrVarKind::Place, cp});
									changed = true;
								}
							}
							else if (ak.kind == KernelIrVarKind::PlaceLength)
							{
								const std::uint32_t cp = CanonicalPlaceLen(ak.id, st_ref);
								if (cp != ak.id)
								{
									naid = InternAtom(AtomKey{KernelIrVarKind::PlaceLength, cp});
									changed = true;
								}
							}
						}
						res.terms.emplace_back(naid, coeff);
					}
					res = NormalizeLinearConstraint(res);
					return changed;
				};
				auto match_in_facts = [&](const KernelLinearConstraint& target,
				                          const IrState&                other,
				                          KernelInt128&                 out_rhs) -> bool
				{
					bool found = false;
					for (const auto& ob: other.linear_facts)
						if (ob.terms == target.terms)
						{
							if (!found || ob.rhs < out_rhs)
								out_rhs = ob.rhs;
							found = true;
						}
					if (found)
						return true;
					KernelLinearConstraint can;
					if (canon_constraint_in(target, other, can) && !can.terms.empty())
					{
						for (const auto& ob: other.linear_facts)
							if (ob.terms == can.terms)
							{
								if (!found || ob.rhs < out_rhs)
									out_rhs = ob.rhs;
								found = true;
							}
					}
					if (!found && !widen && !target.terms.empty() && target.terms.size() <= 2)
					{
						// Sound interval join for 1-sided relational bounds (e.g.
						// `emit_hcnt = 0; if (hcnt < hints.len) emit_hcnt = hcnt;` =>
						// `0 - hints.len <= 0` in branch A and `emit_hcnt - hints.len <= -1`
						// in branch B => `emit_hcnt - hints.len <= 0` at merge!).
						KernelInt128 hi = 0;
						bool         ok = true;
						for (const auto& [aid, c]: target.terms)
						{
							const OptInterval iv = EvalAtomIvConst(aid, other);
							if (!iv.known)
							{
								ok = false;
								break;
							}
							const KernelInt128 ep = c > 0 ? iv.hi : iv.lo;
							KernelInt128       p  = 0;
							if (!CheckedMul128(c, ep, p) || !CheckedAdd128(hi, p, hi))
							{
								ok = false;
								break;
							}
						}
						if (ok && hi <= 0)
						{
							out_rhs = hi;
							found   = true;
						}
					}
					if (!found && !widen && IsLinearConEntailedByIr(target, other))
					{
						out_rhs = target.rhs;
						found   = true;
					}
					return found;
				};
				for (const auto& la: a.linear_facts)
				{
					KernelInt128 min_b_rhs = 0;
					if (!match_in_facts(la, b, min_b_rhs))
						continue;
					if (widen && min_b_rhs > la.rhs)
						continue;
					KernelLinearConstraint joined = la;
					joined.rhs                    = std::max(la.rhs, min_b_rhs);
					AddLinearFact(out, joined);
				}
				if (!widen)
				{
					for (const auto& lb: b.linear_facts)
					{
						KernelInt128 min_a_rhs = 0;
						if (!match_in_facts(lb, a, min_a_rhs))
							continue;
						KernelLinearConstraint joined = lb;
						joined.rhs                    = std::max(lb.rhs, min_a_rhs);
						AddLinearFact(out, joined);
					}
					// Materialize diverging place aliases (`emit_hcnt = hcnt` in one branch
					// where `hcnt < hints.len`, `emit_hcnt = 0` in the other branch): in the
					// aliased branch `alias == root`, so substituting `root -> alias` in any
					// linear fact of that branch is sound, and joining with `other` preserves
					// the merged bound `alias - hints.len <= 0`!
					auto join_aliased_facts = [&](const IrState& src_st, const IrState& other_st)
					{
						for (const auto& [alias_p, _]: src_st.place_alias)
						{
							const std::uint32_t root_p = CanonicalPlace(alias_p, src_st);
							if (root_p == alias_p || CanonicalPlace(alias_p, other_st) == root_p)
								continue;
							const std::uint32_t root_aid =
								InternAtom(AtomKey{KernelIrVarKind::Place, root_p});
							const std::uint32_t alias_aid =
								InternAtom(AtomKey{KernelIrVarKind::Place, alias_p});
							for (const auto& lf: src_st.linear_facts)
							{
								bool has_root  = false;
								bool has_alias = false;
								for (const auto& [aid, _c]: lf.terms)
								{
									if (aid == root_aid)
										has_root = true;
									if (aid == alias_aid)
										has_alias = true;
								}
								if (!has_root || has_alias)
									continue;
								KernelLinearConstraint sub = lf;
								for (auto& [aid, _c]: sub.terms)
									if (aid == root_aid)
										aid = alias_aid;
								sub = NormalizeLinearConstraint(sub);
								KernelInt128 other_rhs = 0;
								if (!match_in_facts(sub, other_st, other_rhs))
									continue;
								sub.rhs = std::max(sub.rhs, other_rhs);
								AddLinearFact(out, sub);
							}
						}
					};
					join_aliased_facts(a, b);
					join_aliased_facts(b, a);
				}
				auto arm_eq = [](const std::vector<KernelLinearConstraint>& x,
				                 const std::vector<KernelLinearConstraint>& y) -> bool
				{
					if (x.size() != y.size())
						return false;
					for (std::size_t i = 0; i < x.size(); ++i)
						if (!LinearConstraintEqual(x[i], y[i]))
							return false;
					return true;
				};
				for (const auto& da: a.disj_facts)
					for (const auto& db: b.disj_facts)
						if ((arm_eq(da.first, db.first) && arm_eq(da.second, db.second))
						    || (arm_eq(da.first, db.second) && arm_eq(da.second, db.first)))
						{
							if (out.disj_facts.size() < 32)
								out.disj_facts.push_back(da);
							break;
						}
				for (const auto& ra: a.raw_assumptions)
					if (std::find(b.raw_assumptions.begin(), b.raw_assumptions.end(), ra)
					    != b.raw_assumptions.end())
						out.raw_assumptions.push_back(ra);
				if (!a.state_disjs.empty() && a.state_disjs.size() == b.state_disjs.size())
				{
					for (std::size_t i = 0; i < a.state_disjs.size(); ++i)
					{
						IrState::StateDisj sd;
						join_iv_map(
							a.state_disjs[i].place_iv_a, b.state_disjs[i].place_iv_a,
							sd.place_iv_a);
						join_iv_map(
							a.state_disjs[i].place_iv_b, b.state_disjs[i].place_iv_b,
							sd.place_iv_b);
						for (const auto& ex: a.state_disjs[i].excl_a)
							if (std::find(
									b.state_disjs[i].excl_a.begin(),
									b.state_disjs[i].excl_a.end(), ex)
							    != b.state_disjs[i].excl_a.end())
								sd.excl_a.push_back(ex);
						for (const auto& ex: a.state_disjs[i].excl_b)
							if (std::find(
									b.state_disjs[i].excl_b.begin(),
									b.state_disjs[i].excl_b.end(), ex)
							    != b.state_disjs[i].excl_b.end())
								sd.excl_b.push_back(ex);
						for (const auto& lc: a.state_disjs[i].lin_a)
							for (const auto& rc: b.state_disjs[i].lin_a)
								if (LinearConstraintEqual(lc, rc))
								{
									sd.lin_a.push_back(lc);
									break;
								}
						for (const auto& lc: a.state_disjs[i].lin_b)
							for (const auto& rc: b.state_disjs[i].lin_b)
								if (LinearConstraintEqual(lc, rc))
								{
									sd.lin_b.push_back(lc);
									break;
								}
						if ((!sd.place_iv_a.empty() || !sd.excl_a.empty() || !sd.lin_a.empty())
						    && (!sd.place_iv_b.empty() || !sd.excl_b.empty()
						        || !sd.lin_b.empty()))
							out.state_disjs.push_back(std::move(sd));
					}
				}
				for (const auto& [ek, eiv]: a.const_elem_iv)
				{
					auto it = b.const_elem_iv.find(ek);
					if (it == b.const_elem_iv.end() || !eiv.known || !it->second.known)
						continue;
					if (widen && (it->second.lo < eiv.lo || it->second.hi > eiv.hi))
						continue;
					out.const_elem_iv[ek] = JoinOptIv(eiv, it->second);
				}
				for (const auto& [vk, ek]: a.val_elem_key)
					if (auto it = b.val_elem_key.find(vk); it != b.val_elem_key.end() && it->second == ek)
						out.val_elem_key[vk] = ek;
				for (const auto& [p, mr]: a.place_mod)
				{
					auto it = b.place_mod.find(p);
					if (it == b.place_mod.end())
						continue;
					if (mr.first == it->second.first && mr.second == it->second.second)
						out.place_mod[p] = mr;
				}
				for (const auto& sr: a.scaled_div_rels)
					for (const auto& sr2: b.scaled_div_rels)
						if (sr.ret_aid == sr2.ret_aid && sr.arg_aid == sr2.arg_aid
						    && sr.bias == sr2.bias && sr.d == sr2.d && sr.m == sr2.m)
						{
							out.scaled_div_rels.push_back(sr);
							break;
						}
				return out;
			}

			void InvalidatePlace(PlaceId pid, IrState& st) const
			{
				if (!pid.IsValid())
					return;
				const OptInterval old_p_iv = EvalPlaceIv(pid, st);
				st.written_places_in_block.insert(pid.value);
				st.place_iv.erase(pid.value);
				st.place_len_iv.erase(pid.value);
				st.place_float.erase(pid.value);
				st.place_mod.erase(pid.value);
				for (auto it = st.const_elem_iv.begin(); it != st.const_elem_iv.end();)
				{
					const std::uint64_t k = it->first;
					const bool          matches_arr = (k >> 32) == pid.value;
					const bool          matches_sym_idx =
						((k & 0x80000000ULL) != 0ULL) && ((k & 0x7FFFFFFFULL) == pid.value);
					if (matches_arr || matches_sym_idx)
						it = st.const_elem_iv.erase(it);
					else
						++it;
				}
				for (auto it = st.val_elem_key.begin(); it != st.val_elem_key.end();)
				{
					const std::uint64_t k = it->second;
					const bool          matches_arr = (k >> 32) == pid.value;
					const bool          matches_sym_idx =
						((k & 0x80000000ULL) != 0ULL) && ((k & 0x7FFFFFFFULL) == pid.value);
					if (matches_arr || matches_sym_idx)
						it = st.val_elem_key.erase(it);
					else
						++it;
				}
				for (auto& sd: st.state_disjs)
				{
					sd.place_iv_a.erase(pid.value);
					sd.place_iv_b.erase(pid.value);
					auto drop_pid = [&](std::vector<std::pair<std::uint32_t, KernelInt128>>& v)
					{
						v.erase(
							std::remove_if(
								v.begin(), v.end(),
								[&](const auto& e) { return e.first == pid.value; }),
							v.end());
					};
					drop_pid(sd.excl_a);
					drop_pid(sd.excl_b);
				}
				// Re-root surviving alias children (`q -> pid`) onto a canonical surviving
				// representative `rep` BEFORE erasing `pid`, preserving `q1 == q2 == v_old`
				// and all linear/disjunctive facts about `pid`'s pre-mutation value!
				std::vector<std::uint32_t> alias_children;
				for (const auto& [q, r]: st.place_alias)
					if (r == pid.value && q != pid.value)
						alias_children.push_back(q);
				std::sort(alias_children.begin(), alias_children.end());
				const std::optional<std::uint32_t> alias_rep =
					!alias_children.empty() ? std::optional<std::uint32_t>(alias_children[0])
					                        : std::nullopt;

				std::vector<std::uint32_t> len_children;
				for (const auto& [q, r]: st.place_len_alias)
					if (r == pid.value && q != pid.value)
						len_children.push_back(q);
				std::sort(len_children.begin(), len_children.end());
				const std::optional<std::uint32_t> len_rep =
					!len_children.empty() ? std::optional<std::uint32_t>(len_children[0])
					                      : std::nullopt;

				// Collect immutable SSA values aliased to `pid`'s pre-mutation value (e.g.,
				// loop-header `decreases` snapshots `v_old = Load(scan)` before `scan = ...`):
				// if no surviving Place alias exists, re-root linear facts onto the earliest
				// surviving SSA value so `v_old < d_start <= scan_new` survives overwriting `scan`!
				std::vector<std::uint32_t> val_children;
				for (const auto& [v, r]: st.val_place_alias)
					if (r == pid.value)
						val_children.push_back(v);
				std::sort(val_children.begin(), val_children.end());
				const bool          has_val_rep = !alias_rep && !val_children.empty();
				const std::uint32_t val_rep_id  = has_val_rep ? val_children[0] : 0u;

				for (auto it = st.val_place_alias.begin(); it != st.val_place_alias.end();)
				{
					if (it->second == pid.value)
					{
						auto sit = st.val_saved_place.find(it->first);
						if (sit != st.val_saved_place.end() && sit->second != pid.value)
						{
							it->second = sit->second;
							++it;
						}
						else if (alias_rep)
						{
							it->second = *alias_rep;
							++it;
						}
						else
							it = st.val_place_alias.erase(it);
					}
					else
						++it;
				}
				for (auto it = st.val_saved_place.begin(); it != st.val_saved_place.end();)
					it = (it->second == pid.value) ? st.val_saved_place.erase(it) : std::next(it);
				for (auto it = st.val_len_of_place.begin(); it != st.val_len_of_place.end();)
					it = (it->second == pid.value) ? st.val_len_of_place.erase(it) : std::next(it);
				st.place_alias.erase(pid.value);
				for (auto it = st.place_alias.begin(); it != st.place_alias.end();)
					it = (it->second == pid.value) ? st.place_alias.erase(it) : std::next(it);
				if (alias_rep)
				{
					for (std::size_t ci = 1; ci < alias_children.size(); ++ci)
						st.place_alias[alias_children[ci]] = *alias_rep;
				}
				st.place_len_alias.erase(pid.value);
				for (auto it = st.place_len_alias.begin(); it != st.place_len_alias.end();)
					it = (it->second == pid.value) ? st.place_len_alias.erase(it) : std::next(it);
				if (len_rep)
				{
					for (std::size_t ci = 1; ci < len_children.size(); ++ci)
						st.place_len_alias[len_children[ci]] = *len_rep;
				}
				const auto p_aid  = FindAtom(AtomKey{KernelIrVarKind::Place, pid.value});
				const auto pl_aid = FindAtom(AtomKey{KernelIrVarKind::PlaceLength, pid.value});
				const std::optional<std::uint32_t> rep_aid =
					alias_rep
						? std::optional<std::uint32_t>(
							  InternAtom(AtomKey{KernelIrVarKind::Place, *alias_rep}))
						: std::nullopt;
				const std::optional<std::uint32_t> len_rep_aid =
					len_rep
						? std::optional<std::uint32_t>(
							  InternAtom(AtomKey{KernelIrVarKind::PlaceLength, *len_rep}))
						: std::nullopt;

				// Substitute `p_aid -> rep_aid` and `pl_aid -> len_rep_aid` when surviving
				// alias representatives exist, AND perform bounded 1-step Fourier-Motzkin
				// elimination on `p_aid` (`(+p + R1 <= c1) + (-p + R2 <= c2) => R1 + R2 <= c1 + c2`)
				// so transitive inequalities like `parent < idx < heap.len => parent < heap.len`
				// survive overwriting `idx`!
				std::vector<KernelLinearConstraint> derived_facts;
				if (p_aid || pl_aid)
				{
					auto subst_atom = [&](const KernelLinearConstraint& c,
					                      KernelLinearConstraint&       out) -> bool
					{
						bool touched = false;
						out.rhs      = c.rhs;
						out.terms.clear();
						for (const auto& [v, k]: c.terms)
						{
							if (k == 0)
								continue;
							if (p_aid && v == *p_aid)
							{
								if (!rep_aid)
									return false;
								out.terms.emplace_back(*rep_aid, k);
								touched = true;
							}
							else if (pl_aid && v == *pl_aid)
							{
								if (!len_rep_aid)
									return false;
								out.terms.emplace_back(*len_rep_aid, k);
								touched = true;
							}
							else
								out.terms.emplace_back(v, k);
						}
						if (!touched)
							return false;
						out = NormalizeLinearConstraint(out);
						return !out.terms.empty();
					};
					if (rep_aid || len_rep_aid)
					{
						for (const auto& lf: st.linear_facts)
						{
							KernelLinearConstraint sc;
							if (subst_atom(lf, sc) && derived_facts.size() < 32)
								derived_facts.push_back(std::move(sc));
						}
						for (auto& d: st.disj_facts)
						{
							for (auto& c: d.first)
							{
								KernelLinearConstraint sc;
								if (subst_atom(c, sc))
									c = std::move(sc);
							}
							for (auto& c: d.second)
							{
								KernelLinearConstraint sc;
								if (subst_atom(c, sc))
									c = std::move(sc);
							}
						}
					}
					else if (has_val_rep && p_aid)
					{
						// When no surviving Place alias exists, selectively re-root
						// 2-term `Place(pid)`-vs-`Value(v)` inequalities (e.g.
						// `Place(scan) < Value(d_start)` before `scan = call(...)`)
						// onto the earliest surviving SSA Value `val_rep_id` without
						// duplicating Place-vs-Place loop invariants into dead SSA atoms.
						const std::uint32_t val_rep_aid =
							InternAtom(AtomKey{KernelIrVarKind::Value, val_rep_id});
						std::size_t val_rerooted = 0;
						for (const auto& lf: st.linear_facts)
						{
							if (lf.terms.size() != 2 || derived_facts.size() >= 32
							    || val_rerooted >= 4)
								continue;
							int p_pos = -1;
							if (lf.terms[0].first == *p_aid)
								p_pos = 0;
							else if (lf.terms[1].first == *p_aid)
								p_pos = 1;
							if (p_pos < 0)
								continue;
							const std::uint32_t other_aid = lf.terms[1 - p_pos].first;
							if (other_aid >= m_atoms.size()
							    || m_atoms[other_aid].kind != KernelIrVarKind::Value
							    || other_aid == val_rep_aid)
								continue;
							KernelLinearConstraint sc = lf;
							sc.terms[p_pos].first     = val_rep_aid;
							sc                        = NormalizeLinearConstraint(sc);
							if (!sc.terms.empty())
							{
								derived_facts.push_back(std::move(sc));
								++val_rerooted;
							}
						}
					}
					if (p_aid)
					{
						std::vector<const KernelLinearConstraint*> pos_p;
						std::vector<const KernelLinearConstraint*> neg_p;
						for (const auto& lf: st.linear_facts)
						{
							if (lf.terms.size() > 3)
								continue;
							for (const auto& [v, k]: lf.terms)
							{
								if (v == *p_aid)
								{
									if (k == 1 && pos_p.size() < 12)
										pos_p.push_back(&lf);
									else if (k == -1 && neg_p.size() < 12)
										neg_p.push_back(&lf);
									break;
								}
							}
						}
						for (const KernelLinearConstraint* cp: pos_p)
						{
							for (const KernelLinearConstraint* cn: neg_p)
							{
								if (derived_facts.size() >= 48)
									break;
								KernelInt128 nrhs = 0;
								if (!CheckedAdd128(cp->rhs, cn->rhs, nrhs))
									continue;
								KernelLinearConstraint elim;
								elim.rhs = nrhs;
								for (const auto& [v, k]: cp->terms)
									if (v != *p_aid)
										elim.terms.emplace_back(v, k);
								for (const auto& [v, k]: cn->terms)
									if (v != *p_aid)
										elim.terms.emplace_back(v, k);
								elim = NormalizeLinearConstraint(elim);
								if (!elim.terms.empty() && elim.terms.size() <= 3)
									derived_facts.push_back(std::move(elim));
							}
						}
						// Sound 1-step FM against strictly-tighter pre-write interval bounds
						// (e.g. `chunk == zlen - zoff` + `chunk > 8192` before `chunk = 8192`
						// => `zoff - zlen <= -8193`). Only derive >=2-term relational facts so
						// 1-term interval projections never pollute `st.linear_facts`.
						if (old_p_iv.known && pid.value < m_fn.places.size())
						{
							const OptInterval decl_p =
								KernelDeclaredInterval(m_module, m_fn.places[pid.value].type);
							const bool tight_hi = !decl_p.known || old_p_iv.hi < decl_p.hi;
							const bool tight_lo = !decl_p.known || old_p_iv.lo > decl_p.lo;
							std::size_t iv_derived = 0;
							if (tight_hi)
							{
								for (const KernelLinearConstraint* cn: neg_p)
								{
									if (derived_facts.size() >= 48 || iv_derived >= 8)
										break;
									KernelInt128 nrhs = 0;
									if (!CheckedAdd128(old_p_iv.hi, cn->rhs, nrhs))
										continue;
									KernelLinearConstraint elim;
									elim.rhs = nrhs;
									for (const auto& [v, k]: cn->terms)
										if (v != *p_aid)
											elim.terms.emplace_back(v, k);
									elim = NormalizeLinearConstraint(elim);
									if (elim.terms.size() >= 2 && elim.terms.size() <= 3)
									{
										derived_facts.push_back(std::move(elim));
										++iv_derived;
									}
								}
							}
							KernelInt128 neg_lo = 0;
							if (tight_lo && CheckedNeg128(old_p_iv.lo, neg_lo))
							{
								for (const KernelLinearConstraint* cp: pos_p)
								{
									if (derived_facts.size() >= 48 || iv_derived >= 8)
										break;
									KernelInt128 nrhs = 0;
									if (!CheckedAdd128(cp->rhs, neg_lo, nrhs))
										continue;
									KernelLinearConstraint elim;
									elim.rhs = nrhs;
									for (const auto& [v, k]: cp->terms)
										if (v != *p_aid)
											elim.terms.emplace_back(v, k);
									elim = NormalizeLinearConstraint(elim);
									if (elim.terms.size() >= 2 && elim.terms.size() <= 3)
									{
										derived_facts.push_back(std::move(elim));
										++iv_derived;
									}
								}
							}
						}
					}
				}
				auto mentions = [&](const KernelLinearConstraint& c) -> bool
				{
					for (const auto& [v, coeff]: c.terms)
						if (coeff != 0 && ((p_aid && v == *p_aid) || (pl_aid && v == *pl_aid)))
							return true;
					return false;
				};
				st.linear_facts.erase(
					std::remove_if(st.linear_facts.begin(), st.linear_facts.end(), mentions),
					st.linear_facts.end());
				if (p_aid || pl_aid)
				{
					st.scaled_div_rels.erase(
						std::remove_if(
							st.scaled_div_rels.begin(),
							st.scaled_div_rels.end(),
							[&](const IrState::ScaledDivRel& sr)
							{
								return (p_aid && (sr.ret_aid == *p_aid || sr.arg_aid == *p_aid))
								    || (pl_aid
								        && (sr.ret_aid == *pl_aid || sr.arg_aid == *pl_aid));
							}),
						st.scaled_div_rels.end());
				}
				for (auto& sd: st.state_disjs)
				{
					sd.lin_a.erase(
						std::remove_if(sd.lin_a.begin(), sd.lin_a.end(), mentions),
						sd.lin_a.end());
					sd.lin_b.erase(
						std::remove_if(sd.lin_b.begin(), sd.lin_b.end(), mentions),
						sd.lin_b.end());
				}
				st.disj_facts.erase(
					std::remove_if(
						st.disj_facts.begin(),
						st.disj_facts.end(),
						[&](const auto& d)
						{
							for (const auto& c: d.first)
								if (mentions(c))
									return true;
							for (const auto& c: d.second)
								if (mentions(c))
									return true;
							return false;
						}),
					st.disj_facts.end());
				for (const auto& df: derived_facts)
					AddLinearFact(st, df);
				if (alias_rep && rep_aid)
				{
					for (std::size_t ci = 1; ci < alias_children.size(); ++ci)
					{
						const std::uint32_t q_aid =
							InternAtom(AtomKey{KernelIrVarKind::Place, alias_children[ci]});
						AddLinearFact(
							st, KernelLinearConstraint{{{q_aid, 1}, {*rep_aid, -1}}, 0});
						AddLinearFact(
							st, KernelLinearConstraint{{{*rep_aid, 1}, {q_aid, -1}}, 0});
					}
				}
				if (len_rep && len_rep_aid)
				{
					for (std::size_t ci = 1; ci < len_children.size(); ++ci)
					{
						const std::uint32_t q_laid =
							InternAtom(AtomKey{KernelIrVarKind::PlaceLength, len_children[ci]});
						AddLinearFact(
							st, KernelLinearConstraint{{{q_laid, 1}, {*len_rep_aid, -1}}, 0});
						AddLinearFact(
							st, KernelLinearConstraint{{{*len_rep_aid, 1}, {q_laid, -1}}, 0});
					}
				}
			}

			void InvalidateRegion(RegionId rid, IrState& st) const
			{
				if (!rid.IsValid())
					return;
				st.mem_written_in_block = true;
				std::unordered_set<std::uint32_t> affected;
				std::vector<std::uint32_t>        work;
				affected.insert(rid.value);
				work.push_back(rid.value);
				bool touches_unknown = false;
				while (!work.empty())
				{
					const std::uint32_t cur = work.back();
					work.pop_back();
					if (cur < m_fn.regions.size()
					    && m_fn.regions[cur].kind == VerificationRegionKind::Unknown)
						touches_unknown = true;
					for (const auto& [a, b]: m_fn.region_alias_edges)
					{
						if (a.value == cur && affected.insert(b.value).second)
							work.push_back(b.value);
						if (b.value == cur && affected.insert(a.value).second)
							work.push_back(a.value);
					}
				}
				if (touches_unknown)
				{
					InvalidateUnknownWrite(st);
					return;
				}
				for (std::uint32_t r: affected)
					st.region_elem_iv.erase(r);
				st.const_elem_iv.clear();
				st.val_elem_key.clear();
				// Element writes to a region (`WriteRegion`) can only mutate address-taken
				// places in the region, NOT the fat-pointer `.len` of a slice parameter/local.
				for (PlaceId ap: m_fn.address_taken_places)
					if (ap.IsValid() && ap.value < m_fn.places.size()
					    && m_fn.places[ap.value].region.IsValid()
					    && affected.count(m_fn.places[ap.value].region.value) != 0)
						InvalidatePlace(ap, st);
			}

			void InvalidateUnknownWrite(IrState& st) const
			{
				st.mem_written_in_block = true;
				for (PlaceId ap: m_fn.address_taken_places)
					if (ap.IsValid() && ap.value < m_fn.places.size())
						InvalidatePlace(ap, st);
				for (std::uint32_t ri = 0; ri < m_fn.regions.size(); ++ri)
				{
					const VerificationRegion& r = m_fn.regions[ri];
					if (r.kind == VerificationRegionKind::Global && r.has_const_element_range)
						continue;
					st.region_elem_iv.erase(ri);
				}
				st.const_elem_iv.clear();
				st.val_elem_key.clear();
			}

			void EliminateStateDisjs(
				IrState&                                                     st,
				std::optional<std::pair<std::uint32_t, KernelInt128>> excl_pc = std::nullopt
			) const
			{
				if (st.state_disjs.empty() || st.contradictory)
					return;
				auto arm_consistent =
					[&](const std::unordered_map<std::uint32_t, OptInterval>&      arm,
					    const std::vector<std::pair<std::uint32_t, KernelInt128>>& arm_excl) -> bool
				{
					for (const auto& [pid, aiv]: arm)
					{
						if (!aiv.known || (pid & 0x80000000u) != 0u)
							continue;
						if (excl_pc && excl_pc->first == pid && aiv.lo == excl_pc->second
						    && aiv.hi == excl_pc->second)
							return false;
						const OptInterval cur = EvalPlaceIv(PlaceId::FromIndex(pid), st);
						if (cur.known && (cur.hi < aiv.lo || aiv.hi < cur.lo))
							return false;
					}
					for (const auto& [pid, c]: arm_excl)
					{
						const OptInterval cur = EvalPlaceIv(PlaceId::FromIndex(pid), st);
						if (cur.known && cur.lo == c && cur.hi == c)
							return false;
					}
					return true;
				};
				auto apply_arm = [&](const std::unordered_map<std::uint32_t, OptInterval>& arm,
				                     const std::vector<KernelLinearConstraint>&            arm_lin)
				{
					for (const auto& [pid, aiv]: arm)
					{
						if (!aiv.known || (pid & 0x80000000u) != 0u)
							continue;
						const OptInterval cur = EvalPlaceIv(PlaceId::FromIndex(pid), st);
						st.place_iv[pid]      = IntersectOptIv(cur, aiv, st.contradictory);
					}
					for (const auto& c: arm_lin)
						AddLinearFact(st, c);
					if (!arm_lin.empty() && !st.contradictory)
						PropagateLinearBounds(st);
				};
				std::vector<IrState::StateDisj> remaining;
				for (auto& sd: st.state_disjs)
				{
					const bool ok_a = arm_consistent(sd.place_iv_a, sd.excl_a);
					const bool ok_b = arm_consistent(sd.place_iv_b, sd.excl_b);
					if (!ok_a && !ok_b)
					{
						st.contradictory = true;
						break;
					}
					if (!ok_a)
						apply_arm(sd.place_iv_b, sd.lin_b);
					else if (!ok_b)
						apply_arm(sd.place_iv_a, sd.lin_a);
					else
						remaining.push_back(std::move(sd));
				}
				st.state_disjs = std::move(remaining);
			}

			void RefineCond(
				ValueId                                                  cond,
				bool                                                     want_true,
				IrState&                                                 st,
				const std::unordered_map<std::uint32_t,
				                         std::vector<std::pair<std::uint32_t, IrState>>>*
				                                                         pred_states,
				unsigned                                                 depth = 0
			)
			{
				if (depth > 64 || st.contradictory || !cond.IsValid()
				    || cond.value >= m_fn.values.size())
					return;
				if (depth == 0 && st.raw_assumptions.size() < 64)
					st.raw_assumptions.emplace_back(cond.value, want_true);

				TightenValAndAlias(cond, OptInterval::Exact(want_true ? 1 : 0), st);
				if (st.contradictory)
					return;
				EliminateStateDisjs(st);
				if (st.contradictory)
					return;

				const InstructionId def_id = m_fn.values[cond.value].definition;
				if (!def_id.IsValid() || def_id.value >= m_fn.instructions.size())
				{
					st.has_unmodeled_assumption = true;
					return;
				}
				const VerificationInstruction& def = m_fn.instructions[def_id.value];
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};

				switch (def.operation)
				{
					case VerificationOperation::BoolConstant:
						if ((def.immediate != 0) != want_true)
							st.contradictory = true;
						return;
					case VerificationOperation::LogicalNot:
						RefineCond(op(0), !want_true, st, pred_states, depth + 1);
						return;
					case VerificationOperation::Phi:
						{
							std::uint32_t surviving_pred = 0;
							ValueId       surviving_val  = ValueId::Invalid();
							std::size_t   surviving_cnt  = 0;
							for (std::uint32_t k = 0; k < def.phi_input_count; ++k)
							{
								const std::uint32_t idx = def.first_phi_input + k;
								if (idx >= m_fn.phi_inputs.size())
									continue;
								const VerificationPhiInput& pi = m_fn.phi_inputs[idx];
								bool is_excluded = false;
								if (pi.value.IsValid() && pi.value.value < m_fn.values.size())
								{
									const InstructionId iv_def = m_fn.values[pi.value.value].definition;
									if (iv_def.IsValid() && iv_def.value < m_fn.instructions.size())
									{
										const VerificationInstruction& iv_i =
											m_fn.instructions[iv_def.value];
										if (iv_i.operation == VerificationOperation::BoolConstant
										    && (iv_i.immediate != 0) != want_true)
											is_excluded = true;
									}
								}
								if (!is_excluded)
								{
									++surviving_cnt;
									surviving_pred = pi.predecessor.value;
									surviving_val  = pi.value;
								}
							}
							if (surviving_cnt == 0)
							{
								st.contradictory = true;
								return;
							}
							if (surviving_cnt == 1)
							{
								// Only import predecessor facts when the Phi lives in the
								// current block with no intervening memory/region writes, and
								// invalidate every place written in the block before merging so
								// stale pre-write place facts can never fabricate a contradiction.
								if (pred_states && def.block.IsValid()
								    && def.block.value == st.cur_block && !st.mem_written_in_block)
								{
									if (auto bit = pred_states->find(def.block.value);
									    bit != pred_states->end())
									{
										for (const auto& [p_bid, p_st]: bit->second)
											if (p_bid == surviving_pred && p_st.reachable)
											{
												IrState ps = p_st;
												for (std::uint32_t wp: st.written_places_in_block)
													InvalidatePlace(PlaceId::FromIndex(wp), ps);
												IntersectStateWithPred(st, ps);
												break;
											}
									}
								}
								RefineCond(surviving_val, want_true, st, pred_states, depth + 1);
								return;
							}
							if (surviving_cnt == 2 && pred_states && def.block.IsValid()
							    && st.state_disjs.size() < 4)
							{
								std::vector<std::pair<std::uint32_t, ValueId>> arms;
								for (std::uint32_t k = 0; k < def.phi_input_count; ++k)
								{
									const std::uint32_t idx = def.first_phi_input + k;
									if (idx >= m_fn.phi_inputs.size())
										continue;
									const VerificationPhiInput& pi = m_fn.phi_inputs[idx];
									arms.emplace_back(pi.predecessor.value, pi.value);
								}
								if (arms.size() == 2 && def.block.IsValid()
								    && def.block.value == st.cur_block && !st.mem_written_in_block)
								{
									if (auto bit = pred_states->find(def.block.value);
									    bit != pred_states->end())
									{
										IrState sa;
										IrState sb;
										bool    got_a = false;
										bool    got_b = false;
										for (const auto& [p_bid, p_st]: bit->second)
										{
											if (p_bid == arms[0].first && p_st.reachable)
											{
												sa    = p_st;
												got_a = true;
											}
											else if (p_bid == arms[1].first && p_st.reachable)
											{
												sb    = p_st;
												got_b = true;
											}
										}
										if (got_a && got_b)
										{
											sa.state_disjs.clear();
											sb.state_disjs.clear();
											sa.cur_block = def.block.value;
											sb.cur_block = def.block.value;
											RefineCond(arms[0].second, want_true, sa, pred_states,
											           depth + 1);
											RefineCond(arms[1].second, want_true, sb, pred_states,
											           depth + 1);
											// Invalidate any place written between the Phi at block
											// entry and the branch/assume so obsolete place facts
											// from predecessor arms are never reimported!
											for (std::uint32_t wp: st.written_places_in_block)
											{
												InvalidatePlace(PlaceId::FromIndex(wp), sa);
												InvalidatePlace(PlaceId::FromIndex(wp), sb);
											}
											if (sa.contradictory && sb.contradictory)
											{
												st.contradictory = true;
												return;
											}
											if (sa.contradictory)
											{
												IntersectStateWithPred(st, sb);
												return;
											}
											if (sb.contradictory)
											{
												IntersectStateWithPred(st, sa);
												return;
											}
											IrState::StateDisj sd;
											auto extract_excls =
												[&](const IrState& arm_st,
												    std::vector<std::pair<std::uint32_t,
												                          KernelInt128>>& dst)
											{
												for (const auto& [da, db]: arm_st.disj_facts)
												{
													if (da.size() != 1 || db.size() != 1)
														continue;
													const auto ca = NormalizeLinearConstraint(da[0]);
													const auto cb = NormalizeLinearConstraint(db[0]);
													if (ca.terms.size() != 1 || cb.terms.size() != 1
													    || ca.terms[0].first != cb.terms[0].first)
														continue;
													const std::uint32_t aid = ca.terms[0].first;
													if (aid >= m_atoms.size()
													    || m_atoms[aid].kind != KernelIrVarKind::Place)
														continue;
													KernelInt128 lo_excl = 0;
													KernelInt128 hi_excl = 0;
													if (ca.terms[0].second == 1
													    && cb.terms[0].second == -1
													    && cb.rhs != kI128Min)
													{
														lo_excl = ca.rhs;
														hi_excl = -cb.rhs;
													}
													else if (ca.terms[0].second == -1
													         && cb.terms[0].second == 1
													         && ca.rhs != kI128Min)
													{
														lo_excl = cb.rhs;
														hi_excl = -ca.rhs;
													}
													else
														continue;
													KernelInt128 cval = 0;
													KernelInt128 cchk = 0;
													if (CheckedAdd128(lo_excl, 1, cval)
													    && CheckedAdd128(cval, 1, cchk)
													    && cchk == hi_excl && dst.size() < 16)
														dst.emplace_back(m_atoms[aid].id, cval);
												}
											};
											extract_excls(sa, sd.excl_a);
											extract_excls(sb, sd.excl_b);
											auto collect_new_lin =
												[&](const IrState&                     arm_st,
												    std::vector<KernelLinearConstraint>& dst)
											{
												for (const auto& lc: arm_st.linear_facts)
												{
													bool in_st = false;
													for (const auto& sc: st.linear_facts)
														if (LinearConstraintEqual(lc, sc))
														{
															in_st = true;
															break;
														}
													if (!in_st && dst.size() < 8)
														dst.push_back(lc);
												}
											};
											collect_new_lin(sa, sd.lin_a);
											collect_new_lin(sb, sd.lin_b);
											// Record linear disjunction `(arm_a) || (arm_b)` in
											// `st.disj_facts` (e.g. `requires !has_prev || prev.len == cur.len`)
											// so downstream Farkas witnesses calling callees with the same
											// disjunctive precondition verify directly against IR!
											if (st.disj_facts.size() < 32)
											{
												auto build_disj_arm =
													[&](const IrState&                     arm_st,
													    const std::vector<KernelLinearConstraint>&
													                                       new_lin)
													-> std::vector<KernelLinearConstraint>
												{
													std::vector<KernelLinearConstraint> arm = new_lin;
													for (const auto& [pid, aiv]: arm_st.place_iv)
													{
														if (!aiv.known || (pid & 0x80000000u) != 0u
														    || arm.size() >= 8)
															continue;
														const OptInterval cur = EvalPlaceIv(
															PlaceId::FromIndex(pid), st);
														if (!cur.known)
															continue;
														const std::uint32_t aid = InternAtom(
															AtomKey{KernelIrVarKind::Place, pid});
														if (aiv.hi < cur.hi && arm.size() < 8)
															arm.push_back(NormalizeLinearConstraint(
																KernelLinearConstraint{
																	{{aid, 1}}, aiv.hi}));
														KernelInt128 neg_lo = 0;
														if (aiv.lo > cur.lo
														    && CheckedNeg128(aiv.lo, neg_lo)
														    && arm.size() < 8)
															arm.push_back(NormalizeLinearConstraint(
																KernelLinearConstraint{
																	{{aid, -1}}, neg_lo}));
													}
													return arm;
												};
												auto da_lin = build_disj_arm(sa, sd.lin_a);
												auto db_lin = build_disj_arm(sb, sd.lin_b);
												if (!da_lin.empty() && !db_lin.empty())
													st.disj_facts.emplace_back(
														std::move(da_lin), std::move(db_lin));
											}
											sd.place_iv_a = std::move(sa.place_iv);
											sd.place_iv_b = std::move(sb.place_iv);
											// Tightly intersect `st.place_iv` with the hull `sa U sb`.
											for (const auto& [pid, aiv]: sd.place_iv_a)
											{
												auto bit2 = sd.place_iv_b.find(pid);
												if (bit2 != sd.place_iv_b.end() && aiv.known
												    && bit2->second.known)
												{
													const OptInterval cur =
														EvalPlaceIv(PlaceId::FromIndex(pid), st);
													st.place_iv[pid] = IntersectOptIv(
														cur,
														JoinOptIv(aiv, bit2->second),
														st.contradictory);
												}
											}
											st.state_disjs.push_back(std::move(sd));
										}
									}
								}
							}
							st.has_unmodeled_assumption = true;
							return;
						}
					case VerificationOperation::FloatingIsFinite:
						if (want_true)
						{
							IrFloatBounds fb;
							fb.finite = true;
							TightenFloatAndAlias(op(0), fb, st);
							// Re-evaluate previously unrefinable negated float comparisons
							// (e.g. `if (x < 0.0 || x > 255.0 || !finite(x)) return 0;`) now
							// that `finite(x)` is established!
							const auto saved = st.raw_assumptions;
							for (const auto& [rv_id, rwant]: saved)
							{
								if (rv_id == cond.value || rv_id >= m_fn.values.size())
									continue;
								const InstructionId rd = m_fn.values[rv_id].definition;
								if (!rd.IsValid() || rd.value >= m_fn.instructions.size())
									continue;
								const VerificationOperation rop = m_fn.instructions[rd.value].operation;
								if (rop == VerificationOperation::FloatingLess
								    || rop == VerificationOperation::FloatingLessEqual
								    || rop == VerificationOperation::FloatingGreater
								    || rop == VerificationOperation::FloatingGreaterEqual
								    || rop == VerificationOperation::FloatingEqual)
									RefineCond(
										ValueId::FromIndex(rv_id), rwant, st, pred_states, depth + 1);
							}
						}
						else
							st.has_unmodeled_assumption = true;
						return;
					case VerificationOperation::FloatingLess:
					case VerificationOperation::FloatingLessEqual:
					case VerificationOperation::FloatingGreater:
					case VerificationOperation::FloatingGreaterEqual:
					case VerificationOperation::FloatingEqual:
						{
							const ValueId       lv = op(0);
							const ValueId       rv = op(1);
							const IrFloatBounds lf = EvalFloat(lv, st);
							const IrFloatBounds rf = EvalFloat(rv, st);
							std::uint32_t       bw = 64u;
							if (lv.IsValid() && lv.value < m_fn.values.size())
							{
								const VerificationTypeId ltid = m_fn.values[lv.value].type;
								if (ltid.IsValid() && ltid.value < m_module.types.size()
								    && m_module.types[ltid.value].bit_width > 0)
									bw = m_module.types[ltid.value].bit_width;
							}
							VerificationOperation eff = def.operation;
							bool                  can_refine = want_true;
							if (!want_true && lf.finite && rf.finite)
							{
								// Over provably finite IEEE-754 floats (no NaN), negated
								// ordered comparisons flip cleanly!
								can_refine = true;
								if (eff == VerificationOperation::FloatingLess)
									eff = VerificationOperation::FloatingGreaterEqual;
								else if (eff == VerificationOperation::FloatingLessEqual)
									eff = VerificationOperation::FloatingGreater;
								else if (eff == VerificationOperation::FloatingGreater)
									eff = VerificationOperation::FloatingLessEqual;
								else if (eff == VerificationOperation::FloatingGreaterEqual)
									eff = VerificationOperation::FloatingLess;
								else
									can_refine = false;
							}
							if (can_refine)
							{
								if (eff == VerificationOperation::FloatingLess
								    || eff == VerificationOperation::FloatingLessEqual)
								{
									const bool strict = (eff == VerificationOperation::FloatingLess);
									if (rf.has_hi && std::isfinite(rf.hi))
									{
										IrFloatBounds b;
										b.has_hi = true;
										b.hi = strict ? KernelStepFloatDown(rf.hi, bw) : rf.hi;
										TightenFloatAndAlias(lv, b, st);
									}
									if (lf.has_lo && std::isfinite(lf.lo))
									{
										IrFloatBounds b;
										b.has_lo = true;
										b.lo = strict ? KernelStepFloatUp(lf.lo, bw) : lf.lo;
										TightenFloatAndAlias(rv, b, st);
									}
								}
								else if (eff == VerificationOperation::FloatingGreater
								         || eff == VerificationOperation::FloatingGreaterEqual)
								{
									const bool strict =
										(eff == VerificationOperation::FloatingGreater);
									if (rf.has_lo && std::isfinite(rf.lo))
									{
										IrFloatBounds b;
										b.has_lo = true;
										b.lo = strict ? KernelStepFloatUp(rf.lo, bw) : rf.lo;
										TightenFloatAndAlias(lv, b, st);
									}
									if (lf.has_hi && std::isfinite(lf.hi))
									{
										IrFloatBounds b;
										b.has_hi = true;
										b.hi = strict ? KernelStepFloatDown(lf.hi, bw) : lf.hi;
										TightenFloatAndAlias(rv, b, st);
									}
								}
								else if (eff == VerificationOperation::FloatingEqual)
								{
									if (rf.finite && rf.has_lo && rf.has_hi)
										TightenFloatAndAlias(lv, rf, st);
									if (lf.finite && lf.has_lo && lf.has_hi)
										TightenFloatAndAlias(rv, lf, st);
								}
							}
							else
							{
								// Record unrefinable float comparison at ANY depth so a later
								// `finite(x)` in the same `||`/`&&` chain can replay it!
								if (st.raw_assumptions.size() < 64
								    && std::find(
										   st.raw_assumptions.begin(),
										   st.raw_assumptions.end(),
										   std::pair<std::uint32_t, bool>{cond.value, want_true})
								           == st.raw_assumptions.end())
									st.raw_assumptions.emplace_back(cond.value, want_true);
								st.has_unmodeled_assumption = true;
							}
							return;
						}
					case VerificationOperation::Equal:
					case VerificationOperation::NotEqual:
					case VerificationOperation::Less:
					case VerificationOperation::LessEqual:
					case VerificationOperation::Greater:
					case VerificationOperation::GreaterEqual:
						{
							VerificationOperation eff = def.operation;
							if (!want_true)
							{
								switch (eff)
								{
									case VerificationOperation::Equal:
										eff = VerificationOperation::NotEqual;
										break;
									case VerificationOperation::NotEqual:
										eff = VerificationOperation::Equal;
										break;
									case VerificationOperation::Less:
										eff = VerificationOperation::GreaterEqual;
										break;
									case VerificationOperation::LessEqual:
										eff = VerificationOperation::Greater;
										break;
									case VerificationOperation::Greater:
										eff = VerificationOperation::LessEqual;
										break;
									case VerificationOperation::GreaterEqual:
										eff = VerificationOperation::Less;
										break;
									default: break;
								}
							}
							const ValueId     lv = op(0);
							const ValueId     rv = op(1);
							const OptInterval li = EvalValIv(lv, st);
							const OptInterval ri = EvalValIv(rv, st);
							if (li.known && ri.known)
							{
								switch (eff)
								{
									case VerificationOperation::Equal:
										TightenValAndAlias(lv, ri, st);
										TightenValAndAlias(rv, li, st);
										break;
									case VerificationOperation::NotEqual:
										if (li.lo == li.hi && ri.lo == ri.hi && li.lo == ri.lo)
											st.contradictory = true;
										else if (ri.lo == ri.hi)
										{
											if (li.lo == ri.lo && li.lo < kI128Max)
												TightenValAndAlias(
													lv, OptInterval::Range(li.lo + 1, li.hi), st);
											else if (li.hi == ri.lo && li.hi > kI128Min)
												TightenValAndAlias(
													lv, OptInterval::Range(li.lo, li.hi - 1), st);
										}
										else if (li.lo == li.hi)
										{
											if (ri.lo == li.lo && ri.lo < kI128Max)
												TightenValAndAlias(
													rv, OptInterval::Range(ri.lo + 1, ri.hi), st);
											else if (ri.hi == li.lo && ri.hi > kI128Min)
												TightenValAndAlias(
													rv, OptInterval::Range(ri.lo, ri.hi - 1), st);
										}
										break;
									case VerificationOperation::Less:
										if (ri.hi > kI128Min)
											TightenValAndAlias(
												lv, OptInterval::Range(li.lo, ri.hi - 1), st);
										if (li.lo < kI128Max)
											TightenValAndAlias(
												rv, OptInterval::Range(li.lo + 1, ri.hi), st);
										break;
									case VerificationOperation::LessEqual:
										TightenValAndAlias(lv, OptInterval::Range(li.lo, ri.hi), st);
										TightenValAndAlias(rv, OptInterval::Range(li.lo, ri.hi), st);
										break;
									case VerificationOperation::Greater:
										if (ri.lo < kI128Max)
											TightenValAndAlias(
												lv, OptInterval::Range(ri.lo + 1, li.hi), st);
										if (li.hi > kI128Min)
											TightenValAndAlias(
												rv, OptInterval::Range(ri.lo, li.hi - 1), st);
										break;
									case VerificationOperation::GreaterEqual:
										TightenValAndAlias(lv, OptInterval::Range(ri.lo, li.hi), st);
										TightenValAndAlias(rv, OptInterval::Range(ri.lo, li.hi), st);
										break;
									default: break;
								}
							}
							const LinearForm lf = ExtractLinearForm(lv, st, true);
							const LinearForm rf = ExtractLinearForm(rv, st, true);
							if (lf.valid && rf.valid)
							{
								KernelLinearConstraint c1;
								KernelLinearConstraint c2;
								switch (eff)
								{
									case VerificationOperation::Equal:
										if (MakeDiffLe(lf, rf, 0, c1))
											AddLinearFact(st, c1);
										if (MakeDiffLe(rf, lf, 0, c2))
											AddLinearFact(st, c2);
										// If `Remainder(x, d) == 0` is assumed, soundly sharpen
										// tracked pure `ret == (x / d) * m` relations to `d*ret == m*x`!
										if (!st.scaled_div_rels.empty())
										{
											auto check_rem_zero = [&](ValueId rv_expr,
											                          const OptInterval& z_iv)
											{
												if (!z_iv.known || z_iv.lo != 0 || z_iv.hi != 0
												    || !rv_expr.IsValid()
												    || rv_expr.value >= m_fn.values.size())
													return;
												const InstructionId rd =
													m_fn.values[rv_expr.value].definition;
												if (!rd.IsValid()
												    || rd.value >= m_fn.instructions.size())
													return;
												const VerificationInstruction& ri_i =
													m_fn.instructions[rd.value];
												if (ri_i.operation != VerificationOperation::Remainder
												    || ri_i.operand_count != 2
												    || ri_i.first_operand + 1 >= m_fn.operands.size())
													return;
												const ValueId     arg_v =
													m_fn.operands[ri_i.first_operand];
												const OptInterval d_iv = EvalValIv(
													m_fn.operands[ri_i.first_operand + 1], st);
												const LinearForm  alf =
													ExtractLinearForm(arg_v, st, false);
												if (!d_iv.known || d_iv.lo != d_iv.hi || d_iv.lo <= 0
												    || !alf.valid || alf.constant != 0
												    || alf.terms.size() != 1
												    || alf.terms[0].second != 1)
													return;
												const std::uint32_t arg_aid = alf.terms[0].first;
												for (const auto& sr: st.scaled_div_rels)
												{
													if (sr.arg_aid == arg_aid && sr.bias == 0
													    && sr.d == d_iv.lo)
													{
														KernelLinearConstraint eq1;
														eq1.terms = {{sr.arg_aid, sr.m},
														             {sr.ret_aid, -sr.d}};
														eq1.rhs   = 0;
														AddLinearFact(st, eq1);
														KernelLinearConstraint eq2;
														eq2.terms = {{sr.ret_aid, sr.d},
														             {sr.arg_aid, -sr.m}};
														eq2.rhs   = 0;
														AddLinearFact(st, eq2);
													}
												}
											};
											check_rem_zero(lv, ri);
											check_rem_zero(rv, li);
										}
										break;
									case VerificationOperation::NotEqual:
										if (MakeDiffLe(lf, rf, -1, c1)
										    && MakeDiffLe(rf, lf, -1, c2))
										{
											if (st.disj_facts.size() < 32)
												st.disj_facts.push_back({{c1}, {c2}});
											// Soundly sharpen `a <= b && a != b => a < b`!
											KernelLinearConstraint le_ab;
											KernelLinearConstraint le_ba;
											if (MakeDiffLe(lf, rf, 0, le_ab))
											{
												for (const auto& ex: st.linear_facts)
													if (LinearConstraintImpliedBySingle(le_ab, ex))
													{
														AddLinearFact(st, c1);
														break;
													}
											}
											if (MakeDiffLe(rf, lf, 0, le_ba))
											{
												for (const auto& ex: st.linear_facts)
													if (LinearConstraintImpliedBySingle(le_ba, ex))
													{
														AddLinearFact(st, c2);
														break;
													}
											}
										}
										break;
									case VerificationOperation::Less:
										if (MakeDiffLe(lf, rf, -1, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::LessEqual:
										if (MakeDiffLe(lf, rf, 0, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::Greater:
										if (MakeDiffLe(rf, lf, -1, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::GreaterEqual:
										if (MakeDiffLe(rf, lf, 0, c1))
											AddLinearFact(st, c1);
										break;
									default: break;
								}
								PropagateLinearBounds(st);
								if (!st.state_disjs.empty() && !st.contradictory)
								{
									std::optional<std::pair<std::uint32_t, KernelInt128>> excl_pc;
									if (eff == VerificationOperation::NotEqual)
									{
										auto get_alias_place = [&](ValueId xv)
											-> std::optional<std::uint32_t>
										{
											if (auto it = st.val_place_alias.find(xv.value);
											    it != st.val_place_alias.end())
												return it->second;
											return std::nullopt;
										};
										if (ri.known && ri.lo == ri.hi)
										{
											if (auto p = get_alias_place(lv))
												excl_pc = {*p, ri.lo};
										}
										else if (li.known && li.lo == li.hi)
										{
											if (auto p = get_alias_place(rv))
												excl_pc = {*p, li.lo};
										}
									}
									EliminateStateDisjs(st, excl_pc);
								}
							}
							else
								st.has_unmodeled_assumption = true;
							return;
						}
					default:
						st.has_unmodeled_assumption = true;
						return;
				}
			}

			void IntersectStateWithPred(IrState& dst, const IrState& src) const
			{
				for (const auto& [k, iv]: src.val_iv)
				{
					const OptInterval cur = EvalValIv(ValueId::FromIndex(k), dst);
					dst.val_iv[k]         = IntersectOptIv(cur, iv, dst.contradictory);
				}
				for (const auto& [k, iv]: src.place_iv)
				{
					const OptInterval cur = EvalPlaceIv(PlaceId::FromIndex(k), dst);
					dst.place_iv[k]       = IntersectOptIv(cur, iv, dst.contradictory);
				}
				for (const auto& [k, iv]: src.val_len_iv)
				{
					const OptInterval cur = EvalLenIv(ValueId::FromIndex(k), dst);
					dst.val_len_iv[k]     = IntersectOptIv(cur, iv, dst.contradictory);
				}
				for (const auto& [k, iv]: src.place_len_iv)
				{
					const OptInterval cur = EvalPlaceLenIv(PlaceId::FromIndex(k), dst);
					dst.place_len_iv[k]   = IntersectOptIv(cur, iv, dst.contradictory);
				}
				for (const auto& [k, fb]: src.val_float)
				{
					const IrFloatBounds cur = EvalFloat(ValueId::FromIndex(k), dst);
					dst.val_float[k] = IntersectFloatBounds(cur, fb, dst.contradictory);
				}
				for (const auto& [k, fb]: src.place_float)
				{
					const IrFloatBounds cur =
						dst.place_float.count(k) ? dst.place_float[k] : IrFloatBounds{};
					dst.place_float[k] = IntersectFloatBounds(cur, fb, dst.contradictory);
				}
				for (const auto& [k, v]: src.val_place_alias)
					if (dst.val_place_alias.count(k) == 0)
						dst.val_place_alias[k] = v;
				for (const auto& [k, v]: src.val_len_of_val)
					if (dst.val_len_of_val.count(k) == 0)
						dst.val_len_of_val[k] = v;
				for (const auto& [k, v]: src.val_len_of_place)
					if (dst.val_len_of_place.count(k) == 0)
						dst.val_len_of_place[k] = v;
				for (const auto& lf: src.linear_facts)
					AddLinearFact(dst, lf);
				for (const auto& d: src.disj_facts)
					if (dst.disj_facts.size() < 32)
						dst.disj_facts.push_back(d);
				for (const auto& ra: src.raw_assumptions)
					if (dst.raw_assumptions.size() < 64
					    && std::find(dst.raw_assumptions.begin(), dst.raw_assumptions.end(), ra)
					           == dst.raw_assumptions.end())
						dst.raw_assumptions.push_back(ra);
				for (const auto& sr: src.scaled_div_rels)
					if (dst.scaled_div_rels.size() < 16)
						dst.scaled_div_rels.push_back(sr);
			}

			void StepInstruction(
				const VerificationInstruction&                                 inst,
				IrState&                                                       st,
				const std::unordered_map<std::uint32_t,
				                         std::vector<std::pair<std::uint32_t, IrState>>>*
				                                                               pred_states
			)
			{
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[inst.first_operand + i]
					         : ValueId::Invalid();
				};
				const VerificationType* res_ty =
					(inst.type.IsValid() && inst.type.value < m_module.types.size())
						? &m_module.types[inst.type.value]
						: nullptr;
				const OptInterval decl_res = KernelDeclaredInterval(m_module, inst.type);

				auto set_res_iv = [&](OptInterval iv)
				{
					if (!inst.result.IsValid())
						return;
					bool dummy = false;
					if (decl_res.known)
						iv = iv.known ? IntersectOptIv(iv, decl_res, dummy) : decl_res;
					if (iv.known)
						st.val_iv[inst.result.value] = iv;
				};

				switch (inst.operation)
				{
					case VerificationOperation::IntegerConstant:
						{
							const KernelInt128 c = inst.immediate_negative
							                         ? -static_cast<KernelInt128>(inst.immediate)
							                         : static_cast<KernelInt128>(inst.immediate);
							if (inst.result.IsValid())
								st.val_iv[inst.result.value] = OptInterval::Exact(c);
							break;
						}
					case VerificationOperation::BoolConstant:
						if (inst.result.IsValid())
							st.val_iv[inst.result.value] =
								OptInterval::Exact(inst.immediate != 0 ? 1 : 0);
						break;
					case VerificationOperation::FloatConstant:
						if (inst.result.IsValid())
						{
							const std::uint32_t bw =
								(res_ty && res_ty->bit_width > 0) ? res_ty->bit_width : 64u;
							double d = 0.0;
							if (ParseKernelFloatLiteral(
									KernelModuleString(m_module, inst.member), bw, d))
							{
								IrFloatBounds fb;
								fb.finite = std::isfinite(d);
								fb.has_lo = fb.finite;
								fb.has_hi = fb.finite;
								fb.lo     = d;
								fb.hi     = d;
								st.val_float[inst.result.value] = fb;
							}
						}
						break;
					case VerificationOperation::Parameter:
					case VerificationOperation::Load:
						if (inst.result.IsValid() && inst.place.IsValid())
						{
							const OptInterval piv = EvalPlaceIv(inst.place, st);
							set_res_iv(piv);
							if (res_ty
							    && (res_ty->kind == VerificationTypeKind::Slice
							        || res_ty->kind == VerificationTypeKind::Array
							        || res_ty->kind == VerificationTypeKind::DynamicArray))
							{
								const OptInterval liv = EvalPlaceLenIv(inst.place, st);
								if (liv.known)
									st.val_len_iv[inst.result.value] = liv;
							}
							if (auto fit = st.place_float.find(inst.place.value);
							    fit != st.place_float.end())
								st.val_float[inst.result.value] = fit->second;
							st.val_place_alias[inst.result.value] = inst.place.value;
						}
						break;
					case VerificationOperation::Store:
						if (inst.place.IsValid() && inst.operand_count == 1)
						{
							const ValueId       sv    = op(0);
							const OptInterval   sv_i  = EvalValIv(sv, st);
							const OptInterval   sv_l  = EvalLenIv(sv, st);
							const IrFloatBounds sv_f  = EvalFloat(sv, st);
							const LinearForm    sv_lf = ExtractLinearForm(sv, st, true);
							std::optional<std::uint32_t> copy_src_place;
							std::optional<std::uint32_t> copy_src_len_place;
							if (sv.IsValid())
							{
								if (auto ait = st.val_place_alias.find(sv.value);
								    ait != st.val_place_alias.end()
								    && ait->second != inst.place.value)
								{
									const std::uint32_t cp = CanonicalPlace(ait->second, st);
									if (cp != inst.place.value)
										copy_src_place = cp;
									const std::uint32_t clp = CanonicalPlaceLen(ait->second, st);
									if (clp != inst.place.value)
										copy_src_len_place = clp;
								}
							}
							// Check constant-step congruence preservation before InvalidatePlace!
							std::optional<std::pair<KernelInt128, KernelInt128>> next_mod;
							if (sv_i.known && sv_i.lo == sv_i.hi && sv_i.lo >= 0)
							{
								// Exact constant `c`: record modulus 2 residue `c % 2`.
								next_mod = {2, sv_i.lo % 2};
							}
							else if (sv.IsValid() && sv.value < m_fn.values.size())
							{
								const InstructionId sd = m_fn.values[sv.value].definition;
								if (sd.IsValid() && sd.value < m_fn.instructions.size())
								{
									const VerificationInstruction& si = m_fn.instructions[sd.value];
									if ((si.operation == VerificationOperation::CheckedAdd
									     || si.operation == VerificationOperation::WrappingAdd)
									    && si.operand_count == 2
									    && si.first_operand + 1 < m_fn.operands.size())
									{
										const ValueId a0 = m_fn.operands[si.first_operand];
										const ValueId a1 = m_fn.operands[si.first_operand + 1];
										const OptInterval k1 = EvalValIv(a1, st);
										if (auto ait = st.val_place_alias.find(a0.value);
										    ait != st.val_place_alias.end()
										    && ait->second == inst.place.value && k1.known
										    && k1.lo == k1.hi && k1.lo > 0)
										{
											if (auto mit = st.place_mod.find(inst.place.value);
											    mit != st.place_mod.end()
											    && k1.lo % mit->second.first == 0)
												next_mod = mit->second;
										}
									}
								}
							}
							// Check if storing a `ConstructAggregate` OR copying a whole struct
							// place (`old(f) = f`!): propagate child field intervals, slice
							// lengths, and exact field equalities `dst.field == src.field`!
							std::vector<std::tuple<std::uint32_t, OptInterval, OptInterval>>
							                                                      child_updates;
							std::vector<std::pair<std::uint32_t, std::uint32_t>>  child_eq_pairs;
							std::vector<std::pair<std::uint32_t, LinearForm>>     child_lf_eqs;
							if (sv.IsValid() && sv.value < m_fn.values.size())
							{
								const InstructionId sd = m_fn.values[sv.value].definition;
								if (sd.IsValid() && sd.value < m_fn.instructions.size())
								{
									const VerificationInstruction& agg = m_fn.instructions[sd.value];
									if (agg.operation == VerificationOperation::ConstructAggregate)
									{
										for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
										{
											if (m_fn.places[pi].parent == inst.place
											    && m_fn.places[pi].field_index < agg.operand_count
											    && agg.first_operand + m_fn.places[pi].field_index
											           < m_fn.operands.size())
											{
												const ValueId fv = m_fn.operands
													[agg.first_operand
													 + m_fn.places[pi].field_index];
												child_updates.emplace_back(
													pi, EvalValIv(fv, st), EvalLenIv(fv, st));
												const LinearForm flf =
													ExtractLinearForm(fv, st, true);
												if (flf.valid)
													child_lf_eqs.emplace_back(pi, flf);
											}
										}
									}
									else if ((agg.operation == VerificationOperation::Load
									          || agg.operation == VerificationOperation::Parameter)
									         && agg.place.IsValid() && agg.place != inst.place)
									{
										const auto ait = st.val_place_alias.find(sv.value);
										if (ait != st.val_place_alias.end()
										    && ait->second == agg.place.value)
										{
											for (std::uint32_t dst_pi = 0;
											     dst_pi < m_fn.places.size(); ++dst_pi)
											{
												if (m_fn.places[dst_pi].parent != inst.place)
													continue;
												for (std::uint32_t src_pi = 0;
												     src_pi < m_fn.places.size(); ++src_pi)
												{
													if (m_fn.places[src_pi].parent == agg.place
													    && m_fn.places[src_pi].field_index
													           == m_fn.places[dst_pi].field_index)
													{
														child_updates.emplace_back(
															dst_pi,
															EvalPlaceIv(
																PlaceId::FromIndex(src_pi), st),
															EvalPlaceLenIv(
																PlaceId::FromIndex(src_pi), st));
														child_eq_pairs.emplace_back(dst_pi, src_pi);
														break;
													}
												}
											}
										}
									}
								}
							}
							// Save `StateDisj` bindings for `sv` BEFORE `InvalidatePlace` clears
							// `inst.place`, then re-attach them to `inst.place` AFTER invalidation!
							struct SavedDisjUpdate
							{
								std::size_t idx;
								OptInterval a;
								OptInterval b;
							};
							std::vector<SavedDisjUpdate> saved_disjs;
							for (std::size_t sdi = 0; sdi < st.state_disjs.size(); ++sdi)
							{
								const auto& sd  = st.state_disjs[sdi];
								auto        ita = sd.place_iv_a.find(0x80000000u | sv.value);
								auto        itb = sd.place_iv_b.find(0x80000000u | sv.value);
								if (ita != sd.place_iv_a.end() || itb != sd.place_iv_b.end())
									saved_disjs.push_back(SavedDisjUpdate{
										sdi,
										ita != sd.place_iv_a.end() ? ita->second
										                           : OptInterval::Unknown(),
										itb != sd.place_iv_b.end() ? itb->second
										                           : OptInterval::Unknown(),
									});
							}
							// Exact affine substitution for self-updating stores `p_new = p_old + delta_lf`
							// (e.g. `i += 1`, `i -= 1`, `a.len -= 1`, `f.remaining -= cost`):
							// substitute `p_old = p_new - delta_lf` into every existing linear fact
							// mentioning `p` AND record `p_new == v_snap + delta_lf` for up to 4
							// pre-store aliased snapshots BEFORE `InvalidatePlace(inst.place, st)`!
							std::vector<KernelLinearConstraint> preserved_facts;
							const std::uint32_t paid_pre =
								InternAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
							if (sv_lf.valid)
							{
								KernelInt128 self_coeff = 0;
								LinearForm   delta_lf;
								delta_lf.valid    = true;
								delta_lf.constant = sv_lf.constant;
								bool ok_delta     = true;
								for (const auto& [aid, coeff]: sv_lf.terms)
								{
									if (aid == paid_pre)
									{
										if (!CheckedAdd128(self_coeff, coeff, self_coeff))
										{
											ok_delta = false;
											break;
										}
									}
									else if (coeff != 0)
										delta_lf.terms.emplace_back(aid, coeff);
								}
								if (ok_delta && self_coeff == 1)
								{
									for (const KernelLinearConstraint& old_c: st.linear_facts)
									{
										KernelInt128 a = 0;
										for (const auto& [vid, coeff]: old_c.terms)
											if (vid == paid_pre)
												a = coeff;
										if (a == 0)
											continue;
										// `a * (p_new - delta_lf) + rest <= old_c.rhs`
										// <=> `a * p_new - a * delta_lf.terms + rest <= old_c.rhs + a * delta_lf.constant`
										KernelInt128 shift = 0;
										KernelInt128 nrhs  = 0;
										if (!CheckedMul128(a, delta_lf.constant, shift)
										    || !CheckedAdd128(old_c.rhs, shift, nrhs))
											continue;
										KernelLinearConstraint nc;
										nc.terms = old_c.terms;
										nc.rhs   = nrhs;
										bool ok_c = true;
										for (const auto& [did, dc]: delta_lf.terms)
										{
											KernelInt128 p    = 0;
											KernelInt128 negp = 0;
											if (!CheckedMul128(a, dc, p) || !CheckedNeg128(p, negp))
											{
												ok_c = false;
												break;
											}
											nc.terms.emplace_back(did, negp);
										}
										if (ok_c)
										{
											nc = NormalizeLinearConstraint(nc);
											if (nc.terms.size() <= 4 && preserved_facts.size() < 24)
												preserved_facts.push_back(std::move(nc));
										}
									}
									// Also preserve `p_new == v_snap + delta_lf` for pre-store
									// snapshots `v_snap` (enabling `decreases` proofs across loops!).
									std::vector<std::uint32_t> snap_vals;
									for (const auto& [vid, pid]: st.val_place_alias)
										if (pid == inst.place.value && vid != sv.value)
											snap_vals.push_back(vid);
									std::sort(snap_vals.begin(), snap_vals.end());
									const std::size_t keep_from =
										snap_vals.size() > 4 ? snap_vals.size() - 4 : 0;
									for (std::size_t si = keep_from; si < snap_vals.size(); ++si)
									{
										const std::uint32_t vs_aid = InternAtom(
											AtomKey{KernelIrVarKind::Value, snap_vals[si]});
										LinearForm lhs_p;
										lhs_p.valid = true;
										lhs_p.terms.emplace_back(paid_pre, 1);
										LinearForm rhs_s = delta_lf;
										rhs_s.terms.emplace_back(vs_aid, 1);
										KernelLinearConstraint eq1;
										KernelLinearConstraint eq2;
										if (MakeDiffLe(lhs_p, rhs_s, 0, eq1)
										    && preserved_facts.size() < 32)
											preserved_facts.push_back(std::move(eq1));
										if (MakeDiffLe(rhs_s, lhs_p, 0, eq2)
										    && preserved_facts.size() < 32)
											preserved_facts.push_back(std::move(eq2));
									}
								}
							}
							InvalidatePlace(inst.place, st);
							for (const auto& pf: preserved_facts)
								AddLinearFact(st, pf);
							if (!preserved_facts.empty())
								PropagateLinearBounds(st);
							if (sv.IsValid())
							{
								if (st.val_place_alias.count(sv.value) == 0)
									st.val_place_alias[sv.value] = inst.place.value;
								else if (st.val_place_alias[sv.value] != inst.place.value)
									st.val_saved_place[sv.value] = inst.place.value;
							}
							if (copy_src_place)
							{
								st.place_alias[inst.place.value] = *copy_src_place;
								const std::uint32_t d_aid =
									InternAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
								const std::uint32_t s_aid =
									InternAtom(AtomKey{KernelIrVarKind::Place, *copy_src_place});
								AddLinearFact(
									st, KernelLinearConstraint{{{d_aid, 1}, {s_aid, -1}}, 0});
								AddLinearFact(
									st, KernelLinearConstraint{{{s_aid, 1}, {d_aid, -1}}, 0});
							}
							if (copy_src_len_place && inst.place.value < m_fn.places.size())
							{
								const VerificationTypeId ptid = m_fn.places[inst.place.value].type;
								if (ptid.IsValid() && ptid.value < m_module.types.size()
								    && (m_module.types[ptid.value].kind
								            == VerificationTypeKind::Slice
								        || m_module.types[ptid.value].kind
								               == VerificationTypeKind::Array
								        || m_module.types[ptid.value].kind
								               == VerificationTypeKind::DynamicArray))
								{
									st.place_len_alias[inst.place.value] = *copy_src_len_place;
									const std::uint32_t d_laid = InternAtom(
										AtomKey{KernelIrVarKind::PlaceLength, inst.place.value});
									const std::uint32_t s_laid = InternAtom(
										AtomKey{KernelIrVarKind::PlaceLength, *copy_src_len_place});
									AddLinearFact(
										st, KernelLinearConstraint{{{d_laid, 1}, {s_laid, -1}}, 0});
									AddLinearFact(
										st, KernelLinearConstraint{{{s_laid, 1}, {d_laid, -1}}, 0});
								}
							}
							else if (sv.IsValid() && inst.place.value < m_fn.places.size())
							{
								const VerificationTypeId ptid = m_fn.places[inst.place.value].type;
								if (ptid.IsValid() && ptid.value < m_module.types.size()
								    && (m_module.types[ptid.value].kind
								            == VerificationTypeKind::Slice
								        || m_module.types[ptid.value].kind
								               == VerificationTypeKind::Array
								        || m_module.types[ptid.value].kind
								               == VerificationTypeKind::DynamicArray))
								{
									if (auto vlaid = FindAtom(
											AtomKey{KernelIrVarKind::ValueLength, sv.value}))
									{
										const std::uint32_t d_laid = InternAtom(
											AtomKey{KernelIrVarKind::PlaceLength, inst.place.value});
										AddLinearFact(
											st, KernelLinearConstraint{{{d_laid, 1}, {*vlaid, -1}}, 0});
										AddLinearFact(
											st, KernelLinearConstraint{{{*vlaid, 1}, {d_laid, -1}}, 0});
									}
								}
							}
							for (const auto& sdu: saved_disjs)
							{
								if (sdu.idx < st.state_disjs.size())
								{
									if (sdu.a.known)
										st.state_disjs[sdu.idx].place_iv_a[inst.place.value] = sdu.a;
									if (sdu.b.known)
										st.state_disjs[sdu.idx].place_iv_b[inst.place.value] = sdu.b;
								}
							}
							if (next_mod)
								st.place_mod[inst.place.value] = *next_mod;
							if (sv_i.known)
							{
								bool              dummy = false;
								const OptInterval pdecl = KernelDeclaredInterval(
									m_module, m_fn.places[inst.place.value].type);
								st.place_iv[inst.place.value] =
									pdecl.known ? IntersectOptIv(sv_i, pdecl, dummy) : sv_i;
							}
							if (sv_l.known)
								st.place_len_iv[inst.place.value] = sv_l;
							if (sv_f.finite || sv_f.has_lo || sv_f.has_hi)
								st.place_float[inst.place.value] = sv_f;
							for (const auto& [cpi, civ, cliv]: child_updates)
							{
								InvalidatePlace(PlaceId::FromIndex(cpi), st);
								if (civ.known)
									st.place_iv[cpi] = civ;
								if (cliv.known)
									st.place_len_iv[cpi] = cliv;
							}
							for (const auto& [dst_pi, src_pi]: child_eq_pairs)
							{
								const std::uint32_t d_aid =
									InternAtom(AtomKey{KernelIrVarKind::Place, dst_pi});
								const std::uint32_t s_aid =
									InternAtom(AtomKey{KernelIrVarKind::Place, src_pi});
								AddLinearFact(
									st, KernelLinearConstraint{{{d_aid, 1}, {s_aid, -1}}, 0});
								AddLinearFact(
									st, KernelLinearConstraint{{{s_aid, 1}, {d_aid, -1}}, 0});
							}
							for (const auto& [dst_pi, flf]: child_lf_eqs)
							{
								const std::uint32_t d_aid =
									InternAtom(AtomKey{KernelIrVarKind::Place, dst_pi});
								bool self_ref = false;
								for (const auto& [aid, c]: flf.terms)
									if (aid == d_aid && c != 0)
										self_ref = true;
								if (!self_ref)
								{
									LinearForm dlf;
									dlf.valid = true;
									dlf.terms.emplace_back(d_aid, 1);
									KernelLinearConstraint c1;
									KernelLinearConstraint c2;
									if (MakeDiffLe(dlf, flf, 0, c1))
										AddLinearFact(st, c1);
									if (MakeDiffLe(flf, dlf, 0, c2))
										AddLinearFact(st, c2);
								}
							}
							if (sv_lf.valid)
							{
								const std::uint32_t paid =
									InternAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
								bool self_ref = false;
								for (const auto& [aid, c]: sv_lf.terms)
									if (aid == paid && c != 0)
										self_ref = true;
								if (!self_ref)
								{
									LinearForm plf;
									plf.valid = true;
									plf.terms.emplace_back(paid, 1);
									KernelLinearConstraint c1;
									KernelLinearConstraint c2;
									if (MakeDiffLe(plf, sv_lf, 0, c1))
										AddLinearFact(st, c1);
									if (MakeDiffLe(sv_lf, plf, 0, c2))
										AddLinearFact(st, c2);
								}
							}
						}
						else if (inst.region.IsValid())
						{
							// Element store into an array/slice region: for an unaliased automatic
							// region with a tracked shared element range, join the stored value
							// into `region_elem_iv[r]` instead of erasing it!
							bool preserved_region = false;
							if (inst.operand_count == 2
							    && inst.region.value < m_fn.regions.size()
							    && m_fn.regions[inst.region.value].kind
							           == VerificationRegionKind::Automatic)
							{
								const OptInterval val_iv = EvalValIv(op(1), st);
								auto              rit    = st.region_elem_iv.find(inst.region.value);
								if (val_iv.known && rit != st.region_elem_iv.end()
								    && rit->second.known)
								{
									const OptInterval joined = JoinOptIv(rit->second, val_iv);
									InvalidateRegion(inst.region, st);
									st.region_elem_iv[inst.region.value] = joined;
									preserved_region                     = true;
								}
							}
							if (!preserved_region)
								InvalidateRegion(inst.region, st);
						}
						break;
					case VerificationOperation::Length:
						if (inst.result.IsValid())
						{
							const ValueId     seq = op(0);
							const OptInterval liv = EvalLenIv(seq, st);
							set_res_iv(liv);
							if (seq.IsValid())
							{
								st.val_len_of_val[inst.result.value] = seq.value;
								if (auto ait = st.val_place_alias.find(seq.value);
								    ait != st.val_place_alias.end())
									st.val_len_of_place[inst.result.value] = ait->second;
							}
						}
						break;
					case VerificationOperation::Index:
						if (inst.result.IsValid())
						{
							OptInterval iv = decl_res;
							if (inst.region.IsValid())
							{
								if (auto rit = st.region_elem_iv.find(inst.region.value);
								    rit != st.region_elem_iv.end() && rit->second.known)
								{
									bool dummy = false;
									iv         = IntersectOptIv(iv, rit->second, dummy);
								}
							}
							// Check exact constant-index (`hist[0]`) OR symbolic-place-index
							// (`lfreqs[lsym]`, `lfreqs[usize(lit)]`) element cache, invalidated on
							// any region write OR mutation of the array/index place.
							// Prefer the symbolic place key whenever `idx_v` resolves to a Place so
							// loop-index widening (`s: [0,0]` on pass 0 -> `[0,N]` on pass 1) keeps
							// the same `const_elem_iv` / `val_elem_key` key across fixpoint joins!
							const ValueId     seq_v = op(0);
							const ValueId     idx_v = op(1);
							const OptInterval idx_i = EvalValIv(idx_v, st);
							if (seq_v.IsValid())
							{
								if (auto ait = st.val_place_alias.find(seq_v.value);
								    ait != st.val_place_alias.end())
								{
									std::optional<std::uint64_t> const_key;
									std::optional<std::uint64_t> sym_key;
									if (idx_i.known && idx_i.lo == idx_i.hi && idx_i.lo >= 0
									    && idx_i.lo <= 0x7FFFFFFF)
									{
										const_key = (static_cast<std::uint64_t>(ait->second) << 32)
										          | static_cast<std::uint32_t>(idx_i.lo);
									}
									if (idx_v.IsValid())
									{
										ValueId cur_iv = idx_v;
										for (int depth = 0; depth < 4; ++depth)
										{
											if (auto pit = st.val_place_alias.find(cur_iv.value);
											    pit != st.val_place_alias.end()
											    && pit->second <= 0x7FFFFFFFu)
											{
												sym_key =
													(static_cast<std::uint64_t>(ait->second) << 32)
													| 0x80000000ULL
													| static_cast<std::uint64_t>(pit->second);
												break;
											}
											if (cur_iv.value >= m_fn.values.size())
												break;
											const InstructionId d =
												m_fn.values[cur_iv.value].definition;
											if (!d.IsValid() || d.value >= m_fn.instructions.size())
												break;
											const VerificationInstruction& di =
												m_fn.instructions[d.value];
											if (di.operation == VerificationOperation::Declassify
											    && di.operand_count >= 1
											    && di.first_operand < m_fn.operands.size())
											{
												cur_iv = m_fn.operands[di.first_operand];
											}
											else if (di.operation == VerificationOperation::Convert
											         && !di.in_wrapping && di.operand_count >= 1
											         && di.first_operand < m_fn.operands.size())
											{
												// Only strip value-preserving integer-to-integer
												// conversions (NEVER Bool/Float conversions, e.g.
												// `usize(bool(i))` != `i` when `i > 1`!).
												const ValueId src_v =
													m_fn.operands[di.first_operand];
												const bool dst_is_int =
													di.type.IsValid()
													&& di.type.value < m_module.types.size()
													&& m_module.types[di.type.value].kind
													       == VerificationTypeKind::Integer;
												bool src_is_int = false;
												if (src_v.IsValid()
												    && src_v.value < m_fn.values.size())
												{
													const VerificationTypeId stid =
														m_fn.values[src_v.value].type;
													if (stid.IsValid()
													    && stid.value < m_module.types.size())
													{
														const auto sk =
															m_module.types[stid.value].kind;
														src_is_int =
															(sk == VerificationTypeKind::Integer
															 || sk == VerificationTypeKind::Enum);
													}
												}
												if (dst_is_int && src_is_int)
													cur_iv = src_v;
												else
													break;
											}
											else
												break;
										}
									}
									const std::optional<std::uint64_t> ekey =
										sym_key ? sym_key : const_key;
									if (ekey)
									{
										st.val_elem_key[inst.result.value] = *ekey;
										if (auto eit = st.const_elem_iv.find(*ekey);
										    eit != st.const_elem_iv.end() && eit->second.known)
										{
											bool dummy = false;
											iv         = IntersectOptIv(iv, eit->second, dummy);
										}
									}
									if (const_key && (!ekey || *const_key != *ekey))
									{
										if (auto eit = st.const_elem_iv.find(*const_key);
										    eit != st.const_elem_iv.end() && eit->second.known)
										{
											bool dummy = false;
											iv         = IntersectOptIv(iv, eit->second, dummy);
										}
									}
								}
							}
							set_res_iv(iv);
						}
						break;
					case VerificationOperation::SubSlice:
						if (inst.result.IsValid())
						{
							const OptInterval s  = EvalValIv(op(1), st);
							const OptInterval e  = EvalValIv(op(2), st);
							OptInterval       lv = OptInterval::Unknown();
							if (s.known && e.known)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedSub128(e.lo, s.hi, lo)
								    && CheckedSub128(e.hi, s.lo, hi))
								{
									lo = std::max<KernelInt128>(0, lo);
									hi = std::max<KernelInt128>(lo, hi);
									lv = OptInterval::Range(lo, hi);
								}
							}
							// Exact linear cancellation for `end - start` (e.g. `(pos + len) - pos == len`,
							// or `data.len - skip >= 1` when `skip < data.len` is in `st.linear_facts`).
							const LinearForm slf = ExtractLinearForm(op(1), st, false);
							const LinearForm elf = ExtractLinearForm(op(2), st, false);
							if (slf.valid && elf.valid)
							{
								KernelLinearConstraint diff_c;
								if (MakeDiffLe(elf, slf, 0, diff_c))
								{
									// diff_c.terms == (end - start).terms, -diff_c.rhs == (end - start).const
									KernelInt128 cconst = 0;
									if (CheckedNeg128(diff_c.rhs, cconst))
									{
										KernelInt128 dlo = cconst;
										KernelInt128 dhi = cconst;
										bool         ok  = true;
										for (const auto& [aid, coeff]: diff_c.terms)
										{
											if (aid >= m_atoms.size())
											{
												ok = false;
												break;
											}
											const AtomKey& ak = m_atoms[aid];
											OptInterval    aiv;
											if (ak.kind == KernelIrVarKind::Value)
												aiv = EvalValIv(ValueId::FromIndex(ak.id), st);
											else if (ak.kind == KernelIrVarKind::Place)
												aiv = EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
											else if (ak.kind == KernelIrVarKind::ValueLength)
												aiv = EvalLenIv(ValueId::FromIndex(ak.id), st);
											else if (ak.kind == KernelIrVarKind::PlaceLength)
												aiv = EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
											if (!aiv.known)
											{
												ok = false;
												break;
											}
											KernelInt128 p1 = 0;
											KernelInt128 p2 = 0;
											if (!CheckedMul128(coeff, aiv.lo, p1)
											    || !CheckedMul128(coeff, aiv.hi, p2)
											    || !CheckedAdd128(dlo, std::min(p1, p2), dlo)
											    || !CheckedAdd128(dhi, std::max(p1, p2), dhi))
											{
												ok = false;
												break;
											}
										}
										if (ok)
										{
											dlo = std::max<KernelInt128>(0, dlo);
											dhi = std::max<KernelInt128>(dlo, dhi);
											bool dummy = false;
											lv         = IntersectOptIv(
                                                lv, OptInterval::Range(dlo, dhi), dummy);
										}
										// Also check if `start - end <= -k` (i.e. `end - start >= k`)
										// directly appears in `st.linear_facts`!
										KernelLinearConstraint rev_c;
										if (MakeDiffLe(slf, elf, 0, rev_c))
										{
											for (const KernelLinearConstraint& lf: st.linear_facts)
											{
												if (lf.terms == rev_c.terms)
												{
													// slf.terms - elf.terms <= lf.rhs
													// => end - start >= (elf.c - slf.c) - lf.rhs
													KernelInt128 lb = 0;
													if (CheckedSub128(cconst, lf.rhs, lb) && lb > 0)
													{
														bool dummy = false;
														lv         = IntersectOptIv(
                                                            lv,
                                                            OptInterval::Range(
                                                                lb,
                                                                static_cast<KernelInt128>(kU64Max)),
                                                            dummy);
													}
												}
											}
										}
									}
								}
							}
							if (lv.known)
								st.val_len_iv[inst.result.value] = lv;
							// Sound exact sub-slice length identity: `subslice.len == end - start`.
							const LinearForm slf_i = ExtractLinearForm(op(1), st, true);
							const LinearForm elf_i = ExtractLinearForm(op(2), st, true);
							if (slf_i.valid && elf_i.valid)
							{
								KernelLinearConstraint diff_eq;
								if (MakeDiffLe(elf_i, slf_i, 0, diff_eq))
								{
									KernelInt128 dconst = 0;
									if (CheckedNeg128(diff_eq.rhs, dconst))
									{
										LinearForm diff_lf;
										diff_lf.valid    = true;
										diff_lf.terms    = diff_eq.terms;
										diff_lf.constant = dconst;
										LinearForm vlen_lf;
										vlen_lf.valid = true;
										vlen_lf.terms = {
											{InternAtom(AtomKey{
												 KernelIrVarKind::ValueLength, inst.result.value}),
											 1}};
										KernelLinearConstraint c1;
										KernelLinearConstraint c2;
										if (MakeDiffLe(vlen_lf, diff_lf, 0, c1))
											AddLinearFact(st, c1);
										if (MakeDiffLe(diff_lf, vlen_lf, 0, c2))
											AddLinearFact(st, c2);
										PropagateLinearBounds(st);
									}
								}
							}
						}
						break;
					case VerificationOperation::AllocateAutomatic:
						{
							const OptInterval ext    = EvalValIv(op(0), st);
							LinearForm        lf_ext = ExtractLinearForm(op(0), st, true);
							if (inst.place.IsValid())
							{
								const auto p_aid =
									FindAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
								const auto pl_aid = FindAtom(
									AtomKey{KernelIrVarKind::PlaceLength, inst.place.value});
								for (const auto& [aid, c]: lf_ext.terms)
									if (c != 0
									    && ((p_aid && aid == *p_aid)
									        || (pl_aid && aid == *pl_aid)))
										lf_ext.valid = false;
								InvalidatePlace(inst.place, st);
							}
							if (inst.region.IsValid())
								InvalidateRegion(inst.region, st);
							if (inst.result.IsValid())
								st.val_len_iv.erase(inst.result.value);
							if (ext.known)
							{
								if (inst.result.IsValid())
									st.val_len_iv[inst.result.value] = ext;
								if (inst.place.IsValid())
									st.place_len_iv[inst.place.value] = ext;
							}
							if (lf_ext.valid)
							{
								auto bind_len_eq = [&](AtomKey lak)
								{
									LinearForm len_lf;
									len_lf.valid = true;
									len_lf.terms = {{InternAtom(lak), 1}};
									KernelLinearConstraint c1;
									KernelLinearConstraint c2;
									if (MakeDiffLe(len_lf, lf_ext, 0, c1))
										AddLinearFact(st, c1);
									if (MakeDiffLe(lf_ext, len_lf, 0, c2))
										AddLinearFact(st, c2);
								};
								if (inst.place.IsValid())
									bind_len_eq(
										AtomKey{KernelIrVarKind::PlaceLength, inst.place.value});
								if (inst.result.IsValid())
									bind_len_eq(
										AtomKey{KernelIrVarKind::ValueLength, inst.result.value});
								PropagateLinearBounds(st);
							}
							if (inst.region.IsValid())
								st.region_elem_iv[inst.region.value] = OptInterval::Exact(0);
							break;
						}
					case VerificationOperation::Declassify:
						if (inst.result.IsValid())
						{
							const ValueId v0 = op(0);
							set_res_iv(EvalValIv(v0, st));
							const IrFloatBounds f0 = EvalFloat(v0, st);
							if (f0.finite || f0.has_lo || f0.has_hi)
								st.val_float[inst.result.value] = f0;
							if (auto ait = st.val_place_alias.find(v0.value);
							    ait != st.val_place_alias.end())
								st.val_place_alias[inst.result.value] = ait->second;
						}
						break;
					case VerificationOperation::Member:
						if (inst.result.IsValid())
						{
							OptInterval   iv = decl_res;
							const ValueId bv = op(0);
							if (bv.IsValid() && bv.value < m_fn.values.size())
							{
								const InstructionId bdef = m_fn.values[bv.value].definition;
								if (bdef.IsValid() && bdef.value < m_fn.instructions.size())
								{
									const VerificationInstruction& agg =
										m_fn.instructions[bdef.value];
									if (agg.operation == VerificationOperation::ConstructAggregate
									    && inst.immediate < agg.operand_count
									    && agg.first_operand + inst.immediate < m_fn.operands.size())
										iv = EvalValIv(
											m_fn.operands[agg.first_operand + inst.immediate], st);
								}
							}
							set_res_iv(iv);
						}
						break;
					case VerificationOperation::Convert:
						if (inst.result.IsValid())
						{
							const OptInterval src = EvalValIv(op(0), st);
							if (res_ty && res_ty->kind == VerificationTypeKind::Bool)
								set_res_iv(OptInterval::Range(0, 1));
							else if (!inst.in_wrapping)
								set_res_iv(src);
							else if (src.known && decl_res.known && src.lo >= decl_res.lo
							         && src.hi <= decl_res.hi)
								set_res_iv(src);
							else
								set_res_iv(decl_res);
						}
						break;
					case VerificationOperation::CheckedNegate:
					case VerificationOperation::WrappingNegate:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							OptInterval       out = decl_res;
							if (a.known)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedNeg128(a.hi, lo) && CheckedNeg128(a.lo, hi))
								{
									if (inst.operation == VerificationOperation::CheckedNegate
									    || (decl_res.known && lo >= decl_res.lo
									        && hi <= decl_res.hi))
										out = OptInterval::Range(lo, hi);
								}
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::WrappingAdd:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedAdd128(a.lo, b.lo, lo)
								    && CheckedAdd128(a.hi, b.hi, hi))
								{
									if (inst.operation == VerificationOperation::CheckedAdd
									    || (decl_res.known && lo >= decl_res.lo
									        && hi <= decl_res.hi))
										out = OptInterval::Range(lo, hi);
								}
							}
							// Exact integer midpoint identity: for `low + (high - low) / 2` with
							// `low <= high`, `low <= mid <= high` (and `mid < high` when `low < high`).
							if (inst.operation == VerificationOperation::CheckedAdd && a.known)
							{
								const ValueId rv = op(1);
								if (rv.IsValid() && rv.value < m_fn.values.size())
								{
									const InstructionId rd = m_fn.values[rv.value].definition;
									if (rd.IsValid() && rd.value < m_fn.instructions.size())
									{
										const VerificationInstruction& rdi =
											m_fn.instructions[rd.value];
										if (rdi.operation == VerificationOperation::Divide
										    && rdi.operand_count == 2
										    && rdi.first_operand + 1 < m_fn.operands.size())
										{
											const OptInterval div_k = EvalValIv(
												m_fn.operands[rdi.first_operand + 1], st);
											const ValueId sub_v = m_fn.operands[rdi.first_operand];
											if (div_k.known && div_k.lo == div_k.hi && div_k.lo >= 2
											    && sub_v.IsValid()
											    && sub_v.value < m_fn.values.size())
											{
												const InstructionId sd =
													m_fn.values[sub_v.value].definition;
												if (sd.IsValid()
												    && sd.value < m_fn.instructions.size())
												{
													const VerificationInstruction& sdi =
														m_fn.instructions[sd.value];
													if (sdi.operation
													        == VerificationOperation::CheckedSubtract
													    && sdi.operand_count == 2
													    && sdi.first_operand + 1
													           < m_fn.operands.size())
													{
														const ValueId hi_v =
															m_fn.operands[sdi.first_operand];
														const ValueId lo_v2 =
															m_fn.operands[sdi.first_operand + 1];
														const LinearForm lfa =
															ExtractLinearForm(op(0), st, false);
														const LinearForm lfl =
															ExtractLinearForm(lo_v2, st, false);
														const OptInterval hi_iv =
															EvalValIv(hi_v, st);
														if (lfa.valid && lfl.valid
														    && lfa.terms == lfl.terms
														    && lfa.constant == lfl.constant
														    && hi_iv.known && a.lo >= 0)
														{
															bool dummy = false;
															out = IntersectOptIv(
																out,
																OptInterval::Range(a.lo, hi_iv.hi),
																dummy);
														}
													}
												}
											}
										}
									}
								}
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::CheckedSubtract:
					case VerificationOperation::WrappingSubtract:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							const LinearForm  lfa = ExtractLinearForm(op(0), st, false);
							const LinearForm  lfb = ExtractLinearForm(op(1), st, false);
							if (lfa.valid && lfb.valid && lfa.terms == lfb.terms
							    && lfa.constant == lfb.constant)
							{
								out = OptInterval::Exact(0);
							}
							else if (a.known && b.known)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedSub128(a.lo, b.hi, lo)
								    && CheckedSub128(a.hi, b.lo, hi))
								{
									if (inst.operation == VerificationOperation::CheckedSubtract
									    || (decl_res.known && lo >= decl_res.lo
									        && hi <= decl_res.hi))
										out = OptInterval::Range(lo, hi);
								}
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::CheckedMultiply:
					case VerificationOperation::WrappingMultiply:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known)
							{
								const KernelInt128 av[2] = {a.lo, a.hi};
								const KernelInt128 bv[2] = {b.lo, b.hi};
								bool               ok    = true;
								KernelInt128       lo    = 0;
								KernelInt128       hi    = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										KernelInt128 p = 0;
										if (!CheckedMul128(av[i], bv[j], p))
											ok = false;
										else if (i == 0 && j == 0)
											lo = hi = p;
										else
										{
											lo = std::min(lo, p);
											hi = std::max(hi, p);
										}
									}
								if (ok
								    && (inst.operation == VerificationOperation::CheckedMultiply
								        || (decl_res.known && lo >= decl_res.lo
								            && hi <= decl_res.hi)))
									out = OptInterval::Range(lo, hi);
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::Divide:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known && (b.lo > 0 || b.hi < 0))
							{
								const KernelInt128 av[2] = {a.lo, a.hi};
								const KernelInt128 bv[2] = {b.lo, b.hi};
								bool               ok    = true;
								KernelInt128       lo    = 0;
								KernelInt128       hi    = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										if (bv[j] == 0 || (av[i] == kI128Min && bv[j] == -1))
										{
											ok = false;
											break;
										}
										const KernelInt128 q = av[i] / bv[j];
										if (i == 0 && j == 0)
											lo = hi = q;
										else
										{
											lo = std::min(lo, q);
											hi = std::max(hi, q);
										}
									}
								if (ok)
									out = OptInterval::Range(lo, hi);
							}
							set_res_iv(out);
							// Sound exact division bounds for non-negative numerator `a >= 0` and
							// positive constant divisor `k > 0`: `k * q <= a <= k * q + (k - 1)`.
							if (a.known && a.lo >= 0 && b.known && b.lo == b.hi && b.lo > 0
							    && b.lo <= 1024)
							{
								const LinearForm alf = ExtractLinearForm(op(0), st, true);
								if (alf.valid && alf.terms.size() <= 2)
								{
									const std::uint32_t q_aid = InternAtom(
										AtomKey{KernelIrVarKind::Value, inst.result.value});
									LinearForm kq;
									kq.valid = true;
									kq.terms = {{q_aid, b.lo}};
									KernelLinearConstraint c_lo;
									KernelLinearConstraint c_hi;
									if (MakeDiffLe(kq, alf, 0, c_lo))
										AddLinearFact(st, c_lo);
									if (MakeDiffLe(alf, kq, b.lo - 1, c_hi))
										AddLinearFact(st, c_hi);
								}
							}
						}
						break;
					case VerificationOperation::Remainder:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known && b.lo > 0)
							{
								if (a.lo == a.hi && b.lo == b.hi)
									out = OptInterval::Exact(a.lo % b.lo);
								else if (a.lo >= 0)
								{
									out = OptInterval::Range(0, std::min(a.hi, b.hi - 1));
									if (b.lo == b.hi)
									{
										if (auto ait = st.val_place_alias.find(op(0).value);
										    ait != st.val_place_alias.end())
											if (auto mit = st.place_mod.find(ait->second);
											    mit != st.place_mod.end()
											    && mit->second.first == b.lo)
												out = OptInterval::Exact(mit->second.second);
									}
								}
								else
									out = OptInterval::Range(-(b.hi - 1), b.hi - 1);
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::BitAnd:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known)
							{
								if (a.lo == a.hi && b.lo == b.hi && a.lo >= 0 && b.lo >= 0)
									out = OptInterval::Exact(static_cast<KernelInt128>(
										static_cast<KernelUInt128>(a.lo)
										& static_cast<KernelUInt128>(b.lo)));
								else if (a.lo >= 0 && b.lo >= 0)
									out = OptInterval::Range(0, std::min(a.hi, b.hi));
								else if (b.lo >= 0)
									out = OptInterval::Range(0, b.hi);
								else if (a.lo >= 0)
									out = OptInterval::Range(0, a.hi);
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::BitOr:
					case VerificationOperation::BitXor:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known && a.lo >= 0 && b.lo >= 0)
							{
								if (a.lo == a.hi && b.lo == b.hi)
								{
									const KernelUInt128 ua = static_cast<KernelUInt128>(a.lo);
									const KernelUInt128 ub = static_cast<KernelUInt128>(b.lo);
									out = OptInterval::Exact(static_cast<KernelInt128>(
										inst.operation == VerificationOperation::BitOr
											? (ua | ub)
											: (ua ^ ub)));
								}
								else
								{
									KernelUInt128 m =
										static_cast<KernelUInt128>(std::max(a.hi, b.hi));
									KernelUInt128 mask = 0;
									while (m > 0 && mask < static_cast<KernelUInt128>(kI128Max))
									{
										mask = (mask << 1u) | 1u;
										m >>= 1u;
									}
									out = OptInterval::Range(
										0,
										static_cast<KernelInt128>(std::min(
											mask, static_cast<KernelUInt128>(kI128Max))));
								}
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::CheckedShiftLeft:
					case VerificationOperation::WrappingShiftLeft:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known && b.lo >= 0 && b.hi < 127)
							{
								const KernelInt128 av[2] = {a.lo, a.hi};
								const KernelInt128 sv[2] = {b.lo, b.hi};
								bool               ok    = true;
								KernelInt128       lo    = 0;
								KernelInt128       hi    = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										const KernelInt128 f = static_cast<KernelInt128>(
											KernelUInt128{1} << static_cast<unsigned>(sv[j]));
										KernelInt128 p = 0;
										if (!CheckedMul128(av[i], f, p))
											ok = false;
										else if (i == 0 && j == 0)
											lo = hi = p;
										else
										{
											lo = std::min(lo, p);
											hi = std::max(hi, p);
										}
									}
								if (ok
								    && (inst.operation == VerificationOperation::CheckedShiftLeft
								        || (decl_res.known && lo >= decl_res.lo
								            && hi <= decl_res.hi)))
									out = OptInterval::Range(lo, hi);
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::ShiftRight:
						if (inst.result.IsValid())
						{
							const OptInterval a   = EvalValIv(op(0), st);
							const OptInterval b   = EvalValIv(op(1), st);
							OptInterval       out = decl_res;
							if (a.known && b.known && a.lo >= 0 && b.lo >= 0 && b.hi < 127)
							{
								const KernelInt128 lo = static_cast<KernelInt128>(
									static_cast<KernelUInt128>(a.lo)
									>> static_cast<unsigned>(b.hi));
								const KernelInt128 hi = static_cast<KernelInt128>(
									static_cast<KernelUInt128>(a.hi)
									>> static_cast<unsigned>(b.lo));
								out = OptInterval::Range(lo, hi);
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::CountTrailingZeros:
					case VerificationOperation::CountLeadingZeros:
					case VerificationOperation::PopCount:
						if (inst.result.IsValid())
						{
							std::uint32_t bw = 64;
							const ValueId v0 = op(0);
							if (v0.IsValid() && v0.value < m_fn.values.size())
							{
								const VerificationTypeId t0 = m_fn.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size()
								    && m_module.types[t0.value].bit_width > 0)
									bw = m_module.types[t0.value].bit_width;
							}
							set_res_iv(OptInterval::Range(0, static_cast<KernelInt128>(bw)));
						}
						break;
					case VerificationOperation::AddWithCarry:
					case VerificationOperation::SubWithBorrow:
						if (inst.result.IsValid())
							set_res_iv(inst.immediate == 1 ? OptInterval::Range(0, 1) : decl_res);
						break;
					case VerificationOperation::SimdMismatch16:
						set_res_iv(OptInterval::Range(0, 16));
						break;
					case VerificationOperation::VectorWidenLo:
					case VerificationOperation::VectorWidenHi:
					case VerificationOperation::VectorSplat:
					case VerificationOperation::VectorExtract:
					case VerificationOperation::VectorHorizontalMin:
					case VerificationOperation::VectorHorizontalMax:
					case VerificationOperation::VectorCast:
						if (inst.result.IsValid())
						{
							if (inst.operation == VerificationOperation::VectorWidenLo
							    || inst.operation == VerificationOperation::VectorWidenHi
							    || inst.operation == VerificationOperation::VectorSplat
							    || inst.operation == VerificationOperation::VectorExtract
							    || inst.operation == VerificationOperation::VectorHorizontalMin
							    || inst.operation == VerificationOperation::VectorHorizontalMax)
								set_res_iv(EvalValIv(op(0), st));
							else
							{
								const OptInterval src_iv = EvalValIv(op(0), st);
								if (src_iv.known && !inst.in_wrapping)
									set_res_iv(src_iv);
								else
									set_res_iv(decl_res);
								const IrFloatBounds src_f = EvalFloat(op(0), st);
								if (src_f.finite || src_f.has_lo || src_f.has_hi)
									st.val_float[inst.result.value] = src_f;
							}
						}
						break;
					case VerificationOperation::VectorHorizontalSumWide:
						if (inst.result.IsValid())
						{
							const ValueId     v0 = op(0);
							const OptInterval li = EvalValIv(v0, st);
							std::uint64_t     lanes = 0;
							if (v0.IsValid() && v0.value < m_fn.values.size())
							{
								const VerificationTypeId t0 = m_fn.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size())
									lanes = m_module.types[t0.value].array_length;
							}
							if (li.known && lanes > 0)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedMul128(li.lo, static_cast<KernelInt128>(lanes), lo)
								    && CheckedMul128(li.hi, static_cast<KernelInt128>(lanes), hi))
									set_res_iv(OptInterval::Range(lo, hi));
								else
									set_res_iv(decl_res);
							}
							else
								set_res_iv(decl_res);
						}
						break;
					case VerificationOperation::VectorConstruct:
						if (inst.result.IsValid() && inst.operand_count >= 1)
						{
							OptInterval j = EvalValIv(op(0), st);
							for (std::uint32_t k = 1; k < inst.operand_count; ++k)
								j = JoinOptIv(j, EvalValIv(op(k), st));
							set_res_iv(j);
						}
						break;
					case VerificationOperation::VectorInsert:
						if (inst.result.IsValid() && inst.operand_count >= 3)
							set_res_iv(JoinOptIv(EvalValIv(op(0), st), EvalValIv(op(2), st)));
						break;
					case VerificationOperation::VectorSelect:
						if (inst.result.IsValid() && inst.operand_count >= 3)
							set_res_iv(JoinOptIv(EvalValIv(op(1), st), EvalValIv(op(2), st)));
						break;
					case VerificationOperation::VectorMoveMask:
						if (inst.result.IsValid())
						{
							std::uint64_t lanes = 64;
							const ValueId v0    = op(0);
							if (v0.IsValid() && v0.value < m_fn.values.size())
							{
								const VerificationTypeId t0 = m_fn.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size())
									lanes = m_module.types[t0.value].array_length;
							}
							const KernelInt128 hi =
								lanes >= 64
									? static_cast<KernelInt128>(kU64Max)
									: static_cast<KernelInt128>((std::uint64_t{1} << lanes) - 1u);
							set_res_iv(OptInterval::Range(0, hi));
						}
						break;
					case VerificationOperation::VectorSad:
						if (inst.result.IsValid())
						{
							std::uint64_t lanes = 64;
							const ValueId v0    = op(0);
							if (v0.IsValid() && v0.value < m_fn.values.size())
							{
								const VerificationTypeId t0 = m_fn.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size())
									lanes = m_module.types[t0.value].array_length;
							}
							set_res_iv(OptInterval::Range(0, static_cast<KernelInt128>(lanes) * 255));
						}
						break;
					case VerificationOperation::VectorDot:
						if (inst.result.IsValid())
							set_res_iv(inst.immediate == 2 ? OptInterval::Range(0, 260100)
							                               : decl_res);
						break;
					case VerificationOperation::FloatingConvert:
					case VerificationOperation::FloatingTrunc:
					case VerificationOperation::FloatingFloor:
					case VerificationOperation::FloatingCeil:
					case VerificationOperation::FloatingRound:
					case VerificationOperation::FloatingNegate:
						if (inst.result.IsValid())
						{
							const IrFloatBounds src = EvalFloat(op(0), st);
							const std::uint32_t bw =
								(res_ty && res_ty->bit_width > 0) ? res_ty->bit_width : 64u;
							IrFloatBounds out;
							if (src.finite && src.has_lo && src.has_hi)
							{
								double lo = src.lo;
								double hi = src.hi;
								switch (inst.operation)
								{
									case VerificationOperation::FloatingTrunc:
										lo = std::trunc(lo);
										hi = std::trunc(hi);
										break;
									case VerificationOperation::FloatingFloor:
										lo = std::floor(lo);
										hi = std::floor(hi);
										break;
									case VerificationOperation::FloatingCeil:
										lo = std::ceil(lo);
										hi = std::ceil(hi);
										break;
									case VerificationOperation::FloatingRound:
										lo = std::round(lo);
										hi = std::round(hi);
										break;
									case VerificationOperation::FloatingNegate:
										{
											const double nlo = -hi;
											const double nhi = -lo;
											lo               = nlo;
											hi               = nhi;
											break;
										}
									case VerificationOperation::FloatingConvert:
										if (bw == 32)
										{
											float flo = static_cast<float>(lo);
											if (std::isfinite(flo)
											    && static_cast<double>(flo) > lo)
												flo = std::nextafterf(
													flo, -std::numeric_limits<float>::infinity());
											float fhi = static_cast<float>(hi);
											if (std::isfinite(fhi)
											    && static_cast<double>(fhi) < hi)
												fhi = std::nextafterf(
													fhi, std::numeric_limits<float>::infinity());
											lo = static_cast<double>(flo);
											hi = static_cast<double>(fhi);
										}
										break;
									default: break;
								}
								if (std::isfinite(lo) && std::isfinite(hi))
								{
									out.finite = true;
									out.has_lo = true;
									out.has_hi = true;
									out.lo     = lo;
									out.hi     = hi;
								}
							}
							else if (inst.operation == VerificationOperation::FloatingConvert)
							{
								const OptInterval iiv = EvalValIv(op(0), st);
								if (iiv.known)
								{
									double lo = static_cast<double>(iiv.lo);
									double hi = static_cast<double>(iiv.hi);
									const KernelInt128 exact_lim =
										(bw == 32) ? static_cast<KernelInt128>(1ULL << 24)
										           : static_cast<KernelInt128>(1ULL << 53);
									if (iiv.lo < -exact_lim || iiv.lo > exact_lim)
										lo = KernelStepFloatDown(lo, bw);
									if (iiv.hi < -exact_lim || iiv.hi > exact_lim)
										hi = KernelStepFloatUp(hi, bw);
									if (iiv.lo >= 0 && lo < 0.0)
										lo = 0.0;
									if (std::isfinite(lo) && std::isfinite(hi))
									{
										out.finite = true;
										out.has_lo = true;
										out.has_hi = true;
										out.lo     = lo;
										out.hi     = hi;
									}
								}
							}
							if (out.finite || out.has_lo || out.has_hi)
								st.val_float[inst.result.value] = out;
						}
						break;
					case VerificationOperation::FloatingAdd:
					case VerificationOperation::FloatingSubtract:
					case VerificationOperation::FloatingMultiply:
					case VerificationOperation::FloatingDivide:
						if (inst.result.IsValid())
						{
							const IrFloatBounds a = EvalFloat(op(0), st);
							const IrFloatBounds b = EvalFloat(op(1), st);
							const std::uint32_t bw =
								(res_ty && res_ty->bit_width > 0) ? res_ty->bit_width : 64u;
							if (a.finite && a.has_lo && a.has_hi && b.finite && b.has_lo
							    && b.has_hi)
							{
								double lo = 0.0;
								double hi = 0.0;
								bool   ok = false;
								if (inst.operation == VerificationOperation::FloatingAdd)
								{
									lo = KernelStepFloatDown(a.lo + b.lo, bw);
									if (a.lo >= 0.0 && b.lo >= 0.0 && lo < 0.0)
										lo = 0.0;
									hi = KernelStepFloatUp(a.hi + b.hi, bw);
									if (a.hi <= 0.0 && b.hi <= 0.0 && hi > 0.0)
										hi = 0.0;
									ok = std::isfinite(lo) && std::isfinite(hi);
								}
								else if (inst.operation == VerificationOperation::FloatingSubtract)
								{
									lo = KernelStepFloatDown(a.lo - b.hi, bw);
									hi = KernelStepFloatUp(a.hi - b.lo, bw);
									ok = std::isfinite(lo) && std::isfinite(hi);
								}
								else if (inst.operation == VerificationOperation::FloatingMultiply)
								{
									const double p[4] = {
										a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
									lo = KernelStepFloatDown(
										std::min({p[0], p[1], p[2], p[3]}), bw);
									if (a.lo >= 0.0 && b.lo >= 0.0 && lo < 0.0)
										lo = 0.0;
									hi = KernelStepFloatUp(
										std::max({p[0], p[1], p[2], p[3]}), bw);
									ok = std::isfinite(lo) && std::isfinite(hi);
								}
								else if (inst.operation == VerificationOperation::FloatingDivide
								         && (b.lo > 0.0 || b.hi < 0.0))
								{
									const double q[4] = {
										a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi};
									lo = KernelStepFloatDown(
										std::min({q[0], q[1], q[2], q[3]}), bw);
									if (a.lo >= 0.0 && b.lo > 0.0 && lo < 0.0)
										lo = 0.0;
									hi = KernelStepFloatUp(
										std::max({q[0], q[1], q[2], q[3]}), bw);
									ok = std::isfinite(lo) && std::isfinite(hi);
								}
								if (ok)
									st.val_float[inst.result.value] =
										IrFloatBounds{true, true, true, lo, hi};
							}
						}
						break;
					case VerificationOperation::FloatToInt:
						if (inst.result.IsValid())
						{
							const IrFloatBounds f   = EvalFloat(op(0), st);
							OptInterval         out = decl_res;
							if (f.finite && f.has_lo && f.has_hi)
							{
								const double rlo = std::trunc(f.lo);
								const double rhi = std::trunc(f.hi);
								if (res_ty && res_ty->kind == VerificationTypeKind::Integer
								    && FloatEndpointFitsInteger(
										rlo, res_ty->bit_width, res_ty->is_signed)
								    && FloatEndpointFitsInteger(
										rhi, res_ty->bit_width, res_ty->is_signed))
									out = OptInterval::Range(
										static_cast<KernelInt128>(rlo),
										static_cast<KernelInt128>(rhi));
							}
							set_res_iv(out);
						}
						break;
					case VerificationOperation::Call:
					case VerificationOperation::SpecCall:
					case VerificationOperation::LemmaCall:
						{
							for (std::uint32_t k = 0; k < inst.effect_count; ++k)
							{
								const std::uint32_t eidx = inst.first_effect + k;
								if (eidx >= m_fn.effects.size())
									continue;
								const VerificationEffect& ef = m_fn.effects[eidx];
								if (ef.kind == VerificationEffectKind::WritePlace)
									InvalidatePlace(ef.place, st);
								else if (ef.kind == VerificationEffectKind::WriteRegion)
									InvalidateRegion(ef.region, st);
								else if (ef.kind == VerificationEffectKind::UnknownWrite)
									InvalidateUnknownWrite(st);
							}
							if (inst.result.IsValid())
								set_res_iv(decl_res);
							if (inst.callee.IsValid()
							    && inst.callee.value < m_module.functions.size())
							{
								ApplyCalleeEnsures(
									m_module.functions[inst.callee.value], inst, st);
							}
							break;
						}
					case VerificationOperation::Assume:
					case VerificationOperation::Assert:
					case VerificationOperation::LoopInvariant:
					case VerificationOperation::StructInvariant:
					case VerificationOperation::RefinementCheck:
						RefineCond(op(0), true, st, pred_states);
						break;
					case VerificationOperation::Phi:
						if (inst.result.IsValid() && st.val_iv.count(inst.result.value) == 0)
							set_res_iv(decl_res);
						break;
					default:
						if (inst.result.IsValid())
							set_res_iv(decl_res);
						break;
				}
			}

			static const VerificationInstruction* FindCalleeAssume(
				const VerificationFunction& callee,
				std::uint32_t               clause_index
			)
			{
				std::uint32_t seen = 0;
				for (const VerificationInstruction& ci: callee.instructions)
				{
					if (ci.operation == VerificationOperation::Assume)
					{
						if (seen == clause_index)
							return &ci;
						++seen;
					}
				}
				return nullptr;
			}

			std::unordered_map<std::uint32_t, ValueId> BuildCalleeParamMap(
				const VerificationFunction&    callee,
				const VerificationInstruction& call_inst
			) const
			{
				std::unordered_map<std::uint32_t, ValueId> m;
				std::uint32_t                              arg_idx = 0;
				for (const VerificationSymbol& sym: callee.symbols)
				{
					if (sym.kind != VerificationSymbolKind::Parameter)
						continue;
					if (arg_idx < call_inst.operand_count
					    && call_inst.first_operand + arg_idx < m_fn.operands.size()
					    && sym.place.IsValid())
						m[sym.place.value] = m_fn.operands[call_inst.first_operand + arg_idx];
					++arg_idx;
				}
				return m;
			}

			PlaceId ResolveCalleePlaceInCaller(
				const VerificationFunction&                       callee,
				PlaceId                                           callee_place,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				unsigned                                          depth = 0
			) const
			{
				if (depth > 8 || !callee_place.IsValid()
				    || callee_place.value >= callee.places.size())
					return PlaceId::Invalid();
				auto arg_val_to_place = [&](ValueId av) -> PlaceId
				{
					if (!av.IsValid() || av.value >= m_fn.values.size())
						return PlaceId::Invalid();
					const InstructionId ad = m_fn.values[av.value].definition;
					if (ad.IsValid() && ad.value < m_fn.instructions.size())
					{
						const VerificationInstruction& ai = m_fn.instructions[ad.value];
						if ((ai.operation == VerificationOperation::Load
						     || ai.operation == VerificationOperation::Parameter)
						    && ai.place.IsValid())
							return ai.place;
					}
					return PlaceId::Invalid();
				};
				if (auto it = param_map.find(callee_place.value); it != param_map.end())
					return arg_val_to_place(it->second);
				const VerificationPlace& fp = callee.places[callee_place.value];
				if (fp.parent.IsValid())
				{
					const PlaceId caller_parent =
						ResolveCalleePlaceInCaller(callee, fp.parent, param_map, depth + 1);
					if (caller_parent.IsValid())
					{
						for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
							if (m_fn.places[pi].parent == caller_parent
							    && m_fn.places[pi].field_index == fp.field_index)
								return PlaceId::FromIndex(pi);
					}
				}
				return PlaceId::Invalid();
			}

			LinearForm ExtractCalleeLinearForm(
				const VerificationFunction&                       callee,
				ValueId                                           x,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				const IrState&                                    caller_st,
				bool                                              allow_intern,
				ValueId                                           call_result = ValueId::Invalid(),
				unsigned                                          depth       = 0,
				bool                                              post_call   = false
			) const
			{
				LinearForm out;
				if (depth > 16 || !x.IsValid() || x.value >= callee.values.size())
					return out;
				const InstructionId xd = callee.values[x.value].definition;
				if (!xd.IsValid() || xd.value >= callee.instructions.size())
					return out;
				const VerificationInstruction& xi = callee.instructions[xd.value];
				auto cop = [&](std::uint32_t i) -> ValueId
				{
					return (i < xi.operand_count && xi.first_operand + i < callee.operands.size())
					         ? callee.operands[xi.first_operand + i]
					         : ValueId::Invalid();
				};
				switch (xi.operation)
				{
					case VerificationOperation::IntegerConstant:
						out.valid    = true;
						out.constant = xi.immediate_negative
						                 ? -static_cast<KernelInt128>(xi.immediate)
						                 : static_cast<KernelInt128>(xi.immediate);
						return out;
					case VerificationOperation::BoolConstant:
						out.valid    = true;
						out.constant = xi.immediate != 0 ? 1 : 0;
						return out;
					case VerificationOperation::ReturnResult:
						if (call_result.IsValid())
							return const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
								call_result, caller_st, allow_intern);
						return out;
					case VerificationOperation::Declassify:
						return ExtractCalleeLinearForm(
							callee, cop(0), param_map, caller_st, allow_intern, call_result,
							depth + 1, post_call);
					case VerificationOperation::Convert:
						if (!xi.in_wrapping && xi.type.IsValid()
						    && xi.type.value < m_module.types.size()
						    && m_module.types[xi.type.value].kind != VerificationTypeKind::Bool)
							return ExtractCalleeLinearForm(
								callee, cop(0), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
						return out;
					case VerificationOperation::Load:
					case VerificationOperation::Parameter:
						if (xi.place.IsValid())
						{
							// Resolve `old(param)` (`EntrySnapshot`) to the PRE-CALL caller argument
							// value (never to the post-call mutated place!).
							if (xi.place.value < callee.places.size())
							{
								const VerificationPlace& cpl = callee.places[xi.place.value];
								if (cpl.symbol.IsValid()
								    && cpl.symbol.value < callee.symbols.size())
								{
									const VerificationSymbol& csym =
										callee.symbols[cpl.symbol.value];
									if (csym.kind == VerificationSymbolKind::EntrySnapshot
									    && csym.snapshot_of.IsValid())
									{
										if (auto it = param_map.find(csym.snapshot_of.value);
										    it != param_map.end())
											return const_cast<IrProvenanceAnalyzer*>(this)
												->ExtractLinearForm(
													it->second, caller_st, allow_intern);
									}
								}
							}
							if (post_call)
							{
								const PlaceId cp =
									ResolveCalleePlaceInCaller(callee, xi.place, param_map);
								if (cp.IsValid())
								{
									const std::uint32_t ccp = CanonicalPlace(cp.value, caller_st);
									const AtomKey       ak{KernelIrVarKind::Place, ccp};
									if (allow_intern)
									{
										out.valid = true;
										out.terms.emplace_back(InternAtom(ak), 1);
										return out;
									}
									if (auto aid = FindAtom(ak))
									{
										out.valid = true;
										out.terms.emplace_back(*aid, 1);
										return out;
									}
								}
							}
							if (auto it = param_map.find(xi.place.value); it != param_map.end())
								return const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
									it->second, caller_st, allow_intern);
							const PlaceId cp =
								ResolveCalleePlaceInCaller(callee, xi.place, param_map);
							if (cp.IsValid())
							{
								const std::uint32_t ccp = CanonicalPlace(cp.value, caller_st);
								const AtomKey       ak{KernelIrVarKind::Place, ccp};
								if (allow_intern)
								{
									out.valid = true;
									out.terms.emplace_back(InternAtom(ak), 1);
									return out;
								}
								if (auto aid = FindAtom(ak))
								{
									out.valid = true;
									out.terms.emplace_back(*aid, 1);
									return out;
								}
							}
						}
						return out;
					case VerificationOperation::Length:
						{
							const ValueId s = cop(0);
							if (s.IsValid() && s.value < callee.values.size())
							{
								const VerificationTypeId stid = callee.values[s.value].type;
								if (stid.IsValid() && stid.value < m_module.types.size()
								    && m_module.types[stid.value].kind
								           == VerificationTypeKind::Array)
								{
									out.valid    = true;
									out.constant = static_cast<KernelInt128>(
										m_module.types[stid.value].array_length);
									return out;
								}
								const InstructionId sd = callee.values[s.value].definition;
								if (sd.IsValid() && sd.value < callee.instructions.size())
								{
									const VerificationInstruction& si =
										callee.instructions[sd.value];
									if ((si.operation == VerificationOperation::Load
									     || si.operation == VerificationOperation::Parameter)
									    && si.place.IsValid())
									{
										if (auto it = param_map.find(si.place.value);
										    it != param_map.end())
										{
											if (ExtractLenLinearFormConst(
													it->second, caller_st, out, allow_intern))
												return out;
										}
										const PlaceId cp = ResolveCalleePlaceInCaller(
											callee, si.place, param_map);
										if (cp.IsValid())
										{
											const AtomKey ak{
												KernelIrVarKind::PlaceLength, cp.value};
											if (allow_intern)
											{
												out.valid = true;
												out.terms.emplace_back(InternAtom(ak), 1);
												return out;
											}
											if (auto aid = FindAtom(ak))
											{
												out.valid = true;
												out.terms.emplace_back(*aid, 1);
												return out;
											}
										}
									}
								}
							}
							return out;
						}
					case VerificationOperation::CheckedNegate:
						{
							LinearForm a = ExtractCalleeLinearForm(
								callee, cop(0), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
							if (!a.valid)
								return out;
							KernelInt128 nc = 0;
							if (!CheckedNeg128(a.constant, nc))
								return out;
							a.constant = nc;
							for (auto& [aid, c]: a.terms)
							{
								KernelInt128 neg = 0;
								if (!CheckedNeg128(c, neg))
									return out;
								c = neg;
							}
							return a;
						}
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::CheckedSubtract:
						{
							LinearForm a = ExtractCalleeLinearForm(
								callee, cop(0), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
							LinearForm b = ExtractCalleeLinearForm(
								callee, cop(1), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
							if (!a.valid || !b.valid)
								return out;
							const bool is_sub =
								xi.operation == VerificationOperation::CheckedSubtract;
							KernelInt128 csum = 0;
							if (is_sub ? !CheckedSub128(a.constant, b.constant, csum)
							           : !CheckedAdd128(a.constant, b.constant, csum))
								return out;
							a.constant = csum;
							for (const auto& [aid, c]: b.terms)
							{
								KernelInt128 sc = c;
								if (is_sub && !CheckedNeg128(c, sc))
									return out;
								a.terms.emplace_back(aid, sc);
							}
							return a;
						}
					case VerificationOperation::CheckedMultiply:
						{
							LinearForm a = ExtractCalleeLinearForm(
								callee, cop(0), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
							LinearForm b = ExtractCalleeLinearForm(
								callee, cop(1), param_map, caller_st, allow_intern, call_result,
								depth + 1, post_call);
							if (!a.valid || !b.valid)
								return out;
							if (a.terms.empty())
								std::swap(a, b);
							if (b.terms.empty())
							{
								const KernelInt128 k  = b.constant;
								KernelInt128       nc = 0;
								if (!CheckedMul128(a.constant, k, nc))
									return out;
								a.constant = nc;
								for (auto& [aid, c]: a.terms)
								{
									KernelInt128 p = 0;
									if (!CheckedMul128(c, k, p))
										return out;
									c = p;
								}
								return a;
							}
							return out;
						}
					default: return out;
				}
			}

			OptInterval EvalCalleeExprIv(
				const VerificationFunction&                       callee,
				ValueId                                           v,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				const IrState&                                    caller_st,
				unsigned                                          depth,
				ValueId                                           call_result = ValueId::Invalid()
			) const
			{
				if (depth > 64 || !v.IsValid() || v.value >= callee.values.size())
					return OptInterval::Unknown();
				const InstructionId def_id = callee.values[v.value].definition;
				if (!def_id.IsValid() || def_id.value >= callee.instructions.size())
					return KernelDeclaredInterval(m_module, callee.values[v.value].type);
				const VerificationInstruction& def = callee.instructions[def_id.value];
				auto cop = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < callee.operands.size())
					         ? callee.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				switch (def.operation)
				{
					case VerificationOperation::IntegerConstant:
						return OptInterval::Exact(
							def.immediate_negative ? -static_cast<KernelInt128>(def.immediate)
							                       : static_cast<KernelInt128>(def.immediate));
					case VerificationOperation::BoolConstant:
						return OptInterval::Exact(def.immediate != 0 ? 1 : 0);
					case VerificationOperation::ReturnResult:
						return call_result.IsValid() ? EvalValIv(call_result, caller_st)
						                             : OptInterval::Unknown();
					case VerificationOperation::Parameter:
					case VerificationOperation::Load:
						if (def.place.IsValid())
						{
							if (def.place.value < callee.places.size())
							{
								const VerificationPlace& cpl = callee.places[def.place.value];
								if (cpl.symbol.IsValid()
								    && cpl.symbol.value < callee.symbols.size())
								{
									const VerificationSymbol& csym =
										callee.symbols[cpl.symbol.value];
									if (csym.kind == VerificationSymbolKind::EntrySnapshot
									    && csym.snapshot_of.IsValid())
									{
										if (auto it = param_map.find(csym.snapshot_of.value);
										    it != param_map.end())
											return EvalValIv(it->second, caller_st);
									}
								}
							}
							if (auto it = param_map.find(def.place.value); it != param_map.end())
								return EvalValIv(it->second, caller_st);
							const PlaceId cp =
								ResolveCalleePlaceInCaller(callee, def.place, param_map);
							if (cp.IsValid())
								return EvalPlaceIv(cp, caller_st);
						}
						return KernelDeclaredInterval(m_module, def.type);
					case VerificationOperation::Length:
						{
							const ValueId s = cop(0);
							if (s.IsValid() && s.value < callee.values.size())
							{
								const InstructionId sd = callee.values[s.value].definition;
								if (sd.IsValid() && sd.value < callee.instructions.size())
								{
									const VerificationInstruction& si =
										callee.instructions[sd.value];
									if ((si.operation == VerificationOperation::Load
									     || si.operation == VerificationOperation::Parameter)
									    && si.place.IsValid())
									{
										if (auto it = param_map.find(si.place.value);
										    it != param_map.end())
											return EvalLenIv(it->second, caller_st);
										const PlaceId cp = ResolveCalleePlaceInCaller(
											callee, si.place, param_map);
										if (cp.IsValid())
											return EvalPlaceLenIv(cp, caller_st);
									}
								}
							}
							return OptInterval::Range(0, static_cast<KernelInt128>(kU64Max));
						}
					case VerificationOperation::Declassify:
					case VerificationOperation::Convert:
						if (!def.in_wrapping)
							return EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
						return KernelDeclaredInterval(m_module, def.type);
					case VerificationOperation::CheckedAdd:
					case VerificationOperation::CheckedSubtract:
					case VerificationOperation::CheckedMultiply:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							if (!a.known || !b.known)
								return KernelDeclaredInterval(m_module, def.type);
							if (def.operation == VerificationOperation::CheckedAdd)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedAdd128(a.lo, b.lo, lo)
								    && CheckedAdd128(a.hi, b.hi, hi))
									return OptInterval::Range(lo, hi);
							}
							else if (def.operation == VerificationOperation::CheckedSubtract)
							{
								KernelInt128 lo = 0;
								KernelInt128 hi = 0;
								if (CheckedSub128(a.lo, b.hi, lo)
								    && CheckedSub128(a.hi, b.lo, hi))
									return OptInterval::Range(lo, hi);
							}
							else
							{
								const KernelInt128 av[2] = {a.lo, a.hi};
								const KernelInt128 bv[2] = {b.lo, b.hi};
								bool               ok    = true;
								KernelInt128       lo    = 0;
								KernelInt128       hi    = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										KernelInt128 p = 0;
										if (!CheckedMul128(av[i], bv[j], p))
											ok = false;
										else if (i == 0 && j == 0)
											lo = hi = p;
										else
										{
											lo = std::min(lo, p);
											hi = std::max(hi, p);
										}
									}
								if (ok)
									return OptInterval::Range(lo, hi);
							}
							return KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::Divide:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							if (a.known && b.known && (b.lo > 0 || b.hi < 0))
							{
								const KernelInt128 av[2] = {a.lo, a.hi};
								const KernelInt128 bv[2] = {b.lo, b.hi};
								bool               ok    = true;
								KernelInt128       lo    = 0;
								KernelInt128       hi    = 0;
								for (int i = 0; i < 2 && ok; ++i)
									for (int j = 0; j < 2 && ok; ++j)
									{
										if (bv[j] == 0 || (av[i] == kI128Min && bv[j] == -1))
										{
											ok = false;
											break;
										}
										const KernelInt128 q = av[i] / bv[j];
										if (i == 0 && j == 0)
											lo = hi = q;
										else
										{
											lo = std::min(lo, q);
											hi = std::max(hi, q);
										}
									}
								if (ok)
									return OptInterval::Range(lo, hi);
							}
							return KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::LogicalNot:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							if (a.known && a.lo == a.hi)
								return OptInterval::Exact(a.lo == 0 ? 1 : 0);
							return OptInterval::Range(0, 1);
						}
					case VerificationOperation::Equal:
					case VerificationOperation::NotEqual:
					case VerificationOperation::Less:
					case VerificationOperation::LessEqual:
					case VerificationOperation::Greater:
					case VerificationOperation::GreaterEqual:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							if (a.known && b.known)
							{
								switch (def.operation)
								{
									case VerificationOperation::Equal:
										if (a.lo == a.hi && b.lo == b.hi)
											return OptInterval::Exact(a.lo == b.lo ? 1 : 0);
										if (a.hi < b.lo || b.hi < a.lo)
											return OptInterval::Exact(0);
										break;
									case VerificationOperation::NotEqual:
										if (a.lo == a.hi && b.lo == b.hi)
											return OptInterval::Exact(a.lo != b.lo ? 1 : 0);
										if (a.hi < b.lo || b.hi < a.lo)
											return OptInterval::Exact(1);
										break;
									case VerificationOperation::Less:
										if (a.hi < b.lo)
											return OptInterval::Exact(1);
										if (a.lo >= b.hi)
											return OptInterval::Exact(0);
										break;
									case VerificationOperation::LessEqual:
										if (a.hi <= b.lo)
											return OptInterval::Exact(1);
										if (a.lo > b.hi)
											return OptInterval::Exact(0);
										break;
									case VerificationOperation::Greater:
										if (a.lo > b.hi)
											return OptInterval::Exact(1);
										if (a.hi <= b.lo)
											return OptInterval::Exact(0);
										break;
									case VerificationOperation::GreaterEqual:
										if (a.lo >= b.hi)
											return OptInterval::Exact(1);
										if (a.hi < b.lo)
											return OptInterval::Exact(0);
										break;
									default: break;
								}
							}
							return OptInterval::Range(0, 1);
						}
					default:
						return KernelDeclaredInterval(m_module, def.type);
				}
			}

			void ApplyCalleeEnsures(
				const VerificationFunction&    callee,
				const VerificationInstruction& call_inst,
				IrState&                       caller_st
			)
			{
				const auto param_map = BuildCalleeParamMap(callee, call_inst);
				// For same-module non-opaque pure helper functions (including `spec`),
				// evaluate single-block or 2-branch pure return summaries directly!
				if ((!callee.has_explicit_ensures || callee.is_spec) && !callee.is_imported
				    && !callee.is_extern && callee.entry.IsValid()
				    && callee.entry.value < callee.blocks.size() && call_inst.result.IsValid())
				{
					const VerificationBlock& eb = callee.blocks[callee.entry.value];
					auto resolve_ret_block = [&](BlockId start) -> const VerificationBlock*
					{
						BlockId cur = start;
						for (unsigned hop = 0; hop < 4; ++hop)
						{
							if (!cur.IsValid() || cur.value >= callee.blocks.size())
								return nullptr;
							const VerificationBlock& blk = callee.blocks[cur.value];
							if (blk.terminator.kind == VerificationTerminatorKind::Return)
								return &blk;
							if (blk.terminator.kind == VerificationTerminatorKind::Jump
							    && !blk.first_instruction.IsValid()
							    && blk.terminator.edge_count == 1
							    && blk.terminator.first_edge < callee.edges.size())
							{
								cur = callee.edges[blk.terminator.first_edge].to;
								continue;
							}
							return nullptr;
						}
						return nullptr;
					};
					if (eb.terminator.kind == VerificationTerminatorKind::Return
					    && eb.terminator.value.IsValid())
					{
						const OptInterval spec_iv = EvalCalleeExprIv(
							callee, eb.terminator.value, param_map, caller_st, 0);
						if (spec_iv.known)
							TightenValAndAlias(call_inst.result, spec_iv, caller_st);
						// Recognize pure single-block `((param + bias) / d) * m` (e.g.
						// `encoded_capacity` / `decoded_capacity`) and soundly emit
						// `m * arg - d * ret <= m * (d - 1 - bias)` plus a `ScaledDivRel`!
						const ValueId rv = eb.terminator.value;
						if (rv.value < callee.values.size())
						{
							const InstructionId rd = callee.values[rv.value].definition;
							if (rd.IsValid() && rd.value < callee.instructions.size())
							{
								const VerificationInstruction& mul_i = callee.instructions[rd.value];
								if (mul_i.operation == VerificationOperation::CheckedMultiply
								    && mul_i.operand_count == 2
								    && mul_i.first_operand + 1 < callee.operands.size())
								{
									ValueId     div_v = callee.operands[mul_i.first_operand];
									ValueId     m_v   = callee.operands[mul_i.first_operand + 1];
									OptInterval m_iv  = EvalCalleeExprIv(
										callee, m_v, param_map, caller_st, 0);
									if (!m_iv.known || m_iv.lo != m_iv.hi)
									{
										std::swap(div_v, m_v);
										m_iv = EvalCalleeExprIv(
											callee, m_v, param_map, caller_st, 0);
									}
									if (m_iv.known && m_iv.lo == m_iv.hi && m_iv.lo > 0
									    && div_v.IsValid() && div_v.value < callee.values.size())
									{
										const InstructionId dd =
											callee.values[div_v.value].definition;
										if (dd.IsValid() && dd.value < callee.instructions.size())
										{
											const VerificationInstruction& div_i =
												callee.instructions[dd.value];
											if (div_i.operation == VerificationOperation::Divide
											    && div_i.operand_count == 2
											    && div_i.first_operand + 1 < callee.operands.size())
											{
												const ValueId num_v =
													callee.operands[div_i.first_operand];
												const OptInterval d_iv = EvalCalleeExprIv(
													callee,
													callee.operands[div_i.first_operand + 1],
													param_map,
													caller_st,
													0);
												if (d_iv.known && d_iv.lo == d_iv.hi && d_iv.lo > 0)
												{
													const KernelInt128 d    = d_iv.lo;
													const KernelInt128 m    = m_iv.lo;
													KernelInt128       bias = 0;
													ValueId            p_v  = num_v;
													if (p_v.IsValid()
													    && p_v.value < callee.values.size())
													{
														const InstructionId pd =
															callee.values[p_v.value].definition;
														if (pd.IsValid()
														    && pd.value < callee.instructions.size()
														    && callee.instructions[pd.value]
														               .operation
														           == VerificationOperation::CheckedAdd
														    && callee.instructions[pd.value]
														               .operand_count
														           == 2
														    && callee.instructions[pd.value]
														               .first_operand
														           + 1
														           < callee.operands.size())
														{
															const ValueId a0 = callee.operands
																[callee.instructions[pd.value]
																     .first_operand];
															const ValueId a1 = callee.operands
																[callee.instructions[pd.value]
																     .first_operand
																 + 1];
															const OptInterval b1 = EvalCalleeExprIv(
																callee, a1, param_map, caller_st, 0);
															const OptInterval b0 = EvalCalleeExprIv(
																callee, a0, param_map, caller_st, 0);
															if (b1.known && b1.lo == b1.hi
															    && b1.lo >= 0 && b1.lo < d)
															{
																p_v  = a0;
																bias = b1.lo;
															}
															else if (b0.known && b0.lo == b0.hi
															         && b0.lo >= 0 && b0.lo < d)
															{
																p_v  = a1;
																bias = b0.lo;
															}
														}
													}
													if (p_v.IsValid()
													    && p_v.value < callee.values.size())
													{
														const InstructionId ld =
															callee.values[p_v.value].definition;
														if (ld.IsValid()
														    && ld.value < callee.instructions.size())
														{
															const VerificationInstruction& li =
																callee.instructions[ld.value];
															if ((li.operation
															         == VerificationOperation::Load
															     || li.operation
															            == VerificationOperation::Parameter)
															    && li.place.IsValid())
															{
																if (auto pit = param_map.find(
																		li.place.value);
																    pit != param_map.end())
																{
																	const OptInterval aiv =
																		EvalValIv(
																			pit->second, caller_st);
																	const LinearForm alf =
																		ExtractLinearForm(
																			pit->second, caller_st,
																			true);
																	const LinearForm rlf =
																		ExtractLinearForm(
																			call_inst.result,
																			caller_st, true);
																	if (aiv.known && aiv.lo >= 0
																	    && alf.valid
																	    && alf.constant == 0
																	    && alf.terms.size() == 1
																	    && alf.terms[0].second == 1
																	    && rlf.valid
																	    && rlf.constant == 0
																	    && rlf.terms.size() == 1
																	    && rlf.terms[0].second == 1)
																	{
																		KernelInt128 rhs = 0;
																		if (CheckedMul128(
																				m, d - 1 - bias,
																				rhs))
																		{
																			KernelLinearConstraint
																			    c;
																			c.terms = {
																				{alf.terms[0].first,
																				 m},
																				{rlf.terms[0].first,
																				 -d}};
																			c.rhs = rhs;
																			AddLinearFact(
																				caller_st, c);
																			if (caller_st
																			        .scaled_div_rels
																			        .size()
																			    < 16)
																				caller_st
																					.scaled_div_rels
																					.push_back(
																						{rlf.terms[0]
																						     .first,
																						 alf.terms[0]
																						     .first,
																						 bias,
																						 d,
																						 m});
																			PropagateLinearBounds(
																				caller_st);
																		}
																	}
																}
															}
														}
													}
												}
											}
										}
									}
								}
							}
						}
					}
					else if (eb.terminator.kind == VerificationTerminatorKind::Branch
					         && eb.terminator.edge_count == 2
					         && eb.terminator.first_edge + 1 < callee.edges.size()
					         && eb.terminator.value.IsValid())
					{
						// 2-arm pure guarded summary: `if (param_cond) return e1; return e2;`
						const VerificationEdge& e0 = callee.edges[eb.terminator.first_edge];
						const VerificationEdge& e1 = callee.edges[eb.terminator.first_edge + 1];
						const BlockId tb = e0.kind == VerificationEdgeKind::True ? e0.to : e1.to;
						const BlockId fb = e0.kind == VerificationEdgeKind::False ? e0.to : e1.to;
						const VerificationBlock* tbb_ptr = resolve_ret_block(tb);
						const VerificationBlock* fbb_ptr = resolve_ret_block(fb);
						if (tbb_ptr && fbb_ptr && tbb_ptr->terminator.value.IsValid()
						    && fbb_ptr->terminator.value.IsValid())
						{
							const VerificationBlock& tbb = *tbb_ptr;
							const VerificationBlock& fbb = *fbb_ptr;
							{
								const OptInterval tiv = EvalCalleeExprIv(
									callee, tbb.terminator.value, param_map, caller_st, 0);
								const OptInterval fiv = EvalCalleeExprIv(
									callee, fbb.terminator.value, param_map, caller_st, 0);
								if (tiv.known && fiv.known)
								{
									TightenValAndAlias(
										call_inst.result, JoinOptIv(tiv, fiv), caller_st);
									// Recognize 2-arm pure `min` / `max` helper (`if (a < b) return a;
									// return b;`) and emit exact caller linear facts (`res <= a &&
									// res <= b` for min, `res >= a && res >= b` for max)!
									const ValueId bcv = eb.terminator.value;
									if (bcv.value < callee.values.size())
									{
										const InstructionId bcd = callee.values[bcv.value].definition;
										if (bcd.IsValid() && bcd.value < callee.instructions.size())
										{
											const VerificationInstruction& bci =
												callee.instructions[bcd.value];
											if ((bci.operation == VerificationOperation::Less
											     || bci.operation == VerificationOperation::LessEqual
											     || bci.operation == VerificationOperation::Greater
											     || bci.operation
											            == VerificationOperation::GreaterEqual)
											    && bci.operand_count == 2
											    && bci.first_operand + 1 < callee.operands.size())
											{
												auto callee_param_of = [&](ValueId x) -> std::optional<std::uint32_t>
												{
													if (!x.IsValid() || x.value >= callee.values.size())
														return std::nullopt;
													const InstructionId xd =
														callee.values[x.value].definition;
													if (xd.IsValid()
													    && xd.value < callee.instructions.size())
													{
														const VerificationInstruction& xi =
															callee.instructions[xd.value];
														if ((xi.operation == VerificationOperation::Load
														     || xi.operation
														            == VerificationOperation::Parameter)
														    && xi.place.IsValid())
															return xi.place.value;
													}
													return std::nullopt;
												};
												const auto cl = callee_param_of(
													callee.operands[bci.first_operand]);
												const auto cr = callee_param_of(
													callee.operands[bci.first_operand + 1]);
												const auto tr = callee_param_of(tbb.terminator.value);
												const auto fr = callee_param_of(fbb.terminator.value);
												if (cl && cr && tr && fr && *cl != *cr)
												{
													const bool is_lt =
														(bci.operation == VerificationOperation::Less
														 || bci.operation
														        == VerificationOperation::LessEqual);
													const bool is_min =
														(is_lt && *tr == *cl && *fr == *cr)
														|| (!is_lt && *tr == *cr && *fr == *cl);
													const bool is_max =
														(is_lt && *tr == *cr && *fr == *cl)
														|| (!is_lt && *tr == *cl && *fr == *cr);
													if (is_min || is_max)
													{
														auto pit_l = param_map.find(*cl);
														auto pit_r = param_map.find(*cr);
														if (pit_l != param_map.end()
														    && pit_r != param_map.end())
														{
															const LinearForm rlf = ExtractLinearForm(
																call_inst.result, caller_st, true);
															const LinearForm alf = ExtractLinearForm(
																pit_l->second, caller_st, true);
															const LinearForm blf = ExtractLinearForm(
																pit_r->second, caller_st, true);
															if (rlf.valid && alf.valid && blf.valid)
															{
																KernelLinearConstraint ca;
																KernelLinearConstraint cb;
																if (is_min)
																{
																	if (MakeDiffLe(rlf, alf, 0, ca))
																		AddLinearFact(caller_st, ca);
																	if (MakeDiffLe(rlf, blf, 0, cb))
																		AddLinearFact(caller_st, cb);
																}
																else
																{
																	if (MakeDiffLe(alf, rlf, 0, ca))
																		AddLinearFact(caller_st, ca);
																	if (MakeDiffLe(blf, rlf, 0, cb))
																		AddLinearFact(caller_st, cb);
																}
																PropagateLinearBounds(caller_st);
															}
														}
													}
												}
											}
										}
									}
									// If branch condition is a boolean parameter (or `!param`),
									// record a 2-arm `StateDisj` tying caller's arg to `call_inst.result`!
									ValueId cv = eb.terminator.value;
									bool    inv = false;
									if (cv.value < callee.values.size())
									{
										const InstructionId cd = callee.values[cv.value].definition;
										if (cd.IsValid() && cd.value < callee.instructions.size()
										    && callee.instructions[cd.value].operation
										           == VerificationOperation::LogicalNot
										    && callee.instructions[cd.value].operand_count == 1
										    && callee.instructions[cd.value].first_operand
										           < callee.operands.size())
										{
											cv  = callee.operands[callee.instructions[cd.value]
											                          .first_operand];
											inv = true;
										}
									}
									if (cv.IsValid() && cv.value < callee.values.size())
									{
										const InstructionId cd = callee.values[cv.value].definition;
										if (cd.IsValid() && cd.value < callee.instructions.size())
										{
											const VerificationInstruction& ci =
												callee.instructions[cd.value];
											if ((ci.operation == VerificationOperation::Load
											     || ci.operation == VerificationOperation::Parameter)
											    && ci.place.IsValid())
											{
												if (auto pit = param_map.find(ci.place.value);
												    pit != param_map.end())
												{
													ValueId arg_v = pit->second;
													if (arg_v.IsValid()
													    && arg_v.value < m_fn.values.size())
													{
														const InstructionId ad =
															m_fn.values[arg_v.value].definition;
														if (ad.IsValid()
														    && ad.value < m_fn.instructions.size()
														    && m_fn.instructions[ad.value].operation
														           == VerificationOperation::LogicalNot
														    && m_fn.instructions[ad.value]
														               .operand_count
														           == 1
														    && m_fn.instructions[ad.value]
														               .first_operand
														           < m_fn.operands.size())
														{
															arg_v = m_fn.operands
																[m_fn.instructions[ad.value]
																     .first_operand];
															inv = !inv;
														}
													}
													if (auto ait =
													        caller_st.val_place_alias.find(
																arg_v.value);
													    ait != caller_st.val_place_alias.end()
													    && caller_st.state_disjs.size() < 4)
													{
														IrState::StateDisj sd;
														sd.place_iv_a[ait->second] =
															OptInterval::Exact(inv ? 0 : 1);
														sd.place_iv_a[0x80000000u
														              | call_inst.result.value] =
															tiv;
														sd.place_iv_b[ait->second] =
															OptInterval::Exact(inv ? 1 : 0);
														sd.place_iv_b[0x80000000u
														              | call_inst.result.value] =
															fiv;
														caller_st.state_disjs.push_back(
															std::move(sd));
													}
												}
											}
										}
									}
								}
							}
						}
					}
				}
				if (!callee.ensures_block.IsValid()
				    || callee.ensures_block.value >= callee.blocks.size())
					return;
				std::vector<std::uint32_t>        pending{callee.ensures_block.value};
				std::unordered_set<std::uint32_t> visited;
				while (!pending.empty() && visited.size() < 32)
				{
					const std::uint32_t bid = pending.back();
					pending.pop_back();
					if (!visited.insert(bid).second || bid >= callee.blocks.size())
						continue;
					const VerificationBlock& blk = callee.blocks[bid];
					for (InstructionId iid = blk.first_instruction; iid.IsValid();)
					{
						if (iid.value >= callee.instructions.size())
							break;
						const VerificationInstruction& ci = callee.instructions[iid.value];
						if (ci.operation == VerificationOperation::EnsuresClause
						    && ci.operand_count == 1 && ci.first_operand < callee.operands.size())
						{
							ApplyCalleeEnsuresCond(
								callee, callee.operands[ci.first_operand], call_inst, param_map,
								caller_st);
						}
						iid = ci.next;
					}
					for (std::uint32_t k = 0; k < blk.terminator.edge_count; ++k)
					{
						const std::uint32_t eidx = blk.terminator.first_edge + k;
						if (eidx < callee.edges.size() && callee.edges[eidx].to.IsValid())
							pending.push_back(callee.edges[eidx].to.value);
					}
				}
			}

			void ApplyCalleeEnsuresCond(
				const VerificationFunction&                       callee,
				ValueId                                           cond,
				const VerificationInstruction&                    call_inst,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				IrState&                                          caller_st,
				unsigned                                          depth = 0
			)
			{
				if (depth > 8 || !cond.IsValid() || cond.value >= callee.values.size())
					return;
				const InstructionId did = callee.values[cond.value].definition;
				if (!did.IsValid() || did.value >= callee.instructions.size())
					return;
				const VerificationInstruction& def = callee.instructions[did.value];
				auto is_ret = [&](ValueId x) -> bool
				{
					if (!x.IsValid() || x.value >= callee.values.size())
						return false;
					const InstructionId xd = callee.values[x.value].definition;
					return xd.IsValid() && xd.value < callee.instructions.size()
					    && callee.instructions[xd.value].operation
					           == VerificationOperation::ReturnResult;
				};
				// Unwrap short-circuit `&&` and `||` Phis inside `ensures`
				// (e.g. `result >= 0.0 && result <= 1.0`, `old(heap_size) == 0 || heap_size < old(heap_size)`).
				if (def.operation == VerificationOperation::Phi)
				{
					ValueId     surviving_val = ValueId::Invalid();
					BlockId     surviving_pred;
					std::size_t surviving_cnt = 0;
					ValueId     or_rhs_val    = ValueId::Invalid();
					BlockId     or_rhs_pred;
					std::size_t true_const_cnt = 0;
					for (std::uint32_t k = 0; k < def.phi_input_count; ++k)
					{
						const std::uint32_t idx = def.first_phi_input + k;
						if (idx >= callee.phi_inputs.size())
							continue;
						const VerificationPhiInput& pi = callee.phi_inputs[idx];
						bool is_false = false;
						bool is_true  = false;
						if (pi.value.IsValid() && pi.value.value < callee.values.size())
						{
							const InstructionId ivd = callee.values[pi.value.value].definition;
							if (ivd.IsValid() && ivd.value < callee.instructions.size()
							    && callee.instructions[ivd.value].operation
							           == VerificationOperation::BoolConstant)
							{
								is_false = (callee.instructions[ivd.value].immediate == 0);
								is_true  = (callee.instructions[ivd.value].immediate != 0);
							}
						}
						if (!is_false)
						{
							++surviving_cnt;
							surviving_val  = pi.value;
							surviving_pred = pi.predecessor;
						}
						if (is_true)
							++true_const_cnt;
						else
						{
							or_rhs_val  = pi.value;
							or_rhs_pred = pi.predecessor;
						}
					}
					if (surviving_cnt == 1)
					{
						// Also apply the branch condition that entered `surviving_pred`!
						for (const VerificationEdge& edge: callee.edges)
						{
							if (edge.to == surviving_pred && edge.from.IsValid()
							    && edge.from.value < callee.blocks.size()
							    && edge.kind == VerificationEdgeKind::True)
							{
								const ValueId bc = callee.blocks[edge.from.value].terminator.value;
								if (bc.IsValid())
									ApplyCalleeEnsuresCond(
										callee, bc, call_inst, param_map, caller_st, depth + 1);
							}
						}
						ApplyCalleeEnsuresCond(
							callee, surviving_val, call_inst, param_map, caller_st, depth + 1);
					}
					else if (def.phi_input_count == 2 && true_const_cnt == 1 && or_rhs_val.IsValid())
					{
						// Short-circuit `lhs || rhs`: if caller state proves `lhs` is definitely
						// false (e.g. `old(heap_size) == 0` inside `while (heap_size > 0)`), then
						// `rhs` (`heap_size < old(heap_size)`) holds unconditionally!
						for (const VerificationEdge& edge: callee.edges)
						{
							if (edge.to == or_rhs_pred && edge.from.IsValid()
							    && edge.from.value < callee.blocks.size()
							    && edge.kind == VerificationEdgeKind::False)
							{
								const ValueId bc = callee.blocks[edge.from.value].terminator.value;
								if (bc.IsValid() && bc.value < callee.values.size())
								{
									const InstructionId bcd = callee.values[bc.value].definition;
									bool                lhs_false = false;
									if (bcd.IsValid() && bcd.value < callee.instructions.size())
									{
										const VerificationInstruction& bi =
											callee.instructions[bcd.value];
										if (bi.operand_count == 2
										    && bi.first_operand + 1 < callee.operands.size())
										{
											const OptInterval liv = EvalCalleeExprIv(
												callee,
												callee.operands[bi.first_operand],
												param_map,
												caller_st,
												0,
												call_inst.result);
											const OptInterval riv = EvalCalleeExprIv(
												callee,
												callee.operands[bi.first_operand + 1],
												param_map,
												caller_st,
												0,
												call_inst.result);
											if (liv.known && riv.known)
											{
												switch (bi.operation)
												{
													case VerificationOperation::Equal:
														lhs_false = (liv.hi < riv.lo || liv.lo > riv.hi);
														break;
													case VerificationOperation::NotEqual:
														lhs_false = (liv.lo == liv.hi && riv.lo == riv.hi
														             && liv.lo == riv.lo);
														break;
													case VerificationOperation::Less:
														lhs_false = (liv.lo >= riv.hi);
														break;
													case VerificationOperation::LessEqual:
														lhs_false = (liv.lo > riv.hi);
														break;
													case VerificationOperation::Greater:
														lhs_false = (liv.hi <= riv.lo);
														break;
													case VerificationOperation::GreaterEqual:
														lhs_false = (liv.hi < riv.lo);
														break;
													default: break;
												}
											}
										}
									}
									if (lhs_false)
										ApplyCalleeEnsuresCond(
											callee,
											or_rhs_val,
											call_inst,
											param_map,
											caller_st,
											depth + 1);
								}
							}
						}
					}
					return;
				}
				// Handle float finiteness ensures: `ensures finite(result)`.
				if (def.operation == VerificationOperation::FloatingIsFinite
				    && def.operand_count == 1 && def.first_operand < callee.operands.size())
				{
					if (is_ret(callee.operands[def.first_operand]) && call_inst.result.IsValid())
					{
						IrFloatBounds fb;
						fb.finite = true;
						TightenFloatAndAlias(call_inst.result, fb, caller_st);
					}
					return;
				}
				if (def.operand_count != 2 || def.first_operand + 1 >= callee.operands.size())
					return;
				const ValueId lv = callee.operands[def.first_operand];
				const ValueId rv = callee.operands[def.first_operand + 1];
				// Handle float bound ensures: `ensures result >= 0.0`, `ensures result <= 1.0`.
				if (def.operation == VerificationOperation::FloatingLess
				    || def.operation == VerificationOperation::FloatingLessEqual
				    || def.operation == VerificationOperation::FloatingGreater
				    || def.operation == VerificationOperation::FloatingGreaterEqual
				    || def.operation == VerificationOperation::FloatingEqual)
				{
					auto eval_callee_fconst = [&](ValueId x) -> std::optional<double>
					{
						if (!x.IsValid() || x.value >= callee.values.size())
							return std::nullopt;
						const InstructionId xd = callee.values[x.value].definition;
						if (!xd.IsValid() || xd.value >= callee.instructions.size())
							return std::nullopt;
						const VerificationInstruction& xi = callee.instructions[xd.value];
						if (xi.operation == VerificationOperation::FloatConstant)
						{
							const std::uint32_t bw =
								(xi.type.IsValid() && xi.type.value < m_module.types.size()
								 && m_module.types[xi.type.value].bit_width > 0)
									? m_module.types[xi.type.value].bit_width
									: 64u;
							double d = 0.0;
							if (ParseKernelFloatLiteral(
									KernelModuleString(m_module, xi.member), bw, d)
							    && std::isfinite(d))
								return d;
						}
						return std::nullopt;
					};
					if (is_ret(lv) && call_inst.result.IsValid())
					{
						if (auto c = eval_callee_fconst(rv))
						{
							IrFloatBounds fb;
							if (def.operation == VerificationOperation::FloatingLess
							    || def.operation == VerificationOperation::FloatingLessEqual)
							{
								fb.has_hi = true;
								fb.hi     = *c;
							}
							else if (def.operation == VerificationOperation::FloatingGreater
							         || def.operation
							                == VerificationOperation::FloatingGreaterEqual)
							{
								fb.has_lo = true;
								fb.lo     = *c;
							}
							else if (def.operation == VerificationOperation::FloatingEqual)
							{
								fb.finite = true;
								fb.has_lo = true;
								fb.has_hi = true;
								fb.lo     = *c;
								fb.hi     = *c;
							}
							TightenFloatAndAlias(call_inst.result, fb, caller_st);
						}
					}
					return;
				}
				auto tighten_ret = [&](VerificationOperation cmp, const OptInterval& bound)
				{
					if (!call_inst.result.IsValid() || !bound.known)
						return;
					const OptInterval cur = EvalValIv(call_inst.result, caller_st);
					if (!cur.known)
						return;
					switch (cmp)
					{
						case VerificationOperation::Equal:
							TightenValAndAlias(call_inst.result, bound, caller_st);
							break;
						case VerificationOperation::Less:
							if (bound.hi > kI128Min)
								TightenValAndAlias(
									call_inst.result,
									OptInterval::Range(cur.lo, bound.hi - 1),
									caller_st);
							break;
						case VerificationOperation::LessEqual:
							TightenValAndAlias(
								call_inst.result,
								OptInterval::Range(cur.lo, bound.hi),
								caller_st);
							break;
						case VerificationOperation::Greater:
							if (bound.lo < kI128Max)
								TightenValAndAlias(
									call_inst.result,
									OptInterval::Range(bound.lo + 1, cur.hi),
									caller_st);
							break;
						case VerificationOperation::GreaterEqual:
							TightenValAndAlias(
								call_inst.result,
								OptInterval::Range(bound.lo, cur.hi),
								caller_st);
							break;
						default: break;
					}
				};
				auto resolve_caller_place = [&](ValueId x) -> PlaceId
				{
					if (!x.IsValid() || x.value >= callee.values.size())
						return PlaceId::Invalid();
					const InstructionId xd = callee.values[x.value].definition;
					if (!xd.IsValid() || xd.value >= callee.instructions.size())
						return PlaceId::Invalid();
					const VerificationInstruction& xi = callee.instructions[xd.value];
					if ((xi.operation != VerificationOperation::Load
					     && xi.operation != VerificationOperation::Parameter)
					    || !xi.place.IsValid() || xi.place.value >= callee.places.size())
						return PlaceId::Invalid();
					const VerificationPlace& fp = callee.places[xi.place.value];
					auto arg_val_to_place = [&](ValueId av) -> PlaceId
					{
						if (!av.IsValid() || av.value >= m_fn.values.size())
							return PlaceId::Invalid();
						const InstructionId ad = m_fn.values[av.value].definition;
						if (ad.IsValid() && ad.value < m_fn.instructions.size())
						{
							const VerificationInstruction& ai = m_fn.instructions[ad.value];
							if ((ai.operation == VerificationOperation::Load
							     || ai.operation == VerificationOperation::Parameter)
							    && ai.place.IsValid())
								return ai.place;
						}
						return PlaceId::Invalid();
					};
					if (auto it = param_map.find(xi.place.value); it != param_map.end())
						return arg_val_to_place(it->second);
					if (fp.parent.IsValid())
					{
						if (auto pit = param_map.find(fp.parent.value); pit != param_map.end())
						{
							const PlaceId caller_parent = arg_val_to_place(pit->second);
							if (caller_parent.IsValid())
							{
								for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
									if (m_fn.places[pi].parent == caller_parent
									    && m_fn.places[pi].field_index == fp.field_index)
										return PlaceId::FromIndex(pi);
							}
						}
					}
					return PlaceId::Invalid();
				};
				auto tighten_place = [&](PlaceId target_p, VerificationOperation cmp,
				                         const OptInterval& bound)
				{
					if (!target_p.IsValid() || !bound.known)
						return;
					const OptInterval cur = EvalPlaceIv(target_p, caller_st);
					if (!cur.known)
						return;
					OptInterval next = cur;
					switch (cmp)
					{
						case VerificationOperation::Equal: next = bound; break;
						case VerificationOperation::Less:
							if (bound.hi > kI128Min)
								next = OptInterval::Range(cur.lo, bound.hi - 1);
							break;
						case VerificationOperation::LessEqual:
							next = OptInterval::Range(cur.lo, bound.hi);
							break;
						case VerificationOperation::Greater:
							if (bound.lo < kI128Max)
								next = OptInterval::Range(bound.lo + 1, cur.hi);
							break;
						case VerificationOperation::GreaterEqual:
							next = OptInterval::Range(bound.lo, cur.hi);
							break;
						default: return;
					}
					caller_st.place_iv[target_p.value] =
						IntersectOptIv(cur, next, caller_st.contradictory);
				};
				auto flip_cmp = [](VerificationOperation op) -> VerificationOperation
				{
					if (op == VerificationOperation::Less)
						return VerificationOperation::Greater;
					if (op == VerificationOperation::LessEqual)
						return VerificationOperation::GreaterEqual;
					if (op == VerificationOperation::Greater)
						return VerificationOperation::Less;
					if (op == VerificationOperation::GreaterEqual)
						return VerificationOperation::LessEqual;
					return op;
				};
				if (is_ret(lv))
				{
					const OptInterval rb =
						EvalCalleeExprIv(callee, rv, param_map, caller_st, 0, call_inst.result);
					tighten_ret(def.operation, rb);
				}
				else if (is_ret(rv))
				{
					const OptInterval lb =
						EvalCalleeExprIv(callee, lv, param_map, caller_st, 0, call_inst.result);
					tighten_ret(flip_cmp(def.operation), lb);
				}
				else if (const PlaceId lp = resolve_caller_place(lv); lp.IsValid())
				{
					const OptInterval rb =
						EvalCalleeExprIv(callee, rv, param_map, caller_st, 0, call_inst.result);
					tighten_place(lp, def.operation, rb);
				}
				else if (const PlaceId rp = resolve_caller_place(rv); rp.IsValid())
				{
					const OptInterval lb =
						EvalCalleeExprIv(callee, lv, param_map, caller_st, 0, call_inst.result);
					tighten_place(rp, flip_cmp(def.operation), lb);
				}
				// Also record relational linear facts from integer `ensures` clauses
				// (e.g. `ensures result <= a; ensures w.cap == dst.len; ensures usize(n_cl) <= cl_off.len;`)!
				const LinearForm clf = ExtractCalleeLinearForm(
					callee, lv, param_map, caller_st, true, call_inst.result, 0, true);
				const LinearForm crf = ExtractCalleeLinearForm(
					callee, rv, param_map, caller_st, true, call_inst.result, 0, true);
				if (clf.valid && crf.valid)
				{
					KernelLinearConstraint c1;
					KernelLinearConstraint c2;
					bool                   added = false;
					switch (def.operation)
					{
						case VerificationOperation::Equal:
							if (MakeDiffLe(clf, crf, 0, c1))
							{
								AddLinearFact(caller_st, c1);
								added = true;
							}
							if (MakeDiffLe(crf, clf, 0, c2))
							{
								AddLinearFact(caller_st, c2);
								added = true;
							}
							break;
						case VerificationOperation::Less:
							if (MakeDiffLe(clf, crf, -1, c1))
							{
								AddLinearFact(caller_st, c1);
								added = true;
							}
							break;
						case VerificationOperation::LessEqual:
							if (MakeDiffLe(clf, crf, 0, c1))
							{
								AddLinearFact(caller_st, c1);
								added = true;
							}
							break;
						case VerificationOperation::Greater:
							if (MakeDiffLe(crf, clf, -1, c1))
							{
								AddLinearFact(caller_st, c1);
								added = true;
							}
							break;
						case VerificationOperation::GreaterEqual:
							if (MakeDiffLe(crf, clf, 0, c1))
							{
								AddLinearFact(caller_st, c1);
								added = true;
							}
							break;
						default: break;
					}
					if (added)
						PropagateLinearBounds(caller_st);
				}
			}

			void Build(const std::unordered_set<std::uint32_t>& needed_insts)
			{
				if (!m_fn.entry.IsValid() || m_fn.entry.value >= m_fn.blocks.size())
					return;

				std::vector<std::uint32_t> rpo;
				{
					std::vector<bool> visited(m_fn.blocks.size(), false);
					struct Frame
					{
						std::uint32_t b;
						std::uint32_t next_edge;
					};
					std::vector<Frame> stack;
					visited[m_fn.entry.value] = true;
					stack.push_back({m_fn.entry.value, 0});
					while (!stack.empty())
					{
						Frame&                        f    = stack.back();
						const VerificationTerminator& term = m_fn.blocks[f.b].terminator;
						if (f.next_edge < term.edge_count)
						{
							const std::uint32_t eidx = term.first_edge + f.next_edge;
							++f.next_edge;
							if (eidx < m_fn.edges.size())
							{
								const BlockId to = m_fn.edges[eidx].to;
								if (to.IsValid() && to.value < m_fn.blocks.size()
								    && !visited[to.value])
								{
									visited[to.value] = true;
									stack.push_back({to.value, 0});
								}
							}
						}
						else
						{
							rpo.push_back(f.b);
							stack.pop_back();
						}
					}
					std::reverse(rpo.begin(), rpo.end());
				}

				std::vector<std::uint32_t> rpo_pos(m_fn.blocks.size(), 0);
				for (std::uint32_t i = 0; i < rpo.size(); ++i)
					rpo_pos[rpo[i]] = i;

				std::vector<bool> block_has_phi(m_fn.blocks.size(), false);
				for (std::uint32_t b: rpo)
				{
					for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
					{
						if (iid.value >= m_fn.instructions.size())
							break;
						if (m_fn.instructions[iid.value].operation == VerificationOperation::Phi)
						{
							block_has_phi[b] = true;
							break;
						}
						iid = m_fn.instructions[iid.value].next;
					}
				}

				std::vector<IrState> block_in(m_fn.blocks.size());
				IrState&             entry_st = block_in[m_fn.entry.value];
				entry_st.reachable            = true;
				for (std::uint32_t ri = 0; ri < m_fn.regions.size(); ++ri)
				{
					const OptInterval civ = KernelConstElementRange(m_fn.regions[ri]);
					if (civ.known)
						entry_st.region_elem_iv[ri] = civ;
					else if (m_fn.regions[ri].kind == VerificationRegionKind::Automatic)
						entry_st.region_elem_iv[ri] = OptInterval::Exact(0);
				}
				for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
				{
					const VerificationPlace& pl = m_fn.places[pi];
					const OptInterval        iv = KernelDeclaredInterval(m_module, pl.type);
					if (iv.known)
						entry_st.place_iv[pi] = iv;
					if (pl.type.IsValid() && pl.type.value < m_module.types.size())
					{
						const VerificationType& pt = m_module.types[pl.type.value];
						if (pt.kind == VerificationTypeKind::Array)
							entry_st.place_len_iv[pi] =
								OptInterval::Exact(static_cast<KernelInt128>(pt.array_length));
						else if (pt.kind == VerificationTypeKind::Slice)
							entry_st.place_len_iv[pi] =
								OptInterval::Range(0, static_cast<KernelInt128>(kU64Max));
					}
				}

				std::unordered_map<std::uint32_t, std::vector<std::pair<std::uint32_t, IrState>>>
				    pred_states;

				std::vector<std::vector<std::uint32_t>> preds(m_fn.blocks.size());
				bool                                    has_backedge = false;
				for (std::uint32_t b: rpo)
				{
					const VerificationTerminator& term = m_fn.blocks[b].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t eidx = term.first_edge + e;
						if (eidx >= m_fn.edges.size())
							continue;
						const BlockId to = m_fn.edges[eidx].to;
						if (!to.IsValid() || to.value >= m_fn.blocks.size())
							continue;
						preds[to.value].push_back(b);
						if (rpo_pos[to.value] <= rpo_pos[b])
							has_backedge = true;
					}
				}

				// Exact partial-order check `sub <= sup` across EVERY field of `IrState`
				// (true iff every concrete memory/SSA state satisfying `sub` also satisfies `sup`).
				auto is_sub_state = [&](const IrState& sub, const IrState& sup) -> bool
				{
					if (!sub.reachable || sub.contradictory)
						return true;
					if (!sup.reachable || sup.contradictory)
						return false;
					auto check_iv_map = [&](const auto& m_sub, const auto& m_sup,
					                        auto&& eval_fallback) -> bool
					{
						for (const auto& [k, sup_iv]: m_sup)
						{
							if (!sup_iv.known)
								continue;
							OptInterval sub_iv;
							if (auto it = m_sub.find(k); it != m_sub.end() && it->second.known)
								sub_iv = it->second;
							else
								sub_iv = eval_fallback(k);
							if (!sub_iv.known || sub_iv.lo < sup_iv.lo || sub_iv.hi > sup_iv.hi)
								return false;
						}
						return true;
					};
					auto no_fb = [](auto) -> OptInterval { return OptInterval::Unknown(); };
					if (!check_iv_map(
							sub.place_iv, sup.place_iv,
							[&](std::uint32_t k) { return EvalPlaceIv(PlaceId::FromIndex(k), sub); }
						))
						return false;
					if (!check_iv_map(
							sub.val_iv, sup.val_iv,
							[&](std::uint32_t k) { return EvalValIv(ValueId::FromIndex(k), sub); }
						))
						return false;
					if (!check_iv_map(
							sub.place_len_iv, sup.place_len_iv,
							[&](std::uint32_t k)
							{ return EvalPlaceLenIv(PlaceId::FromIndex(k), sub); }
						))
						return false;
					if (!check_iv_map(
							sub.val_len_iv, sup.val_len_iv,
							[&](std::uint32_t k) { return EvalLenIv(ValueId::FromIndex(k), sub); }
						))
						return false;
					if (!check_iv_map(sub.region_elem_iv, sup.region_elem_iv, no_fb))
						return false;
					if (!check_iv_map(sub.const_elem_iv, sup.const_elem_iv, no_fb))
						return false;
					auto check_f_map =
						[&](const std::unordered_map<std::uint32_t, IrFloatBounds>& m_sub,
						    const std::unordered_map<std::uint32_t, IrFloatBounds>& m_sup) -> bool
					{
						for (const auto& [k, sf]: m_sup)
						{
							if (!sf.finite && !sf.has_lo && !sf.has_hi)
								continue;
							auto it = m_sub.find(k);
							if (it == m_sub.end())
								return false;
							const IrFloatBounds& bf = it->second;
							if (sf.finite && !bf.finite)
								return false;
							if (sf.has_lo && (!bf.has_lo || bf.lo < sf.lo))
								return false;
							if (sf.has_hi && (!bf.has_hi || bf.hi > sf.hi))
								return false;
						}
						return true;
					};
					if (!check_f_map(sub.val_float, sup.val_float))
						return false;
					if (!check_f_map(sub.place_float, sup.place_float))
						return false;
					auto check_eq_map = [&](const auto& m_sub, const auto& m_sup) -> bool
					{
						for (const auto& [k, v]: m_sup)
						{
							auto it = m_sub.find(k);
							if (it == m_sub.end() || it->second != v)
								return false;
						}
						return true;
					};
					if (!check_eq_map(sub.val_place_alias, sup.val_place_alias))
						return false;
					if (!check_eq_map(sub.val_len_of_val, sup.val_len_of_val))
						return false;
					if (!check_eq_map(sub.val_len_of_place, sup.val_len_of_place))
						return false;
					if (!check_eq_map(sub.place_alias, sup.place_alias))
						return false;
					if (!check_eq_map(sub.place_len_alias, sup.place_len_alias))
						return false;
					if (!check_eq_map(sub.val_saved_place, sup.val_saved_place))
						return false;
					if (!check_eq_map(sub.val_elem_key, sup.val_elem_key))
						return false;
					if (!check_eq_map(sub.place_mod, sup.place_mod))
						return false;
					auto canon_in_sub = [&](const KernelLinearConstraint& in)
						-> KernelLinearConstraint
					{
						KernelLinearConstraint out;
						out.rhs = in.rhs;
						out.terms.reserve(in.terms.size());
						for (const auto& [aid, coeff]: in.terms)
						{
							std::uint32_t naid = aid;
							if (aid < m_atoms.size())
							{
								const AtomKey& ak = m_atoms[aid];
								if (ak.kind == KernelIrVarKind::Place)
								{
									const std::uint32_t cp = CanonicalPlace(ak.id, sub);
									if (cp != ak.id)
										naid = InternAtom(AtomKey{KernelIrVarKind::Place, cp});
								}
								else if (ak.kind == KernelIrVarKind::PlaceLength)
								{
									const std::uint32_t cp = CanonicalPlaceLen(ak.id, sub);
									if (cp != ak.id)
										naid =
											InternAtom(AtomKey{KernelIrVarKind::PlaceLength, cp});
								}
							}
							out.terms.emplace_back(naid, coeff);
						}
						return NormalizeLinearConstraint(out);
					};
					for (const auto& c: sup.linear_facts)
					{
						bool found = false;
						for (const auto& sc: sub.linear_facts)
							if (LinearConstraintEqual(c, sc))
							{
								found = true;
								break;
							}
						if (!found)
						{
							const KernelLinearConstraint can = canon_in_sub(c);
							for (const auto& sc: sub.linear_facts)
								if (LinearConstraintEqual(can, sc))
								{
									found = true;
									break;
								}
							if (!found && !IsLinearConEntailedByIr(c, sub)
							    && !IsLinearConEntailedByIr(can, sub))
								return false;
						}
					}
					auto arm_vec_eq = [](const std::vector<KernelLinearConstraint>& x,
					                     const std::vector<KernelLinearConstraint>& y) -> bool
					{
						if (x.size() != y.size())
							return false;
						for (std::size_t i = 0; i < x.size(); ++i)
							if (!LinearConstraintEqual(x[i], y[i]))
								return false;
						return true;
					};
					for (const auto& d: sup.disj_facts)
					{
						bool found = false;
						for (const auto& sd: sub.disj_facts)
						{
							if ((arm_vec_eq(d.first, sd.first) && arm_vec_eq(d.second, sd.second))
							    || (arm_vec_eq(d.first, sd.second)
							        && arm_vec_eq(d.second, sd.first)))
							{
								found = true;
								break;
							}
						}
						if (!found)
							return false;
					}
					for (const auto& ra: sup.raw_assumptions)
						if (std::find(sub.raw_assumptions.begin(), sub.raw_assumptions.end(), ra)
						    == sub.raw_assumptions.end())
							return false;
					for (const auto& sd_sup: sup.state_disjs)
					{
						bool matched_sd = false;
						for (const auto& sd_sub: sub.state_disjs)
						{
							if (!check_iv_map(sd_sub.place_iv_a, sd_sup.place_iv_a, no_fb)
							    || !check_iv_map(sd_sub.place_iv_b, sd_sup.place_iv_b, no_fb))
								continue;
							bool ok_sd = true;
							for (const auto& ex: sd_sup.excl_a)
								if (std::find(sd_sub.excl_a.begin(), sd_sub.excl_a.end(), ex)
								    == sd_sub.excl_a.end())
								{
									ok_sd = false;
									break;
								}
							for (const auto& ex: sd_sup.excl_b)
								if (ok_sd
								    && std::find(sd_sub.excl_b.begin(), sd_sub.excl_b.end(), ex)
								           == sd_sub.excl_b.end())
								{
									ok_sd = false;
									break;
								}
							for (const auto& c: sd_sup.lin_a)
							{
								if (!ok_sd)
									break;
								bool hit = false;
								for (const auto& sc: sd_sub.lin_a)
									if (LinearConstraintEqual(c, sc))
									{
										hit = true;
										break;
									}
								if (!hit)
									ok_sd = false;
							}
							for (const auto& c: sd_sup.lin_b)
							{
								if (!ok_sd)
									break;
								bool hit = false;
								for (const auto& sc: sd_sub.lin_b)
									if (LinearConstraintEqual(c, sc))
									{
										hit = true;
										break;
									}
								if (!hit)
									ok_sd = false;
							}
							if (ok_sd)
							{
								matched_sd = true;
								break;
							}
						}
						if (!matched_sd)
							return false;
					}
					for (const auto& sr: sup.scaled_div_rels)
					{
						bool found = false;
						for (const auto& s2: sub.scaled_div_rels)
							if (sr.ret_aid == s2.ret_aid && sr.arg_aid == s2.arg_aid
							    && sr.bias == s2.bias && sr.d == s2.d && sr.m == s2.m)
							{
								found = true;
								break;
							}
						if (!found)
							return false;
					}
					return true;
				};

				// Compute exact dominator bitsets over RPO blocks so natural-loop detection
				// and reducibility checks are mathematically sound (no circular predecessor
				// closure!).
				const std::size_t n_blocks = m_fn.blocks.size();
				const std::size_t dom_words = (n_blocks + 63u) / 64u;
				std::vector<std::vector<std::uint64_t>> dom_bits(
					n_blocks, std::vector<std::uint64_t>(dom_words, ~std::uint64_t{0}));
				{
					const std::uint32_t eb = m_fn.entry.value;
					std::fill(dom_bits[eb].begin(), dom_bits[eb].end(), std::uint64_t{0});
					dom_bits[eb][eb / 64u] |= (std::uint64_t{1} << (eb % 64u));
					std::vector<bool> in_rpo(n_blocks, false);
					for (std::uint32_t b: rpo)
						in_rpo[b] = true;
					bool dom_changed = true;
					while (dom_changed)
					{
						dom_changed = false;
						for (std::uint32_t b: rpo)
						{
							if (b == eb)
								continue;
							std::vector<std::uint64_t> inter(dom_words, ~std::uint64_t{0});
							bool                       any_p = false;
							for (std::uint32_t p: preds[b])
							{
								if (!in_rpo[p])
									continue;
								any_p = true;
								for (std::size_t w = 0; w < dom_words; ++w)
									inter[w] &= dom_bits[p][w];
							}
							if (!any_p)
								std::fill(inter.begin(), inter.end(), std::uint64_t{0});
							inter[b / 64u] |= (std::uint64_t{1} << (b % 64u));
							if (inter != dom_bits[b])
							{
								dom_bits[b] = std::move(inter);
								dom_changed = true;
							}
						}
					}
				}
				auto dominates = [&](std::uint32_t d, std::uint32_t u) -> bool
				{
					return d < n_blocks && u < n_blocks
					    && ((dom_bits[u][d / 64u] >> (d % 64u)) & std::uint64_t{1}) != 0u;
				};

				// Count ALL backedges per header independently BEFORE discovering candidates
				// so a header with an earlier non-qualifying latch is never misclassified as
				// single-backedge!
				std::unordered_map<std::uint32_t, std::uint32_t> backedge_count;
				std::unordered_set<std::uint32_t>                loop_headers;
				for (std::uint32_t b: rpo)
				{
					const VerificationTerminator& term = m_fn.blocks[b].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t eidx = term.first_edge + e;
						if (eidx >= m_fn.edges.size())
							continue;
						const BlockId to = m_fn.edges[eidx].to;
						if (!to.IsValid() || to.value >= m_fn.blocks.size()
						    || rpo_pos[to.value] > rpo_pos[b])
							continue;
						++backedge_count[to.value];
						loop_headers.insert(to.value);
					}
				}

				// Precompute sound 2-cursor inductive loop invariants: for any natural loop
				// `(hdr, b)` where:
				//   1. `hdr` has `backedge_count[hdr] == 1` (single backedge),
				//   2. `hdr` dominates latch `b` AND dominates EVERY block in `loop_body`,
				//      and function entry is not inside `loop_body \ {hdr}`,
				//   3. each place `p` is updated ONLY by `store (checked.add (load p), k) -> p`
				//      (`k > 0`) in latch `b` where `load p` occurs in `b` strictly before that
				//      sole store, `p` has ZERO other writes/allocations in `loop_body`, and
				//      `p` is not address-taken,
				//   4. `p == 0` holds on ALL non-backedge incoming edges to `hdr`,
				// then `k2 * p1 == k1 * p2` is an exact inductive invariant at `hdr`!
				struct LoopHeaderCursorSteps
				{
					std::uint32_t                                       latch_block = 0;
					std::vector<std::pair<std::uint32_t, KernelInt128>> steps;
				};
				std::unordered_map<std::uint32_t, LoopHeaderCursorSteps> loop_cursors;
				for (std::uint32_t b: rpo)
				{
					const VerificationTerminator& term = m_fn.blocks[b].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t eidx = term.first_edge + e;
						if (eidx >= m_fn.edges.size())
							continue;
						const BlockId to = m_fn.edges[eidx].to;
						if (!to.IsValid() || to.value >= m_fn.blocks.size()
						    || rpo_pos[to.value] > rpo_pos[b])
							continue;
						const std::uint32_t hdr = to.value;
						if (hdr == m_fn.entry.value || backedge_count[hdr] != 1u
						    || !dominates(hdr, b))
							continue;
						// Compute exact natural loop body via reverse DFS from `b` stopping at `hdr`
						// and verify EVERY block in `loop_body` is dominated by `hdr`!
						std::unordered_set<std::uint32_t> loop_body{hdr, b};
						std::vector<std::uint32_t>        rev_work{b};
						while (!rev_work.empty())
						{
							const std::uint32_t cur = rev_work.back();
							rev_work.pop_back();
							if (cur == hdr)
								continue;
							for (std::uint32_t p: preds[cur])
								if (loop_body.insert(p).second)
									rev_work.push_back(p);
						}
						bool reducible = true;
						for (std::uint32_t u: loop_body)
						{
							if (u == hdr)
								continue;
							if (u == m_fn.entry.value || !dominates(hdr, u))
							{
								reducible = false;
								break;
							}
						}
						if (!reducible)
							continue;
						// Assign exact sequential instruction ordinals in latch `b` so we prove
						// `load p` executes in `b` strictly before the sole `store p`!
						std::unordered_map<std::uint32_t, std::uint32_t> latch_ord;
						{
							std::uint32_t ord = 0;
							for (InstructionId iid = m_fn.blocks[b].first_instruction;
							     iid.IsValid();)
							{
								if (iid.value >= m_fn.instructions.size())
									break;
								latch_ord[iid.value] = ord++;
								iid                  = m_fn.instructions[iid.value].next;
							}
						}
						// Scan `b` for exact `store (checked.add (load p), k) -> p` updates.
						std::unordered_map<std::uint32_t, KernelInt128> cand_steps;
						std::unordered_set<std::uint32_t>               disqualified;
						bool                                            all_disqualified = false;
						auto disqualify_place_family = [&](PlaceId pid)
						{
							if (!pid.IsValid() || pid.value >= m_fn.places.size())
								return;
							// Disqualify `pid`, every ancestor place, and every descendant place
							// so writes to a parent aggregate or child field never slip past.
							for (PlaceId cur = pid; cur.IsValid() && cur.value < m_fn.places.size();)
							{
								if (!disqualified.insert(cur.value).second)
									break;
								cur = m_fn.places[cur.value].parent;
							}
							for (std::uint32_t p = 0; p < m_fn.places.size(); ++p)
							{
								for (PlaceId cur = m_fn.places[p].parent;
								     cur.IsValid() && cur.value < m_fn.places.size();)
								{
									if (cur == pid)
									{
										disqualified.insert(p);
										break;
									}
									cur = m_fn.places[cur.value].parent;
								}
							}
						};
						auto disqualify_inst_effects =
							[&](const VerificationInstruction& ins,
							    PlaceId                        exempt_place = PlaceId::Invalid())
						{
							for (std::uint32_t k = 0; k < ins.effect_count; ++k)
							{
								const std::uint32_t eidx = ins.first_effect + k;
								if (eidx >= m_fn.effects.size())
									continue;
								const VerificationEffect& ef = m_fn.effects[eidx];
								if (ef.kind == VerificationEffectKind::WritePlace)
								{
									if (exempt_place.IsValid() && ef.place == exempt_place)
										continue;
									disqualify_place_family(ef.place);
								}
								else if (ef.kind == VerificationEffectKind::UnknownWrite)
									all_disqualified = true;
							}
						};
						for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
						{
							if (iid.value >= m_fn.instructions.size())
								break;
							const VerificationInstruction& ins = m_fn.instructions[iid.value];
							if (ins.operation == VerificationOperation::AllocateAutomatic
							    && ins.place.IsValid())
								disqualify_place_family(ins.place);
							bool ok_step = false;
							if (ins.operation == VerificationOperation::Store
							    && ins.place.IsValid() && ins.operand_count == 1
							    && ins.first_operand < m_fn.operands.size())
							{
								const std::uint32_t pid = ins.place.value;
								const ValueId       sv  = m_fn.operands[ins.first_operand];
								if (cand_steps.count(pid) == 0 && sv.IsValid()
								    && sv.value < m_fn.values.size())
								{
									const InstructionId sd = m_fn.values[sv.value].definition;
									if (sd.IsValid() && sd.value < m_fn.instructions.size())
									{
										const VerificationInstruction& add_i =
											m_fn.instructions[sd.value];
										if (add_i.operation == VerificationOperation::CheckedAdd
										    && add_i.operand_count == 2
										    && add_i.first_operand + 1 < m_fn.operands.size())
										{
											const ValueId a0 = m_fn.operands[add_i.first_operand];
											const ValueId a1 =
												m_fn.operands[add_i.first_operand + 1];
											if (a0.IsValid() && a0.value < m_fn.values.size()
											    && a1.IsValid() && a1.value < m_fn.values.size())
											{
												const InstructionId d0 =
													m_fn.values[a0.value].definition;
												const InstructionId d1 =
													m_fn.values[a1.value].definition;
												if (d0.IsValid()
												    && d0.value < m_fn.instructions.size()
												    && d1.IsValid()
												    && d1.value < m_fn.instructions.size())
												{
													const VerificationInstruction& i0 =
														m_fn.instructions[d0.value];
													const VerificationInstruction& i1 =
														m_fn.instructions[d1.value];
													const auto load_ord = latch_ord.find(d0.value);
													const auto store_ord = latch_ord.find(iid.value);
													if (i0.operation == VerificationOperation::Load
													    && i0.place.IsValid()
													    && i0.place.value == pid
													    && load_ord != latch_ord.end()
													    && store_ord != latch_ord.end()
													    && load_ord->second < store_ord->second
													    && i1.operation
													           == VerificationOperation::IntegerConstant
													    && !i1.immediate_negative
													    && i1.immediate > 0)
													{
														cand_steps[pid] =
															static_cast<KernelInt128>(i1.immediate);
														ok_step = true;
													}
												}
											}
										}
									}
								}
								if (!ok_step)
									disqualify_place_family(ins.place);
							}
							disqualify_inst_effects(
								ins, ok_step ? ins.place : PlaceId::Invalid());
							iid = ins.next;
						}
						// Disqualify any place written (via Store, AllocateAutomatic, or call
						// WritePlace/UnknownWrite effects) in any other block inside `loop_body`,
						// or any address-taken place.
						for (PlaceId ap: m_fn.address_taken_places)
							if (ap.IsValid())
								disqualify_place_family(ap);
						for (std::uint32_t mid: loop_body)
						{
							if (mid == b)
								continue;
							for (InstructionId iid = m_fn.blocks[mid].first_instruction;
							     iid.IsValid();)
							{
								if (iid.value >= m_fn.instructions.size())
									break;
								const VerificationInstruction& ins = m_fn.instructions[iid.value];
								disqualify_inst_effects(ins);
								if ((ins.operation == VerificationOperation::Store
								     || ins.operation
								            == VerificationOperation::AllocateAutomatic)
								    && ins.place.IsValid())
									disqualify_place_family(ins.place);
								iid = ins.next;
							}
						}
						if (!all_disqualified)
						{
							LoopHeaderCursorSteps lcs;
							lcs.latch_block = b;
							for (const auto& [pid, step]: cand_steps)
								if (disqualified.count(pid) == 0)
									lcs.steps.emplace_back(pid, step);
							if (lcs.steps.size() >= 2)
								loop_cursors[hdr] = std::move(lcs);
						}
					}
				}
				struct HdrCursorInvariant
				{
					std::uint32_t          p1 = 0;
					std::uint32_t          p2 = 0;
					KernelLinearConstraint le1;
					KernelLinearConstraint le2;
				};
				std::unordered_map<std::uint32_t, std::vector<HdrCursorInvariant>>
				    hdr_cursor_invariants;

				// Helper: execute one complete deterministic RPO transfer pass `F(src_in, src_preds)`
				// computing BOTH `dst_in` AND fresh `dst_preds` (and optionally recording
				// `m_pre_inst` / `m_unreachable_insts`).
				using PredStateMap = std::unordered_map<
					std::uint32_t,
					std::vector<std::pair<std::uint32_t, IrState>>>;
				auto run_one_eval = [&](const std::vector<IrState>& src_in,
				                        const PredStateMap&         src_preds,
				                        std::vector<IrState>&       dst_in,
				                        PredStateMap&               dst_preds,
				                        bool                        record_pre,
				                        bool*                       out_postfp_ok = nullptr)
				{
					dst_in.assign(m_fn.blocks.size(), IrState{});
					dst_preds.clear();
					if (out_postfp_ok)
						*out_postfp_ok = true;
					if (m_fn.entry.IsValid() && m_fn.entry.value < dst_in.size())
						dst_in[m_fn.entry.value] = src_in[m_fn.entry.value];
					for (std::uint32_t b: rpo)
					{
						if (!src_in[b].reachable || src_in[b].contradictory)
						{
							if (record_pre)
							{
								for (InstructionId iid = m_fn.blocks[b].first_instruction;
								     iid.IsValid();)
								{
									if (iid.value >= m_fn.instructions.size())
										break;
									if (needed_insts.count(iid.value) != 0)
										m_unreachable_insts.insert(iid.value);
									iid = m_fn.instructions[iid.value].next;
								}
							}
							continue;
						}
						IrState st              = src_in[b];
						st.cur_block            = b;
						st.mem_written_in_block = false;
						st.written_places_in_block.clear();
						if (auto hit = hdr_cursor_invariants.find(b);
						    hit != hdr_cursor_invariants.end())
							for (const auto& inv: hit->second)
							{
								AddLinearFact(st, inv.le1);
								AddLinearFact(st, inv.le2);
							}
						if (block_has_phi[b])
						{
							const auto pit = src_preds.find(b);
							for (InstructionId iid = m_fn.blocks[b].first_instruction;
							     iid.IsValid();)
							{
								if (iid.value >= m_fn.instructions.size())
									break;
								const VerificationInstruction& inst =
									m_fn.instructions[iid.value];
								if (inst.operation == VerificationOperation::Phi
								    && inst.result.IsValid() && pit != src_preds.end())
								{
									bool          have   = false;
									OptInterval   joined_iv;
									IrFloatBounds joined_f;
									bool          have_f = false;
									for (std::uint32_t k = 0; k < inst.phi_input_count; ++k)
									{
										const std::uint32_t idx = inst.first_phi_input + k;
										if (idx >= m_fn.phi_inputs.size())
											continue;
										const VerificationPhiInput& phi = m_fn.phi_inputs[idx];
										for (const auto& [p_bid, p_st]: pit->second)
										{
											if (p_bid != phi.predecessor.value || !p_st.reachable
											    || p_st.contradictory)
												continue;
											const OptInterval piv = EvalValIv(phi.value, p_st);
											joined_iv =
												have ? JoinOptIv(joined_iv, piv) : piv;
											have = true;
											const IrFloatBounds pf = EvalFloat(phi.value, p_st);
											joined_f =
												have_f ? JoinFloatBounds(joined_f, pf) : pf;
											have_f = true;
										}
									}
									if (have && joined_iv.known)
										st.val_iv[inst.result.value] = joined_iv;
									if (have_f
									    && (joined_f.finite || joined_f.has_lo
									        || joined_f.has_hi))
										st.val_float[inst.result.value] = joined_f;
									if (inst.phi_input_count == 2
									    && inst.first_phi_input + 1 < m_fn.phi_inputs.size()
									    && st.disj_facts.size() < 32)
									{
										const VerificationPhiInput& pi0 =
											m_fn.phi_inputs[inst.first_phi_input];
										const VerificationPhiInput& pi1 =
											m_fn.phi_inputs[inst.first_phi_input + 1];
										const IrState* ps0 = nullptr;
										const IrState* ps1 = nullptr;
										for (const auto& [p_bid, p_st]: pit->second)
										{
											if (p_bid == pi0.predecessor.value && p_st.reachable
											    && !p_st.contradictory)
												ps0 = &p_st;
											else if (p_bid == pi1.predecessor.value
											         && p_st.reachable && !p_st.contradictory)
												ps1 = &p_st;
										}
										if (ps0 && ps1)
										{
											const LinearForm rlf =
												ExtractLinearForm(inst.result, st, true);
											const LinearForm lf0 =
												ExtractLinearForm(pi0.value, *ps0, true);
											const LinearForm lf1 =
												ExtractLinearForm(pi1.value, *ps1, true);
											if (rlf.valid && lf0.valid && lf1.valid)
											{
												std::vector<KernelLinearConstraint> arm0;
												std::vector<KernelLinearConstraint> arm1;
												KernelLinearConstraint              c1;
												KernelLinearConstraint              c2;
												if (MakeDiffLe(rlf, lf0, 0, c1))
													arm0.push_back(c1);
												if (MakeDiffLe(lf0, rlf, 0, c2))
													arm0.push_back(c2);
												for (const auto& f0: ps0->linear_facts)
												{
													bool in_both = false;
													for (const auto& f1: ps1->linear_facts)
														if (LinearConstraintEqual(f0, f1))
														{
															in_both = true;
															break;
														}
													if (!in_both && arm0.size() < 8)
														arm0.push_back(f0);
												}
												if (MakeDiffLe(rlf, lf1, 0, c1))
													arm1.push_back(c1);
												if (MakeDiffLe(lf1, rlf, 0, c2))
													arm1.push_back(c2);
												for (const auto& f1: ps1->linear_facts)
												{
													bool in_both = false;
													for (const auto& f0: ps0->linear_facts)
														if (LinearConstraintEqual(f1, f0))
														{
															in_both = true;
															break;
														}
													if (!in_both && arm1.size() < 8)
														arm1.push_back(f1);
												}
												if (!arm0.empty() && !arm1.empty())
													st.disj_facts.emplace_back(
														std::move(arm0), std::move(arm1));
											}
										}
									}
								}
								iid = inst.next;
							}
						}
						for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
						{
							if (iid.value >= m_fn.instructions.size())
								break;
							const VerificationInstruction& inst = m_fn.instructions[iid.value];
							if (record_pre && needed_insts.count(iid.value) != 0)
							{
								if (st.contradictory)
									m_unreachable_insts.insert(iid.value);
								else
									m_pre_inst[iid.value] = st;
							}
							if (!st.contradictory)
								StepInstruction(inst, st, &src_preds);
							iid = inst.next;
						}
						if (st.contradictory)
							continue;
						const VerificationTerminator& term = m_fn.blocks[b].terminator;
						for (std::uint32_t e = 0; e < term.edge_count; ++e)
						{
							const std::uint32_t eidx = term.first_edge + e;
							if (eidx >= m_fn.edges.size())
								continue;
							const VerificationEdge& edge = m_fn.edges[eidx];
							if (!edge.to.IsValid() || edge.to.value >= m_fn.blocks.size())
								continue;
							IrState edge_st = st;
							if (edge.kind == VerificationEdgeKind::True && term.value.IsValid())
								RefineCond(term.value, true, edge_st, &src_preds);
							else if (edge.kind == VerificationEdgeKind::False
							         && term.value.IsValid())
								RefineCond(term.value, false, edge_st, &src_preds);
							else if (edge.kind == VerificationEdgeKind::Case
							         && term.value.IsValid())
							{
								const KernelInt128 lo =
									edge.case_lower_negative
										? -static_cast<KernelInt128>(edge.case_lower)
										: static_cast<KernelInt128>(edge.case_lower);
								const KernelInt128 hi =
									edge.case_upper_negative
										? -static_cast<KernelInt128>(edge.case_upper)
										: static_cast<KernelInt128>(edge.case_upper);
								TightenValAndAlias(
									term.value, OptInterval::Range(lo, hi), edge_st);
								const LinearForm lf =
									ExtractLinearForm(term.value, edge_st, true);
								if (lf.valid)
								{
									LinearForm c_hi;
									c_hi.valid    = true;
									c_hi.constant = hi;
									LinearForm c_lo;
									c_lo.valid    = true;
									c_lo.constant = lo;
									KernelLinearConstraint le_c;
									KernelLinearConstraint ge_c;
									if (MakeDiffLe(lf, c_hi, 0, le_c))
										AddLinearFact(edge_st, le_c);
									if (MakeDiffLe(c_lo, lf, 0, ge_c))
										AddLinearFact(edge_st, ge_c);
									PropagateLinearBounds(edge_st);
								}
							}
							if (edge_st.contradictory)
								continue;
							const std::uint32_t dst = edge.to.value;
							if (out_postfp_ok)
							{
								// Inductively validate any injected cursor invariant on EVERY
								// reachable external (non-backedge) entry edge into `dst` so
								// outer-loop re-entries that reset only one cursor can never
								// silently retain a stale pass-0 equality!
								if (auto hit = hdr_cursor_invariants.find(dst);
								    hit != hdr_cursor_invariants.end())
								{
									const auto lcit = loop_cursors.find(dst);
									if (lcit == loop_cursors.end() || dst == m_fn.entry.value)
									{
										*out_postfp_ok = false;
										return;
									}
									if (b != lcit->second.latch_block)
									{
										for (const auto& inv: hit->second)
										{
											const OptInterval iv1 =
												EvalPlaceIv(PlaceId::FromIndex(inv.p1), edge_st);
											const OptInterval iv2 =
												EvalPlaceIv(PlaceId::FromIndex(inv.p2), edge_st);
											if (!iv1.known || iv1.lo != 0 || iv1.hi != 0
											    || !iv2.known || iv2.lo != 0 || iv2.hi != 0)
											{
												*out_postfp_ok = false;
												return;
											}
										}
									}
								}
								if (!is_sub_state(edge_st, src_in[dst]))
								{
									*out_postfp_ok = false;
									return;
								}
								if (block_has_phi[dst])
								{
									const auto     pit   = src_preds.find(dst);
									const IrState* sup_p = nullptr;
									if (pit != src_preds.end())
										for (const auto& [cbid, cst]: pit->second)
											if (cbid == b)
											{
												sup_p = &cst;
												break;
											}
									if (!sup_p || !is_sub_state(edge_st, *sup_p))
									{
										*out_postfp_ok = false;
										return;
									}
								}
								continue;
							}
							if (block_has_phi[dst])
							{
								auto& vec = dst_preds[dst];
								bool  upd = false;
								for (auto& [p_bid, p_st]: vec)
									if (p_bid == b)
									{
										p_st = edge_st;
										upd  = true;
										break;
									}
								if (!upd)
									vec.emplace_back(b, edge_st);
							}
							if (!dst_in[dst].reachable)
								dst_in[dst] = std::move(edge_st);
							else
								dst_in[dst] = JoinStates(dst_in[dst], edge_st, false);
						}
					}
				};

				auto verify_full_postfp = [&](const std::vector<IrState>& cand_in,
				                              const PredStateMap&         cand_preds) -> bool
				{
					if (m_fn.entry.IsValid()
					    && hdr_cursor_invariants.count(m_fn.entry.value) != 0)
						return false;
					std::vector<IrState> unused_in;
					PredStateMap         unused_preds;
					bool                 ok = false;
					run_one_eval(cand_in, cand_preds, unused_in, unused_preds, false, &ok);
					return ok;
				};

				// Ascending fixpoint iteration with widening to TRUE convergence (`F(S) <= S`
				// across every block, every Phi predecessor edge, and every IrState field!).
				// Whenever an outer-loop re-entry violates a speculative pass-0 cursor pair
				// `(dst, p1, p2)`, ban that pair and restart ascending fixpoint cleanly so no
				// downstream block ever retains stale cursor facts!
				struct CursorPairKey
				{
					std::uint32_t hdr = 0;
					std::uint32_t p1  = 0;
					std::uint32_t p2  = 0;
					bool          operator<(const CursorPairKey& o) const
					{
						if (hdr != o.hdr)
							return hdr < o.hdr;
						if (p1 != o.p1)
							return p1 < o.p1;
						return p2 < o.p2;
					}
				};
				const IrState entry_init =
					(m_fn.entry.IsValid() && m_fn.entry.value < block_in.size())
						? block_in[m_fn.entry.value]
						: IrState{};
				std::set<CursorPairKey>    banned_cursor_pairs;
				int                        cursor_restarts = 0;
				bool                       converged       = false;
				std::vector<std::uint32_t> block_updates(m_fn.blocks.size(), 0);
				for (int pass = 0; pass < 64; ++pass)
				{
					bool any_changed         = false;
					bool restart_for_cursors = false;
					for (std::uint32_t b: rpo)
					{
						if (!block_in[b].reachable || block_in[b].contradictory)
							continue;
						IrState st              = block_in[b];
						st.cur_block            = b;
						st.mem_written_in_block = false;
						st.written_places_in_block.clear();
						if (pass == 0)
						{
							// At `pass == 0`, only non-backedge predecessors reached in pass 0
							// have contributed to `block_in[b]`; any pair violated on a later
							// outer-loop re-entry is banned and triggers a clean restart (and
							// `verify_full_postfp` independently validates every external edge!).
							if (auto lcit = loop_cursors.find(b); lcit != loop_cursors.end())
							{
								std::vector<std::pair<std::uint32_t, KernelInt128>> zero_inits;
								for (const auto& [pid, step]: lcit->second.steps)
								{
									const OptInterval iv = EvalPlaceIv(PlaceId::FromIndex(pid), st);
									if (iv.known && iv.lo == 0 && iv.hi == 0)
										zero_inits.emplace_back(pid, step);
								}
								for (std::size_t i = 0; i < zero_inits.size(); ++i)
									for (std::size_t j = i + 1; j < zero_inits.size(); ++j)
									{
										const std::uint32_t p1 = zero_inits[i].first;
										const std::uint32_t p2 = zero_inits[j].first;
										if (banned_cursor_pairs.count(CursorPairKey{b, p1, p2})
										    != 0)
											continue;
										const std::uint32_t a1 =
											InternAtom(AtomKey{KernelIrVarKind::Place, p1});
										const std::uint32_t a2 =
											InternAtom(AtomKey{KernelIrVarKind::Place, p2});
										const KernelInt128 s1 = zero_inits[i].second;
										const KernelInt128 s2 = zero_inits[j].second;
										HdrCursorInvariant inv;
										inv.p1  = p1;
										inv.p2  = p2;
										inv.le1 = NormalizeLinearConstraint(
											KernelLinearConstraint{{{a1, s2}, {a2, -s1}}, 0});
										inv.le2 = NormalizeLinearConstraint(
											KernelLinearConstraint{{{a2, s1}, {a1, -s2}}, 0});
										hdr_cursor_invariants[b].push_back(std::move(inv));
									}
							}
						}
						if (auto hit = hdr_cursor_invariants.find(b);
						    hit != hdr_cursor_invariants.end())
						{
							for (const auto& inv: hit->second)
							{
								AddLinearFact(st, inv.le1);
								AddLinearFact(st, inv.le2);
							}
						}

						if (block_has_phi[b])
						{
							const auto pit = pred_states.find(b);
							for (InstructionId iid = m_fn.blocks[b].first_instruction;
							     iid.IsValid();)
							{
								if (iid.value >= m_fn.instructions.size())
									break;
								const VerificationInstruction& inst = m_fn.instructions[iid.value];
								if (inst.operation == VerificationOperation::Phi
								    && inst.result.IsValid() && pit != pred_states.end())
								{
									bool          have = false;
									OptInterval   joined_iv;
									IrFloatBounds joined_f;
									bool          have_f = false;
									for (std::uint32_t k = 0; k < inst.phi_input_count; ++k)
									{
										const std::uint32_t idx = inst.first_phi_input + k;
										if (idx >= m_fn.phi_inputs.size())
											continue;
										const VerificationPhiInput& phi = m_fn.phi_inputs[idx];
										for (const auto& [p_bid, p_st]: pit->second)
										{
											if (p_bid != phi.predecessor.value || !p_st.reachable
											    || p_st.contradictory)
												continue;
											const OptInterval piv = EvalValIv(phi.value, p_st);
											joined_iv =
												have ? JoinOptIv(joined_iv, piv) : piv;
											have = true;
											const IrFloatBounds pf = EvalFloat(phi.value, p_st);
											joined_f =
												have_f ? JoinFloatBounds(joined_f, pf) : pf;
											have_f = true;
										}
									}
									if (have && joined_iv.known)
										st.val_iv[inst.result.value] = joined_iv;
									if (have_f
									    && (joined_f.finite || joined_f.has_lo
									        || joined_f.has_hi))
										st.val_float[inst.result.value] = joined_f;
									if (inst.phi_input_count == 2
									    && inst.first_phi_input + 1 < m_fn.phi_inputs.size()
									    && st.disj_facts.size() < 32)
									{
										const VerificationPhiInput& pi0 =
											m_fn.phi_inputs[inst.first_phi_input];
										const VerificationPhiInput& pi1 =
											m_fn.phi_inputs[inst.first_phi_input + 1];
										const IrState* ps0 = nullptr;
										const IrState* ps1 = nullptr;
										for (const auto& [p_bid, p_st]: pit->second)
										{
											if (p_bid == pi0.predecessor.value && p_st.reachable
											    && !p_st.contradictory)
												ps0 = &p_st;
											else if (p_bid == pi1.predecessor.value
											         && p_st.reachable && !p_st.contradictory)
												ps1 = &p_st;
										}
										if (ps0 && ps1)
										{
											const LinearForm rlf =
												ExtractLinearForm(inst.result, st, true);
											const LinearForm lf0 =
												ExtractLinearForm(pi0.value, *ps0, true);
											const LinearForm lf1 =
												ExtractLinearForm(pi1.value, *ps1, true);
											if (rlf.valid && lf0.valid && lf1.valid)
											{
												std::vector<KernelLinearConstraint> arm0;
												std::vector<KernelLinearConstraint> arm1;
												KernelLinearConstraint              c1;
												KernelLinearConstraint              c2;
												if (MakeDiffLe(rlf, lf0, 0, c1))
													arm0.push_back(c1);
												if (MakeDiffLe(lf0, rlf, 0, c2))
													arm0.push_back(c2);
												for (const auto& f0: ps0->linear_facts)
												{
													bool in_both = false;
													for (const auto& f1: ps1->linear_facts)
														if (LinearConstraintEqual(f0, f1))
														{
															in_both = true;
															break;
														}
													if (!in_both && arm0.size() < 8)
														arm0.push_back(f0);
												}
												if (MakeDiffLe(rlf, lf1, 0, c1))
													arm1.push_back(c1);
												if (MakeDiffLe(lf1, rlf, 0, c2))
													arm1.push_back(c2);
												for (const auto& f1: ps1->linear_facts)
												{
													bool in_both = false;
													for (const auto& f0: ps0->linear_facts)
														if (LinearConstraintEqual(f1, f0))
														{
															in_both = true;
															break;
														}
													if (!in_both && arm1.size() < 8)
														arm1.push_back(f1);
												}
												if (!arm0.empty() && !arm1.empty())
													st.disj_facts.emplace_back(
														std::move(arm0), std::move(arm1));
											}
										}
									}
								}
								iid = inst.next;
							}
						}

						for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
						{
							if (iid.value >= m_fn.instructions.size())
								break;
							const VerificationInstruction& inst = m_fn.instructions[iid.value];
							if (!st.contradictory)
								StepInstruction(inst, st, &pred_states);
							iid = inst.next;
						}

						if (st.contradictory)
							continue;

						const VerificationTerminator& term = m_fn.blocks[b].terminator;
						for (std::uint32_t e = 0; e < term.edge_count; ++e)
						{
							const std::uint32_t eidx = term.first_edge + e;
							if (eidx >= m_fn.edges.size())
								continue;
							const VerificationEdge& edge = m_fn.edges[eidx];
							if (!edge.to.IsValid() || edge.to.value >= m_fn.blocks.size())
								continue;
							IrState edge_st = st;
							if (edge.kind == VerificationEdgeKind::True
							    && term.value.IsValid())
								RefineCond(term.value, true, edge_st, &pred_states);
							else if (edge.kind == VerificationEdgeKind::False
							         && term.value.IsValid())
								RefineCond(term.value, false, edge_st, &pred_states);
							else if (edge.kind == VerificationEdgeKind::Case
							         && term.value.IsValid())
							{
								const KernelInt128 lo =
									edge.case_lower_negative
										? -static_cast<KernelInt128>(edge.case_lower)
										: static_cast<KernelInt128>(edge.case_lower);
								const KernelInt128 hi =
									edge.case_upper_negative
										? -static_cast<KernelInt128>(edge.case_upper)
										: static_cast<KernelInt128>(edge.case_upper);
								TightenValAndAlias(
									term.value, OptInterval::Range(lo, hi), edge_st);
								const LinearForm lf =
									ExtractLinearForm(term.value, edge_st, true);
								if (lf.valid)
								{
									LinearForm c_hi;
									c_hi.valid    = true;
									c_hi.constant = hi;
									LinearForm c_lo;
									c_lo.valid    = true;
									c_lo.constant = lo;
									KernelLinearConstraint le_c;
									KernelLinearConstraint ge_c;
									if (MakeDiffLe(lf, c_hi, 0, le_c))
										AddLinearFact(edge_st, le_c);
									if (MakeDiffLe(c_lo, lf, 0, ge_c))
										AddLinearFact(edge_st, ge_c);
									PropagateLinearBounds(edge_st);
								}
							}
							if (edge_st.contradictory)
								continue;
							const std::uint32_t dst         = edge.to.value;
							// Check if this non-backedge entry into a loop header invalidates
							// any speculative pass-0 cursor invariant (e.g., nested outer-loop
							// re-entry resetting only one cursor).
							if (auto hit = hdr_cursor_invariants.find(dst);
							    hit != hdr_cursor_invariants.end())
							{
								const auto lcit = loop_cursors.find(dst);
								if (lcit != loop_cursors.end() && b != lcit->second.latch_block)
								{
									for (const auto& inv: hit->second)
									{
										const OptInterval iv1 =
											EvalPlaceIv(PlaceId::FromIndex(inv.p1), edge_st);
										const OptInterval iv2 =
											EvalPlaceIv(PlaceId::FromIndex(inv.p2), edge_st);
										if (!iv1.known || iv1.lo != 0 || iv1.hi != 0
										    || !iv2.known || iv2.lo != 0 || iv2.hi != 0)
										{
											banned_cursor_pairs.insert(
												CursorPairKey{dst, inv.p1, inv.p2});
											restart_for_cursors = true;
										}
									}
								}
							}
							const bool          is_backedge = rpo_pos[dst] <= rpo_pos[b];
							const bool          widen_now =
								(is_backedge && pass >= 1) || (block_updates[dst] >= 12)
								|| (pass >= 24);
							const bool          drop_rel =
								(is_backedge && pass >= 12) || (block_updates[dst] >= 18)
								|| (pass >= 32);
							if (block_has_phi[dst])
							{
								auto& vec = pred_states[dst];
								bool  upd = false;
								for (auto& [p_bid, p_st]: vec)
									if (p_bid == b)
									{
										if (!is_sub_state(edge_st, p_st))
										{
											p_st = JoinStates(p_st, edge_st, widen_now, drop_rel);
											++block_updates[dst];
											any_changed = true;
										}
										upd = true;
										break;
									}
								if (!upd)
								{
									vec.emplace_back(b, edge_st);
									++block_updates[dst];
									any_changed = true;
								}
							}
							if (!block_in[dst].reachable)
							{
								block_in[dst] = std::move(edge_st);
								any_changed   = true;
							}
							else if (!is_sub_state(edge_st, block_in[dst]))
							{
								block_in[dst] =
									JoinStates(block_in[dst], edge_st, widen_now, drop_rel);
								++block_updates[dst];
								any_changed = true;
							}
						}
						if (restart_for_cursors)
							break;
					}
					if (restart_for_cursors)
					{
						hdr_cursor_invariants.clear();
						if (cursor_restarts < 8)
						{
							++cursor_restarts;
							block_in.assign(m_fn.blocks.size(), IrState{});
							if (m_fn.entry.IsValid() && m_fn.entry.value < block_in.size())
								block_in[m_fn.entry.value] = entry_init;
							pred_states.clear();
							std::fill(block_updates.begin(), block_updates.end(), 0u);
							pass = -1;
							continue;
						}
						// Exhausted cursor restart budget: disable all cursor invariants and
						// fall back to conservative clean post-fixpoint.
						loop_cursors.clear();
						break;
					}
					if (!any_changed && pass >= 1)
					{
						converged = true;
						break;
					}
				}

				// Fallback if pathological CFG did not converge in 64 passes: widen every
				// non-entry reachable block to sound `Top` (declared intervals only, zero
				// relational assumptions) which is ALWAYS a valid abstract post-fixpoint!
				if (!converged || !verify_full_postfp(block_in, pred_states))
				{
					IrState top_st;
					top_st.reachable = true;
					for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
					{
						const OptInterval iv =
							KernelDeclaredInterval(m_module, m_fn.places[pi].type);
						if (iv.known)
							top_st.place_iv[pi] = iv;
					}
					for (std::uint32_t b: rpo)
						if (b != m_fn.entry.value)
							block_in[b] = top_st;
					pred_states.clear();
					hdr_cursor_invariants.clear();
					for (std::uint32_t b: rpo)
						if (block_has_phi[b])
							for (std::uint32_t p: preds[b])
								pred_states[b].emplace_back(p, top_st);
				}

				// Sound descending interval narrowing (Cousot & Cousot): on functions with
				// back-edges, iteratively recompute BOTH `narrow_in` AND fresh `narrow_preds`,
				// tighten `candidate[b].place_iv`, and validate the COMPLETE abstract
				// post-fixpoint `verify_full_postfp(candidate, cand_preds)` before adopting!
				if (has_backedge)
				{
					std::vector<IrState> candidate  = block_in;
					PredStateMap         cand_preds = pred_states;
					bool                 any_tight  = false;
					for (int nstep = 0; nstep < 6; ++nstep)
					{
						std::vector<IrState> narrow_in;
						PredStateMap         narrow_preds;
						run_one_eval(candidate, cand_preds, narrow_in, narrow_preds, false);
						bool step_tight = false;
						for (std::uint32_t b: rpo)
						{
							if (!candidate[b].reachable || !narrow_in[b].reachable)
								continue;
							for (const auto& [pid, niv]: narrow_in[b].place_iv)
							{
								if (!niv.known)
									continue;
								const OptInterval cur =
									EvalPlaceIv(PlaceId::FromIndex(pid), candidate[b]);
								if (!cur.known || niv.lo > cur.lo || niv.hi < cur.hi)
								{
									bool              contr = false;
									const OptInterval inter = IntersectOptIv(cur, niv, contr);
									if (!contr && inter.known)
									{
										candidate[b].place_iv[pid] = inter;
										step_tight                 = true;
										any_tight                  = true;
									}
								}
							}
						}
						cand_preds = std::move(narrow_preds);
						if (!step_tight)
							break;
					}
					if (any_tight && verify_full_postfp(candidate, cand_preds))
					{
						block_in    = std::move(candidate);
						pred_states = std::move(cand_preds);
					}
				}

				// Final recording pass over the verified abstract post-fixpoint!
				{
					std::vector<IrState> unused_in;
					PredStateMap         unused_preds;
					run_one_eval(block_in, pred_states, unused_in, unused_preds, true);
					// Any `needed_inst` in a block not visited by RPO is statically unreachable.
					std::vector<bool> in_rpo(m_fn.blocks.size(), false);
					for (std::uint32_t b: rpo)
						in_rpo[b] = true;
					for (std::uint32_t b = 0; b < m_fn.blocks.size(); ++b)
					{
						if (in_rpo[b])
							continue;
						for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
						{
							if (iid.value >= m_fn.instructions.size())
								break;
							if (needed_insts.count(iid.value) != 0)
								m_unreachable_insts.insert(iid.value);
							iid = m_fn.instructions[iid.value].next;
						}
					}
				}
			}

			static void CollectUsedFarkasRefs(
				const KernelFarkasCertificate&     cert,
				std::unordered_set<std::uint32_t>& used_base,
				std::unordered_set<std::uint32_t>& used_disj
			)
			{
				if (cert.nodes.empty() || cert.root >= cert.nodes.size())
					return;
				std::vector<std::uint32_t>        work{cert.root};
				std::unordered_set<std::uint32_t> visited;
				while (!work.empty() && visited.size() < 4096)
				{
					const std::uint32_t nid = work.back();
					work.pop_back();
					if (!visited.insert(nid).second || nid >= cert.nodes.size())
						continue;
					const KernelProofNode& n = cert.nodes[nid];
					switch (n.kind)
					{
						case KernelProofNode::Kind::FarkasLeaf:
							for (const auto& [cid, lam]: n.farkas.multipliers)
								if (cid < cert.base_constraints.size())
									used_base.insert(cid);
							break;
						case KernelProofNode::Kind::SmallDomainCheck:
							{
								std::unordered_set<std::uint32_t>                    box_vars;
								std::vector<std::pair<std::uint32_t, KernelInt128>>  net_terms;
								for (const auto& [v, box]: n.small_domain_boxes)
									box_vars.insert(v);
								for (std::uint32_t cid = 0; cid < cert.base_constraints.size();
								     ++cid)
								{
									// Check BOTH raw terms AND net (merged/cancelled) terms so
									// any constraint that could contribute to unary bound
									// derivation or point refutation (including cancelling terms
									// such as `x - x - y <= -256`) MUST pass provenance checking!
									bool all_raw_in = true;
									for (const auto& [v, c]: cert.base_constraints[cid].terms)
										if (c != 0 && box_vars.count(v) == 0)
										{
											all_raw_in = false;
											break;
										}
									bool all_net_in = true;
									if (ComputeConstraintNetTerms(
											cert.base_constraints[cid], net_terms))
									{
										for (const auto& [v, c]: net_terms)
											if (c != 0 && box_vars.count(v) == 0)
											{
												all_net_in = false;
												break;
											}
									}
									if (all_raw_in || all_net_in)
										used_base.insert(cid);
								}
								break;
							}
						case KernelProofNode::Kind::IntBoundSplit:
							work.push_back(n.left_child);
							work.push_back(n.right_child);
							break;
						case KernelProofNode::Kind::DisjunctionSplit:
							used_disj.insert(n.disjunction_index);
							work.push_back(n.left_child);
							work.push_back(n.right_child);
							break;
					}
				}
			}

			// Structurally verify that a 2-input Boolean Phi in `fn` is an exact
			// short-circuit `lhs && rhs` (`out_bc == false`) or `lhs || rhs` (`out_bc == true`)
			// diamond:
			//   - `M = def.block` is not `fn.entry` and has EXACTLY 2 incoming edges
			//     (from distinct predecessors `b_const` and `b_rhs`).
			//   - `b_rhs` is not `fn.entry`, has EXACTLY 1 incoming edge across `fn` (the
			//     `True`/`False` branch from `B_split` on `out_lhs`), and EXACTLY 1 outgoing
			//     edge (`b_rhs -> M`).
			//   - `B_split` has 2 outgoing edges (the complementary polarities), and either:
			//       (A) `b_const == B_split` and `B_split`'s const-polarity edge goes directly
			//           to `M`, OR
			//       (B) `b_const != fn.entry`, `B_split`'s const-polarity edge goes to `b_const`,
			//           `b_const` has EXACTLY 1 incoming edge across `fn` (that edge from
			//           `B_split`), and `b_const` has EXACTLY 1 outgoing edge (`b_const -> M`).
			// Declining reconstruction whenever this exact CFG structure is absent prevents
			// shared-constant CFG shapes (e.g. `a ? (b ? r : false) : false`) from dropping
			// an outer condition `a`!
			static bool TryMatchShortCircuitPhi(
				const VerificationFunction&    fn,
				const VerificationInstruction& def,
				bool&                          out_bc,
				ValueId&                       out_lhs,
				ValueId&                       out_rhs
			)
			{
				if (def.operation != VerificationOperation::Phi || def.phi_input_count != 2u
				    || def.first_phi_input + 1u >= fn.phi_inputs.size() || !def.block.IsValid()
				    || def.block.value >= fn.blocks.size() || def.block == fn.entry)
					return false;
				const VerificationPhiInput& p0 = fn.phi_inputs[def.first_phi_input];
				const VerificationPhiInput& p1 = fn.phi_inputs[def.first_phi_input + 1u];
				auto is_bconst = [&](ValueId xv, bool& bval) -> bool
				{
					if (!xv.IsValid() || xv.value >= fn.values.size())
						return false;
					const InstructionId xd = fn.values[xv.value].definition;
					if (xd.IsValid() && xd.value < fn.instructions.size()
					    && fn.instructions[xd.value].operation
					           == VerificationOperation::BoolConstant)
					{
						bval = fn.instructions[xd.value].immediate != 0;
						return true;
					}
					return false;
				};
				bool    bc      = false;
				ValueId rhs_v   = ValueId::Invalid();
				BlockId b_const = BlockId::Invalid();
				BlockId b_rhs   = BlockId::Invalid();
				if (is_bconst(p0.value, bc))
				{
					b_const = p0.predecessor;
					b_rhs   = p1.predecessor;
					rhs_v   = p1.value;
				}
				else if (is_bconst(p1.value, bc))
				{
					b_const = p1.predecessor;
					b_rhs   = p0.predecessor;
					rhs_v   = p0.value;
				}
				else
					return false;

				if (!rhs_v.IsValid() || !b_const.IsValid() || !b_rhs.IsValid()
				    || b_const == b_rhs || b_const.value >= fn.blocks.size()
				    || b_rhs.value >= fn.blocks.size() || b_rhs == fn.entry)
					return false;

				const BlockId M = def.block;
				// Verify `M` has EXACTLY 2 incoming edges: one from `b_const`, one from `b_rhs`.
				std::size_t m_in_total = 0;
				bool        m_from_c   = false;
				bool        m_from_r   = false;
				// Verify `b_rhs` has EXACTLY 1 incoming edge across `fn`.
				std::size_t             rhs_in_total = 0;
				const VerificationEdge* e_rhs        = nullptr;
				for (const VerificationEdge& edge: fn.edges)
				{
					if (edge.to == M)
					{
						++m_in_total;
						if (edge.from == b_const)
							m_from_c = true;
						else if (edge.from == b_rhs)
							m_from_r = true;
					}
					if (edge.to == b_rhs)
					{
						++rhs_in_total;
						e_rhs = &edge;
					}
				}
				if (m_in_total != 2u || !m_from_c || !m_from_r || rhs_in_total != 1u || !e_rhs)
					return false;

				const VerificationEdgeKind want_rhs_kind =
					bc ? VerificationEdgeKind::False : VerificationEdgeKind::True;
				const VerificationEdgeKind want_const_kind =
					bc ? VerificationEdgeKind::True : VerificationEdgeKind::False;
				if (e_rhs->kind != want_rhs_kind || !e_rhs->from.IsValid()
				    || e_rhs->from.value >= fn.blocks.size())
					return false;

				// Verify `b_rhs` has EXACTLY 1 outgoing edge going directly to `M`.
				const VerificationTerminator& rhs_term = fn.blocks[b_rhs.value].terminator;
				if (rhs_term.edge_count != 1u || rhs_term.first_edge >= fn.edges.size()
				    || fn.edges[rhs_term.first_edge].to != M)
					return false;

				// Verify `B_split` has a valid branch condition and EXACTLY 2 outgoing edges
				// with complementary polarities (`e_rhs` and `e_const`).
				const BlockId                 b_split    = e_rhs->from;
				const VerificationTerminator& split_term = fn.blocks[b_split.value].terminator;
				if (!split_term.value.IsValid() || split_term.edge_count != 2u
				    || split_term.first_edge + 1u >= fn.edges.size())
					return false;
				const VerificationEdge& se0     = fn.edges[split_term.first_edge];
				const VerificationEdge& se1     = fn.edges[split_term.first_edge + 1u];
				const VerificationEdge* e_const = nullptr;
				if (&se0 == e_rhs && se1.kind == want_const_kind)
					e_const = &se1;
				else if (&se1 == e_rhs && se0.kind == want_const_kind)
					e_const = &se0;
				else
					return false;

				// Case A: direct short-circuit edge `B_split -> M` (`b_const == B_split`).
				if (b_const == b_split)
				{
					if (e_const->to != M)
						return false;
				}
				else
				{
					// Case B: dedicated constant block `b_const` entered ONLY from `B_split`
					// via `e_const` and exiting ONLY to `M`.
					if (b_const == fn.entry || e_const->to != b_const)
						return false;
					std::size_t const_in_total = 0;
					for (const VerificationEdge& edge: fn.edges)
						if (edge.to == b_const)
							++const_in_total;
					if (const_in_total != 1u)
						return false;
					const VerificationTerminator& const_term =
						fn.blocks[b_const.value].terminator;
					if (const_term.edge_count != 1u || const_term.first_edge >= fn.edges.size()
					    || fn.edges[const_term.first_edge].to != M)
						return false;
				}

				out_bc  = bc;
				out_lhs = split_term.value;
				out_rhs = rhs_v;
				return true;
			}

			void AddNegatedConditionConstraints(
				ValueId                                                  cond,
				bool                                                     negate,
				const IrState&                                           st,
				const std::unordered_map<std::uint32_t, std::uint32_t>&  atom_to_smt_var,
				std::vector<KernelLinearConstraint>&                     J,
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>&               D,
				unsigned                                                 depth = 0
			) const
			{
				if (depth > 12 || !cond.IsValid() || cond.value >= m_fn.values.size())
					return;
				const InstructionId did = m_fn.values[cond.value].definition;
				if (!did.IsValid() || did.value >= m_fn.instructions.size())
					return;
				const VerificationInstruction& def = m_fn.instructions[did.value];
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				if (def.operation == VerificationOperation::LogicalNot)
				{
					AddNegatedConditionConstraints(
						op(0), !negate, st, atom_to_smt_var, J, D, depth + 1);
					return;
				}
				// Handle structurally verified short-circuit `&&` / `||` Phi inside negated
				// conditions (e.g. `!(a >= lo && a <= hi)` => `(a < lo) || (a > hi)`).
				{
					bool    bc    = false;
					ValueId lhs_v = ValueId::Invalid();
					ValueId rhs_v = ValueId::Invalid();
					if (TryMatchShortCircuitPhi(m_fn, def, bc, lhs_v, rhs_v))
					{
						// If `(bc == false && negate)` (i.e. `!(lhs && rhs)` => `!lhs || !rhs`)
						// or `(bc == true && !negate)` (i.e. `lhs || rhs`): emit disjunction!
						if ((bc == false && negate) || (bc == true && !negate))
						{
							std::vector<KernelLinearConstraint> ja;
							std::vector<KernelLinearConstraint> jb;
							std::vector<std::pair<
								std::vector<KernelLinearConstraint>,
								std::vector<KernelLinearConstraint>>>
							    da_sub;
							std::vector<std::pair<
								std::vector<KernelLinearConstraint>,
								std::vector<KernelLinearConstraint>>>
							    db_sub;
							AddNegatedConditionConstraints(
								lhs_v, negate, st, atom_to_smt_var, ja, da_sub, depth + 1);
							AddNegatedConditionConstraints(
								rhs_v, negate, st, atom_to_smt_var, jb, db_sub, depth + 1);
							// Only emit unconditional 2-way disjunction `ja || jb` when BOTH
							// children are pure conjunctions (never promote nested child
							// disjunctions `da_sub`/`db_sub` unconditionally, because
							// `(A || B) || C` does NOT imply `A || B`!).
							if (da_sub.empty() && db_sub.empty() && !ja.empty() && !jb.empty())
								D.emplace_back(std::move(ja), std::move(jb));
						}
						else
						{
							// `lhs && rhs` (or `!(lhs || rhs)` => `!lhs && !rhs`): both hold!
							AddNegatedConditionConstraints(
								lhs_v, negate, st, atom_to_smt_var, J, D, depth + 1);
							AddNegatedConditionConstraints(
								rhs_v, negate, st, atom_to_smt_var, J, D, depth + 1);
						}
						return;
					}
				}
				// Handle bare Boolean `Parameter`/`Load` values (`b == true` => `-b <= -1`,
				// `b == false` => `b <= 0`).
				if ((def.operation == VerificationOperation::Parameter
				     || def.operation == VerificationOperation::Load)
				    && cond.value < m_fn.values.size())
				{
					const VerificationTypeId ctid = m_fn.values[cond.value].type;
					if (ctid.IsValid() && ctid.value < m_module.types.size()
					    && m_module.types[ctid.value].kind == VerificationTypeKind::Bool)
					{
						LinearForm bf;
						if (MapValueToSmtLinearForm(cond, st, atom_to_smt_var, bf, false))
						{
							LinearForm             zero_lf;
							LinearForm             one_lf;
							KernelLinearConstraint c1;
							zero_lf.valid   = true;
							one_lf.valid    = true;
							one_lf.constant = 1;
							if (!negate)
							{
								if (MakeDiffLe(one_lf, bf, 0, c1))
									J.push_back(c1);
							}
							else
							{
								if (MakeDiffLe(bf, zero_lf, 0, c1))
									J.push_back(c1);
							}
						}
						return;
					}
				}
				VerificationOperation eff = def.operation;
				if (negate)
				{
					switch (eff)
					{
						case VerificationOperation::Equal:
							eff = VerificationOperation::NotEqual;
							break;
						case VerificationOperation::NotEqual:
							eff = VerificationOperation::Equal;
							break;
						case VerificationOperation::Less:
							eff = VerificationOperation::GreaterEqual;
							break;
						case VerificationOperation::LessEqual:
							eff = VerificationOperation::Greater;
							break;
						case VerificationOperation::Greater:
							eff = VerificationOperation::LessEqual;
							break;
						case VerificationOperation::GreaterEqual:
							eff = VerificationOperation::Less;
							break;
						default: return;
					}
				}
				LinearForm lf;
				LinearForm rf;
				if (!MapValueToSmtLinearForm(op(0), st, atom_to_smt_var, lf, false)
				    || !MapValueToSmtLinearForm(op(1), st, atom_to_smt_var, rf, false))
					return;
				KernelLinearConstraint c1;
				KernelLinearConstraint c2;
				switch (eff)
				{
					case VerificationOperation::Equal:
						if (MakeDiffLe(lf, rf, 0, c1))
							J.push_back(c1);
						if (MakeDiffLe(rf, lf, 0, c2))
							J.push_back(c2);
						break;
					case VerificationOperation::NotEqual:
						if (MakeDiffLe(lf, rf, -1, c1) && MakeDiffLe(rf, lf, -1, c2))
							D.push_back({{c1}, {c2}});
						break;
					case VerificationOperation::Less:
						if (MakeDiffLe(lf, rf, -1, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::LessEqual:
						if (MakeDiffLe(lf, rf, 0, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::Greater:
						if (MakeDiffLe(rf, lf, -1, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::GreaterEqual:
						if (MakeDiffLe(rf, lf, 0, c1))
							J.push_back(c1);
						break;
					default: break;
				}
			}

			void AddNegatedObligationConstraints(
				const VerificationInstruction&                          inst,
				VerificationObligationKind                              kind,
				std::uint32_t                                           clause_index,
				const IrState&                                          st,
				const std::unordered_map<std::uint32_t, std::uint32_t>& atom_to_smt_var,
				std::vector<KernelLinearConstraint>&                    J,
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>&              D
			) const
			{
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[inst.first_operand + i]
					         : ValueId::Invalid();
				};
				auto map_val_lf = [&](ValueId v, LinearForm& out) -> bool
				{
					return MapValueToSmtLinearForm(v, st, atom_to_smt_var, out, false);
				};
				auto map_len_lf = [&](ValueId seq, LinearForm& out) -> bool
				{
					if (!seq.IsValid() || seq.value >= m_fn.values.size())
						return false;
					const VerificationTypeId stid = m_fn.values[seq.value].type;
					if (stid.IsValid() && stid.value < m_module.types.size()
					    && m_module.types[stid.value].kind == VerificationTypeKind::Array)
					{
						out.valid    = true;
						out.constant =
							static_cast<KernelInt128>(m_module.types[stid.value].array_length);
						out.terms.clear();
						return true;
					}
					if (auto ait = st.val_place_alias.find(seq.value);
					    ait != st.val_place_alias.end())
					{
						if (auto aid = FindAtom(AtomKey{KernelIrVarKind::PlaceLength, ait->second}))
							if (auto sit = atom_to_smt_var.find(*aid);
							    sit != atom_to_smt_var.end())
							{
								out.valid    = true;
								out.constant = 0;
								out.terms    = {{sit->second, 1}};
								return true;
							}
						const std::uint32_t cp = CanonicalPlaceLen(ait->second, st);
						if (cp != ait->second)
							if (auto aid = FindAtom(AtomKey{KernelIrVarKind::PlaceLength, cp}))
								if (auto sit = atom_to_smt_var.find(*aid);
								    sit != atom_to_smt_var.end())
								{
									out.valid    = true;
									out.constant = 0;
									out.terms    = {{sit->second, 1}};
									return true;
								}
					}
					if (auto aid = FindAtom(AtomKey{KernelIrVarKind::ValueLength, seq.value}))
						if (auto sit = atom_to_smt_var.find(*aid); sit != atom_to_smt_var.end())
						{
							out.valid    = true;
							out.constant = 0;
							out.terms    = {{sit->second, 1}};
							return true;
						}
					return false;
				};
				LinearForm zero_lf;
				zero_lf.valid = true;

				switch (kind)
				{
					case VerificationObligationKind::Assert:
					case VerificationObligationKind::EnsuresClause:
					case VerificationObligationKind::LoopInvariant:
					case VerificationObligationKind::StructInvariant:
					case VerificationObligationKind::RefinementHolds:
						AddNegatedConditionConstraints(
							op(0), true, st, atom_to_smt_var, J, D);
						break;
					case VerificationObligationKind::IndexInBounds:
						{
							LinearForm idx_lf;
							LinearForm len_lf;
							if (map_val_lf(op(1), idx_lf) && map_len_lf(op(0), len_lf))
							{
								KernelLinearConstraint neg_lo;
								KernelLinearConstraint neg_hi;
								if (MakeDiffLe(idx_lf, zero_lf, -1, neg_lo)
								    && MakeDiffLe(len_lf, idx_lf, 0, neg_hi))
								{
									D.push_back({{neg_lo}, {neg_hi}});
									const OptInterval iiv = EvalValIv(op(1), st);
									if (iiv.known && iiv.lo >= 0)
										J.push_back(neg_hi);
								}
							}
							break;
						}
					case VerificationObligationKind::SubSliceInBounds:
						{
							LinearForm s_lf;
							LinearForm e_lf;
							LinearForm len_lf;
							if (map_val_lf(op(1), s_lf) && map_val_lf(op(2), e_lf)
							    && map_len_lf(op(0), len_lf))
							{
								KernelLinearConstraint c_neg;
								KernelLinearConstraint c_se;
								KernelLinearConstraint c_el;
								if (MakeDiffLe(s_lf, zero_lf, -1, c_neg)
								    && MakeDiffLe(e_lf, s_lf, -1, c_se)
								    && MakeDiffLe(len_lf, e_lf, -1, c_el))
								{
									// Soundness: negation of `0 <= s <= e <= len` is the 3-way
									// disjunction `c_neg || c_se || c_el`. Only reduce to a 2-way
									// disjunction (or unit constraint) by dropping alternatives
									// independently refuted by VerificationIR!
									const OptInterval siv   = EvalValIv(op(1), st);
									const OptInterval eiv   = EvalValIv(op(2), st);
									const OptInterval leniv = EvalLenIv(op(0), st);
									const bool        ref_neg = (siv.known && siv.lo >= 0);
									bool              ref_se  =
										(siv.known && eiv.known && siv.hi <= eiv.lo);
									bool              ref_el  =
										(eiv.known && leniv.known && eiv.hi <= leniv.lo);
									const LinearForm s_ir = ExtractLinearFormConst(op(1), st);
									const LinearForm e_ir = ExtractLinearFormConst(op(2), st);
									if (!ref_se && s_ir.valid && e_ir.valid)
									{
										KernelLinearConstraint le_se;
										if (MakeDiffLe(s_ir, e_ir, 0, le_se)
										    && IsLinearConEntailedByIr(le_se, st))
											ref_se = true;
									}
									if (!ref_el && e_ir.valid)
									{
										LinearForm len_ir;
										const ValueId seq = op(0);
										if (seq.IsValid() && seq.value < m_fn.values.size())
										{
											if (auto ait = st.val_place_alias.find(seq.value);
											    ait != st.val_place_alias.end())
											{
												if (auto aid = FindAtom(AtomKey{
														KernelIrVarKind::PlaceLength,
														CanonicalPlaceLen(ait->second, st)}))
												{
													len_ir.valid = true;
													len_ir.terms = {{*aid, 1}};
												}
											}
											else if (auto aid = FindAtom(AtomKey{
														 KernelIrVarKind::ValueLength, seq.value}))
											{
												len_ir.valid = true;
												len_ir.terms = {{*aid, 1}};
											}
										}
										KernelLinearConstraint le_el;
										if (len_ir.valid && MakeDiffLe(e_ir, len_ir, 0, le_el)
										    && IsLinearConEntailedByIr(le_el, st))
											ref_el = true;
									}
									if (ref_neg)
									{
										if (ref_se)
											J.push_back(c_el);
										else if (ref_el)
											J.push_back(c_se);
										else
											D.push_back({{c_se}, {c_el}});
									}
									else if (ref_se)
									{
										if (ref_el)
											J.push_back(c_neg);
										else
											D.push_back({{c_neg}, {c_el}});
									}
									else if (ref_el)
									{
										D.push_back({{c_neg}, {c_se}});
									}
								}
							}
							break;
						}
					case VerificationObligationKind::ArithmeticFits:
						{
							const OptInterval tdom = KernelDeclaredInterval(m_module, inst.type);
							if (!tdom.known)
								break;
							LinearForm expr_lf;
							if (inst.operation == VerificationOperation::CheckedNegate)
							{
								LinearForm a;
								if (map_val_lf(op(0), a))
								{
									expr_lf.valid = true;
									if (CheckedNeg128(a.constant, expr_lf.constant))
									{
										for (auto [v, c]: a.terms)
										{
											KernelInt128 nc = 0;
											if (!CheckedNeg128(c, nc))
											{
												expr_lf.valid = false;
												break;
											}
											expr_lf.terms.emplace_back(v, nc);
										}
									}
									else
										expr_lf.valid = false;
								}
							}
							else if (inst.operation == VerificationOperation::CheckedAdd
							         || inst.operation == VerificationOperation::CheckedSubtract)
							{
								LinearForm a;
								LinearForm b;
								if (map_val_lf(op(0), a) && map_val_lf(op(1), b))
								{
									const bool is_sub =
										inst.operation == VerificationOperation::CheckedSubtract;
									expr_lf = a;
									if (is_sub
									        ? CheckedSub128(a.constant, b.constant, expr_lf.constant)
									        : CheckedAdd128(a.constant, b.constant, expr_lf.constant))
									{
										for (auto [v, c]: b.terms)
										{
											KernelInt128 sc = c;
											if (is_sub && !CheckedNeg128(c, sc))
											{
												expr_lf.valid = false;
												break;
											}
											expr_lf.terms.emplace_back(v, sc);
										}
									}
									else
										expr_lf.valid = false;
								}
							}
							else if (inst.operation == VerificationOperation::CheckedShiftLeft)
							{
								const OptInterval r_iv = EvalValIv(op(1), st);
								const OptInterval l_iv = EvalValIv(op(0), st);
								const VerificationType* ty =
									(inst.type.IsValid() && inst.type.value < m_module.types.size())
										? &m_module.types[inst.type.value]
										: nullptr;
								if (ty && r_iv.known && r_iv.lo == r_iv.hi && r_iv.lo >= 0
								    && r_iv.lo < static_cast<KernelInt128>(ty->bit_width)
								    && r_iv.lo < 126)
								{
									LinearForm a;
									if (map_val_lf(op(0), a))
									{
										const KernelInt128 factor = static_cast<KernelInt128>(
											KernelUInt128{1} << static_cast<unsigned>(r_iv.lo));
										expr_lf.valid = CheckedMul128(
											a.constant, factor, expr_lf.constant);
										for (auto [v, c]: a.terms)
										{
											KernelInt128 sc = 0;
											if (!CheckedMul128(c, factor, sc))
											{
												expr_lf.valid = false;
												break;
											}
											expr_lf.terms.emplace_back(v, sc);
										}
									}
								}
								else if (ty && l_iv.known)
								{
									// Independently compute max safe shift `max_k` from IR `l_iv`
									// matching `TrySmtArithmeticFallback` (sound sufficient condition).
									KernelInt128        max_k = -1;
									const std::uint32_t limit =
										std::min<std::uint32_t>(ty->bit_width, 126u);
									for (std::uint32_t k = 0; k < limit; ++k)
									{
										const KernelInt128 factor = static_cast<KernelInt128>(
											KernelUInt128{1} << k);
										KernelInt128 plo = 0;
										KernelInt128 phi = 0;
										if (CheckedMul128(l_iv.lo, factor, plo)
										    && CheckedMul128(l_iv.hi, factor, phi)
										    && plo >= tdom.lo && plo <= tdom.hi && phi >= tdom.lo
										    && phi <= tdom.hi)
											max_k = static_cast<KernelInt128>(k);
										else
											break;
									}
									LinearForm r_lf;
									if (max_k >= 0 && map_val_lf(op(1), r_lf))
									{
										// `l_iv.lo <= l <= l_iv.hi` is ALREADY proven by `st`, so
										// `l < l_iv.lo` and `l > l_iv.hi` are independently refuted.
										// The remaining exact negation of the sufficient shift bound
										// `0 <= r <= max_k` is `r < 0 || r > max_k`.
										LinearForm mk_lf;
										mk_lf.valid    = true;
										mk_lf.constant = max_k;
										KernelLinearConstraint c_rlo;
										KernelLinearConstraint c_rhi;
										if (MakeDiffLe(r_lf, zero_lf, -1, c_rlo)
										    && MakeDiffLe(mk_lf, r_lf, -1, c_rhi))
										{
											D.push_back({{c_rlo}, {c_rhi}});
											if (r_iv.known && r_iv.lo >= 0)
												J.push_back(c_rhi);
										}
									}
								}
							}
							if (expr_lf.valid)
							{
								LinearForm lo_lf;
								lo_lf.valid    = true;
								lo_lf.constant = tdom.lo;
								LinearForm hi_lf;
								hi_lf.valid    = true;
								hi_lf.constant = tdom.hi;
								KernelLinearConstraint under;
								KernelLinearConstraint over;
								const bool has_u = MakeDiffLe(expr_lf, lo_lf, -1, under);
								const bool has_o = MakeDiffLe(hi_lf, expr_lf, -1, over);
								if (has_u && has_o)
									D.push_back({{under}, {over}});
								OptInterval expr_iv = OptInterval::Unknown();
								if (inst.operation == VerificationOperation::CheckedNegate)
								{
									const OptInterval aiv = EvalValIv(op(0), st);
									KernelInt128      nlo = 0;
									KernelInt128      nhi = 0;
									if (aiv.known && CheckedNeg128(aiv.hi, nlo)
									    && CheckedNeg128(aiv.lo, nhi))
										expr_iv = OptInterval::Range(nlo, nhi);
								}
								else if (inst.operation == VerificationOperation::CheckedAdd
								         || inst.operation
								                == VerificationOperation::CheckedSubtract)
								{
									const OptInterval aiv = EvalValIv(op(0), st);
									const OptInterval biv = EvalValIv(op(1), st);
									KernelInt128      elo = 0;
									KernelInt128      ehi = 0;
									if (aiv.known && biv.known)
									{
										const bool sub = inst.operation
										              == VerificationOperation::CheckedSubtract;
										if (sub ? (CheckedSub128(aiv.lo, biv.hi, elo)
										           && CheckedSub128(aiv.hi, biv.lo, ehi))
										        : (CheckedAdd128(aiv.lo, biv.lo, elo)
										           && CheckedAdd128(aiv.hi, biv.hi, ehi)))
											expr_iv = OptInterval::Range(elo, ehi);
									}
								}
								if (has_u && expr_iv.known && expr_iv.hi <= tdom.hi)
									J.push_back(under);
								if (has_o && expr_iv.known && expr_iv.lo >= tdom.lo)
									J.push_back(over);
							}
							break;
						}
					case VerificationObligationKind::DivisorNonzero:
						{
							LinearForm d_lf;
							if (map_val_lf(op(1), d_lf))
							{
								KernelLinearConstraint c1;
								KernelLinearConstraint c2;
								if (MakeDiffLe(d_lf, zero_lf, 0, c1))
									J.push_back(c1);
								if (MakeDiffLe(zero_lf, d_lf, 0, c2))
									J.push_back(c2);
							}
							break;
						}
					case VerificationObligationKind::ShiftCountInRange:
						{
							const ValueId lv = op(0);
							std::uint32_t bw = 0;
							if (lv.IsValid() && lv.value < m_fn.values.size())
							{
								const VerificationTypeId ltid = m_fn.values[lv.value].type;
								if (ltid.IsValid() && ltid.value < m_module.types.size())
								{
									const VerificationType* lt = &m_module.types[ltid.value];
									if (lt->kind == VerificationTypeKind::Vector
									    && lt->element.IsValid()
									    && lt->element.value < m_module.types.size())
										lt = &m_module.types[lt->element.value];
									bw = lt->bit_width;
								}
							}
							LinearForm s_lf;
							if (bw > 0 && map_val_lf(op(1), s_lf))
							{
								LinearForm bw_lf;
								bw_lf.valid    = true;
								bw_lf.constant = static_cast<KernelInt128>(bw);
								KernelLinearConstraint c_neg;
								KernelLinearConstraint c_hi;
								if (MakeDiffLe(s_lf, zero_lf, -1, c_neg)
								    && MakeDiffLe(bw_lf, s_lf, 0, c_hi))
								{
									D.push_back({{c_neg}, {c_hi}});
									const OptInterval siv = EvalValIv(op(1), st);
									if (siv.known && siv.lo >= 0)
										J.push_back(c_hi);
								}
							}
							break;
						}
					case VerificationObligationKind::SignedDivisionFits:
						{
							if (inst.type.IsValid() && inst.type.value < m_module.types.size())
							{
								const VerificationType& t = m_module.types[inst.type.value];
								LinearForm              a_lf;
								LinearForm              b_lf;
								if (HasCompactIntBounds(t.bit_width, true) && map_val_lf(op(0), a_lf)
								    && map_val_lf(op(1), b_lf))
								{
									LinearForm tmin_lf;
									tmin_lf.valid    = true;
									tmin_lf.constant = TypeMin128(t.bit_width, true);
									LinearForm neg1_lf;
									neg1_lf.valid    = true;
									neg1_lf.constant = -1;
									KernelLinearConstraint c1;
									KernelLinearConstraint c2;
									KernelLinearConstraint c3;
									KernelLinearConstraint c4;
									if (MakeDiffLe(a_lf, tmin_lf, 0, c1))
										J.push_back(c1);
									if (MakeDiffLe(tmin_lf, a_lf, 0, c2))
										J.push_back(c2);
									if (MakeDiffLe(b_lf, neg1_lf, 0, c3))
										J.push_back(c3);
									if (MakeDiffLe(neg1_lf, b_lf, 0, c4))
										J.push_back(c4);
								}
							}
							break;
						}
					case VerificationObligationKind::ConversionPreservesValue:
						{
							const OptInterval tdom = KernelDeclaredInterval(m_module, inst.type);
							LinearForm        x_lf;
							if (tdom.known && map_val_lf(op(0), x_lf))
							{
								LinearForm lo_lf;
								lo_lf.valid    = true;
								lo_lf.constant = tdom.lo;
								LinearForm hi_lf;
								hi_lf.valid    = true;
								hi_lf.constant = tdom.hi;
								KernelLinearConstraint c_lo;
								KernelLinearConstraint c_hi;
								if (MakeDiffLe(x_lf, lo_lf, -1, c_lo)
								    && MakeDiffLe(hi_lf, x_lf, -1, c_hi))
								{
									D.push_back({{c_lo}, {c_hi}});
									const OptInterval xiv = EvalValIv(op(0), st);
									if (xiv.known && xiv.lo >= tdom.lo)
										J.push_back(c_hi);
									if (xiv.known && xiv.hi <= tdom.hi)
										J.push_back(c_lo);
								}
							}
							break;
						}
					case VerificationObligationKind::AutomaticAllocationFits:
						{
							std::optional<std::uint64_t> esz;
							if (inst.type.IsValid() && inst.type.value < m_module.types.size())
							{
								const VerificationType& dt = m_module.types[inst.type.value];
								if (dt.element.IsValid()
								    && dt.element.value < m_module.types.size())
									esz = KernelAutomaticElementSize(dt.element, m_module);
							}
							LinearForm n_lf;
							if (esz.has_value() && map_val_lf(op(0), n_lf))
							{
								KernelLinearConstraint c_neg;
								if (*esz == 0u)
								{
									if (MakeDiffLe(n_lf, zero_lf, -1, c_neg))
										J.push_back(c_neg);
								}
								else
								{
									LinearForm max_lf;
									max_lf.valid = true;
									max_lf.constant =
										static_cast<KernelInt128>(kU64Max / *esz);
									KernelLinearConstraint c_hi;
									if (MakeDiffLe(n_lf, zero_lf, -1, c_neg)
									    && MakeDiffLe(max_lf, n_lf, -1, c_hi))
									{
										D.push_back({{c_neg}, {c_hi}});
										const OptInterval niv = EvalValIv(op(0), st);
										if (niv.known && niv.lo >= 0)
											J.push_back(c_hi);
									}
								}
							}
							break;
						}
					case VerificationObligationKind::TerminationDecreases:
						{
							LinearForm m0;
							if (map_val_lf(op(0), m0))
							{
								KernelLinearConstraint c_neg;
								if (MakeDiffLe(m0, zero_lf, -1, c_neg))
								{
									if (inst.immediate == 0)
										J.push_back(c_neg);
									else if (inst.immediate == 1)
									{
										LinearForm m1;
										if (map_val_lf(op(1), m1))
										{
											KernelLinearConstraint c_ge;
											if (MakeDiffLe(m1, m0, 0, c_ge))
											{
												D.push_back({{c_neg}, {c_ge}});
												const OptInterval m0_iv = EvalValIv(op(0), st);
												if (m0_iv.known && m0_iv.lo >= 0)
													J.push_back(c_ge);
											}
										}
									}
								}
							}
							break;
						}
					case VerificationObligationKind::RequiresClause:
						{
							if (inst.callee.IsValid()
							    && inst.callee.value < m_module.functions.size())
							{
								const VerificationFunction& callee =
									m_module.functions[inst.callee.value];
								const VerificationInstruction* ca =
									FindCalleeAssume(callee, clause_index);
								if (ca && ca->operand_count == 1
								    && ca->first_operand < callee.operands.size())
								{
									AddNegatedCalleeCondConstraints(
										callee,
										callee.operands[ca->first_operand],
										inst,
										st,
										atom_to_smt_var,
										J,
										D);
								}
							}
							break;
						}
					default: break;
				}
			}

			void AddNegatedCalleeCondConstraints(
				const VerificationFunction&                             callee,
				ValueId                                                 cond,
				const VerificationInstruction&                          call_inst,
				const IrState&                                          caller_st,
				const std::unordered_map<std::uint32_t, std::uint32_t>& atom_to_smt_var,
				std::vector<KernelLinearConstraint>&                    J,
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>&              D,
				bool                                                    negate = true,
				unsigned                                                depth  = 0
			) const
			{
				if (depth > 12 || !cond.IsValid() || cond.value >= callee.values.size())
					return;
				const InstructionId did = callee.values[cond.value].definition;
				if (!did.IsValid() || did.value >= callee.instructions.size())
					return;
				const VerificationInstruction& def = callee.instructions[did.value];
				auto cop = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < callee.operands.size())
					         ? callee.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				if (def.operation == VerificationOperation::LogicalNot)
				{
					AddNegatedCalleeCondConstraints(
						callee, cop(0), call_inst, caller_st, atom_to_smt_var, J, D, !negate,
						depth + 1);
					return;
				}
				{
					bool    bc    = false;
					ValueId lhs_v = ValueId::Invalid();
					ValueId rhs_v = ValueId::Invalid();
					if (TryMatchShortCircuitPhi(callee, def, bc, lhs_v, rhs_v))
					{
						if ((bc == false && negate) || (bc == true && !negate))
						{
							std::vector<KernelLinearConstraint> ja;
							std::vector<KernelLinearConstraint> jb;
							std::vector<std::pair<
								std::vector<KernelLinearConstraint>,
								std::vector<KernelLinearConstraint>>>
							    da_sub;
							std::vector<std::pair<
								std::vector<KernelLinearConstraint>,
								std::vector<KernelLinearConstraint>>>
							    db_sub;
							AddNegatedCalleeCondConstraints(
								callee, lhs_v, call_inst, caller_st, atom_to_smt_var, ja,
								da_sub, negate, depth + 1);
							AddNegatedCalleeCondConstraints(
								callee, rhs_v, call_inst, caller_st, atom_to_smt_var, jb,
								db_sub, negate, depth + 1);
							if (da_sub.empty() && db_sub.empty() && !ja.empty() && !jb.empty())
								D.emplace_back(std::move(ja), std::move(jb));
						}
						else
						{
							AddNegatedCalleeCondConstraints(
								callee, lhs_v, call_inst, caller_st, atom_to_smt_var, J, D,
								negate, depth + 1);
							AddNegatedCalleeCondConstraints(
								callee, rhs_v, call_inst, caller_st, atom_to_smt_var, J, D,
								negate, depth + 1);
						}
						return;
					}
				}
				// Handle bare Boolean `Parameter`/`Load` values in callee requires clauses
				// (e.g. `requires !has_prev || prev.len == cur.len` => `has_prev && prev.len != cur.len`).
				if ((def.operation == VerificationOperation::Parameter
				     || def.operation == VerificationOperation::Load)
				    && cond.value < callee.values.size())
				{
					const VerificationTypeId ctid = callee.values[cond.value].type;
					if (ctid.IsValid() && ctid.value < m_module.types.size()
					    && m_module.types[ctid.value].kind == VerificationTypeKind::Bool)
					{
						const auto param_map = BuildCalleeParamMap(callee, call_inst);
						const LinearForm raw =
							ExtractCalleeLinearForm(callee, cond, param_map, caller_st, true);
						if (raw.valid)
						{
							LinearForm bf;
							bf.valid    = true;
							bf.constant = raw.constant;
							for (const auto& [aid, c]: raw.terms)
							{
								if (c == 0)
									continue;
								auto sit = atom_to_smt_var.find(aid);
								if (sit == atom_to_smt_var.end())
								{
									bf.valid = false;
									break;
								}
								bf.terms.emplace_back(sit->second, c);
							}
							if (bf.valid)
							{
								LinearForm             zero_lf;
								LinearForm             one_lf;
								KernelLinearConstraint c1;
								zero_lf.valid   = true;
								one_lf.valid    = true;
								one_lf.constant = 1;
								if (!negate)
								{
									if (MakeDiffLe(one_lf, bf, 0, c1))
										J.push_back(c1);
								}
								else
								{
									if (MakeDiffLe(bf, zero_lf, 0, c1))
										J.push_back(c1);
								}
							}
						}
						return;
					}
				}
				if (def.operand_count != 2 || def.first_operand + 1 >= callee.operands.size())
					return;
				const auto param_map = BuildCalleeParamMap(callee, call_inst);
				auto map_callee_lf = [&](ValueId cv, LinearForm& out) -> bool
				{
					const LinearForm raw =
						ExtractCalleeLinearForm(callee, cv, param_map, caller_st, true);
					if (!raw.valid)
						return false;
					out.valid    = true;
					out.constant = raw.constant;
					out.terms.clear();
					for (const auto& [aid, c]: raw.terms)
					{
						if (c == 0)
							continue;
						auto sit = atom_to_smt_var.find(aid);
						if (sit == atom_to_smt_var.end())
							return false;
						out.terms.emplace_back(sit->second, c);
					}
					return true;
				};

				LinearForm lf;
				LinearForm rf;
				if (!map_callee_lf(cop(0), lf) || !map_callee_lf(cop(1), rf))
					return;
				VerificationOperation eff = def.operation;
				if (negate)
				{
					switch (eff)
					{
						case VerificationOperation::Equal:
							eff = VerificationOperation::NotEqual;
							break;
						case VerificationOperation::NotEqual:
							eff = VerificationOperation::Equal;
							break;
						case VerificationOperation::Less:
							eff = VerificationOperation::GreaterEqual;
							break;
						case VerificationOperation::LessEqual:
							eff = VerificationOperation::Greater;
							break;
						case VerificationOperation::Greater:
							eff = VerificationOperation::LessEqual;
							break;
						case VerificationOperation::GreaterEqual:
							eff = VerificationOperation::Less;
							break;
						default: return;
					}
				}
				KernelLinearConstraint c1;
				KernelLinearConstraint c2;
				switch (eff)
				{
					case VerificationOperation::Equal:
						if (MakeDiffLe(lf, rf, 0, c1))
							J.push_back(c1);
						if (MakeDiffLe(rf, lf, 0, c2))
							J.push_back(c2);
						break;
					case VerificationOperation::NotEqual:
						if (MakeDiffLe(lf, rf, -1, c1) && MakeDiffLe(rf, lf, -1, c2))
							D.push_back({{c1}, {c2}});
						break;
					case VerificationOperation::Less:
						if (MakeDiffLe(lf, rf, -1, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::LessEqual:
						if (MakeDiffLe(lf, rf, 0, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::Greater:
						if (MakeDiffLe(rf, lf, -1, c1))
							J.push_back(c1);
						break;
					case VerificationOperation::GreaterEqual:
						if (MakeDiffLe(rf, lf, 0, c1))
							J.push_back(c1);
						break;
					default: break;
				}
			}

			static void ExpandTransitiveDiffs(
				std::vector<KernelLinearConstraint>& J,
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>& D
			)
			{
				// First, collect exact variable equalities `u == v` (both `u - v <= 0` and
				// `v - u <= 0` in `J`) and propagate `J` and `D` across those aliases.
				std::vector<std::pair<std::uint32_t, std::uint32_t>> eqs;
				{
					std::vector<std::pair<std::uint32_t, std::uint32_t>> le_zero;
					for (const auto& c: J)
					{
						if (c.rhs == 0 && c.terms.size() == 2)
						{
							if (c.terms[0].second == 1 && c.terms[1].second == -1)
								le_zero.emplace_back(c.terms[0].first, c.terms[1].first);
							else if (c.terms[0].second == -1 && c.terms[1].second == 1)
								le_zero.emplace_back(c.terms[1].first, c.terms[0].first);
						}
					}
					for (const auto& [u, v]: le_zero)
					{
						if (u >= v)
							continue;
						for (const auto& [u2, v2]: le_zero)
							if (u2 == v && v2 == u)
							{
								eqs.emplace_back(u, v);
								break;
							}
					}
				}
				if (!eqs.empty() && eqs.size() <= 16)
				{
					auto subst_con = [&](const KernelLinearConstraint& c, std::uint32_t from,
					                     std::uint32_t to, KernelLinearConstraint& out) -> bool
					{
						bool changed = false;
						out.rhs      = c.rhs;
						out.terms.clear();
						for (const auto& [v, k]: c.terms)
						{
							if (v == from)
							{
								out.terms.emplace_back(to, k);
								changed = true;
							}
							else
								out.terms.emplace_back(v, k);
						}
						if (changed)
							out = NormalizeLinearConstraint(out);
						return changed;
					};
					const std::size_t orig_j = J.size();
					for (const auto& [u, v]: eqs)
					{
						for (std::size_t i = 0; i < orig_j && J.size() < 512; ++i)
						{
							KernelLinearConstraint sub;
							if (subst_con(J[i], u, v, sub))
								J.push_back(std::move(sub));
							if (subst_con(J[i], v, u, sub))
								J.push_back(std::move(sub));
						}
						const std::size_t orig_d = D.size();
						for (std::size_t di = 0; di < orig_d && D.size() < 64; ++di)
						{
							auto subst_arm = [&](const std::vector<KernelLinearConstraint>& arm,
							                     std::uint32_t from, std::uint32_t to,
							                     bool& changed)
							{
								std::vector<KernelLinearConstraint> res;
								res.reserve(arm.size());
								for (const auto& c: arm)
								{
									KernelLinearConstraint sc;
									if (subst_con(c, from, to, sc))
									{
										changed = true;
										res.push_back(std::move(sc));
									}
									else
										res.push_back(c);
								}
								return res;
							};
							bool ch1 = false;
							auto a1  = subst_arm(D[di].first, u, v, ch1);
							auto b1  = subst_arm(D[di].second, u, v, ch1);
							if (ch1)
								D.emplace_back(std::move(a1), std::move(b1));
							bool ch2 = false;
							auto a2  = subst_arm(D[di].first, v, u, ch2);
							auto b2  = subst_arm(D[di].second, v, u, ch2);
							if (ch2)
								D.emplace_back(std::move(a2), std::move(b2));
						}
					}
				}

				struct Diff
				{
					std::uint32_t u;
					std::uint32_t v;
					KernelInt128  k;
				};
				std::vector<Diff> diffs;
				for (const auto& c: J)
				{
					if (c.terms.size() == 2)
					{
						if (c.terms[0].second == 1 && c.terms[1].second == -1)
							diffs.push_back({c.terms[0].first, c.terms[1].first, c.rhs});
						else if (c.terms[0].second == -1 && c.terms[1].second == 1)
							diffs.push_back({c.terms[1].first, c.terms[0].first, c.rhs});
					}
				}
				const std::size_t cap = std::min<std::size_t>(diffs.size(), 96);
				for (std::size_t i = 0; i < cap; ++i)
					for (std::size_t j = 0; j < cap; ++j)
					{
						if (diffs[i].v != diffs[j].u || diffs[i].u == diffs[j].v)
							continue;
						KernelInt128 sum = 0;
						if (CheckedAdd128(diffs[i].k, diffs[j].k, sum))
							J.push_back(NormalizeLinearConstraint(KernelLinearConstraint{
								{{diffs[i].u, 1}, {diffs[j].v, -1}}, sum}));
					}
			}

			bool HasConcreteIrCounterexample(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const IrState&                 st
			) const
			{
				if (st.has_unmodeled_assumption)
					return false;
				std::vector<std::uint32_t>        places;
				std::unordered_set<std::uint32_t> seen_places;
				auto collect_places = [&](const auto& self, ValueId v, unsigned depth) -> bool
				{
					if (depth > 12 || !v.IsValid() || v.value >= m_fn.values.size())
						return false;
					const InstructionId did = m_fn.values[v.value].definition;
					if (!did.IsValid() || did.value >= m_fn.instructions.size())
						return false;
					const VerificationInstruction& d = m_fn.instructions[did.value];
					switch (d.operation)
					{
						case VerificationOperation::IntegerConstant:
						case VerificationOperation::BoolConstant: return true;
						case VerificationOperation::Parameter:
						case VerificationOperation::Load:
							if (!d.place.IsValid())
								return false;
							if (seen_places.insert(d.place.value).second)
								places.push_back(d.place.value);
							return true;
						case VerificationOperation::Declassify:
						case VerificationOperation::Convert:
						case VerificationOperation::LogicalNot:
						case VerificationOperation::CheckedNegate:
							if (d.in_wrapping || d.operand_count < 1
							    || d.first_operand >= m_fn.operands.size())
								return false;
							return self(self, m_fn.operands[d.first_operand], depth + 1);
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
						case VerificationOperation::CheckedMultiply:
						case VerificationOperation::Equal:
						case VerificationOperation::NotEqual:
						case VerificationOperation::Less:
						case VerificationOperation::LessEqual:
						case VerificationOperation::Greater:
						case VerificationOperation::GreaterEqual:
							if (d.operand_count < 2
							    || d.first_operand + 1 >= m_fn.operands.size())
								return false;
							return self(self, m_fn.operands[d.first_operand], depth + 1)
							    && self(self, m_fn.operands[d.first_operand + 1], depth + 1);
						default: return false;
					}
				};
				if (kind == VerificationObligationKind::Assert
				    || kind == VerificationObligationKind::EnsuresClause
				    || kind == VerificationObligationKind::LoopInvariant
				    || kind == VerificationObligationKind::StructInvariant
				    || kind == VerificationObligationKind::RefinementHolds)
				{
					if (inst.operand_count < 1 || inst.first_operand >= m_fn.operands.size())
						return false;
					if (!collect_places(collect_places, m_fn.operands[inst.first_operand], 0))
						return false;
				}
				else
					return false;
				for (const auto& [cv, wt]: st.raw_assumptions)
					if (!collect_places(collect_places, ValueId::FromIndex(cv), 0))
						return false;
				if (places.size() > 3)
					return false;

				auto eval_concrete = [&](const auto& self, ValueId v,
				                         const std::unordered_map<std::uint32_t, KernelInt128>& env,
				                         unsigned depth) -> std::optional<KernelInt128>
				{
					if (depth > 12 || !v.IsValid() || v.value >= m_fn.values.size())
						return std::nullopt;
					const InstructionId did = m_fn.values[v.value].definition;
					if (!did.IsValid() || did.value >= m_fn.instructions.size())
						return std::nullopt;
					const VerificationInstruction& d = m_fn.instructions[did.value];
					auto dop = [&](std::uint32_t i) -> ValueId
					{
						return m_fn.operands[d.first_operand + i];
					};
					switch (d.operation)
					{
						case VerificationOperation::IntegerConstant:
							return d.immediate_negative
							         ? -static_cast<KernelInt128>(d.immediate)
							         : static_cast<KernelInt128>(d.immediate);
						case VerificationOperation::BoolConstant:
							return d.immediate != 0 ? 1 : 0;
						case VerificationOperation::Parameter:
						case VerificationOperation::Load:
							if (auto it = env.find(d.place.value); it != env.end())
								return it->second;
							return std::nullopt;
						case VerificationOperation::Declassify:
						case VerificationOperation::Convert:
							return self(self, dop(0), env, depth + 1);
						case VerificationOperation::LogicalNot:
							if (auto a = self(self, dop(0), env, depth + 1))
								return *a == 0 ? 1 : 0;
							return std::nullopt;
						case VerificationOperation::CheckedNegate:
							if (auto a = self(self, dop(0), env, depth + 1))
							{
								KernelInt128 out = 0;
								return CheckedNeg128(*a, out) ? std::optional<KernelInt128>(out)
								                              : std::nullopt;
							}
							return std::nullopt;
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
						case VerificationOperation::CheckedMultiply:
						case VerificationOperation::Equal:
						case VerificationOperation::NotEqual:
						case VerificationOperation::Less:
						case VerificationOperation::LessEqual:
						case VerificationOperation::Greater:
						case VerificationOperation::GreaterEqual:
							{
								auto a = self(self, dop(0), env, depth + 1);
								auto b = self(self, dop(1), env, depth + 1);
								if (!a || !b)
									return std::nullopt;
								KernelInt128 out = 0;
								switch (d.operation)
								{
									case VerificationOperation::CheckedAdd:
										return CheckedAdd128(*a, *b, out)
										         ? std::optional<KernelInt128>(out)
										         : std::nullopt;
									case VerificationOperation::CheckedSubtract:
										return CheckedSub128(*a, *b, out)
										         ? std::optional<KernelInt128>(out)
										         : std::nullopt;
									case VerificationOperation::CheckedMultiply:
										return CheckedMul128(*a, *b, out)
										         ? std::optional<KernelInt128>(out)
										         : std::nullopt;
									case VerificationOperation::Equal:
										return (*a == *b) ? 1 : 0;
									case VerificationOperation::NotEqual:
										return (*a != *b) ? 1 : 0;
									case VerificationOperation::Less:
										return (*a < *b) ? 1 : 0;
									case VerificationOperation::LessEqual:
										return (*a <= *b) ? 1 : 0;
									case VerificationOperation::Greater:
										return (*a > *b) ? 1 : 0;
									case VerificationOperation::GreaterEqual:
										return (*a >= *b) ? 1 : 0;
									default: return std::nullopt;
								}
							}
						default: return std::nullopt;
					}
				};

				std::vector<std::vector<KernelInt128>> cands(places.size());
				for (std::size_t i = 0; i < places.size(); ++i)
				{
					const OptInterval iv = EvalPlaceIv(PlaceId::FromIndex(places[i]), st);
					if (!iv.known)
						return false;
					auto add_c = [&](KernelInt128 v)
					{
						if (v >= iv.lo && v <= iv.hi
						    && std::find(cands[i].begin(), cands[i].end(), v) == cands[i].end())
							cands[i].push_back(v);
					};
					add_c(iv.lo);
					add_c(iv.hi);
					add_c(0);
					add_c(1);
					add_c(-1);
					if (iv.lo < kI128Max)
						add_c(iv.lo + 1);
					if (iv.hi > kI128Min)
						add_c(iv.hi - 1);
				}

				std::unordered_map<std::uint32_t, KernelInt128> env;
				auto search = [&](const auto& self, std::size_t idx) -> bool
				{
					if (idx == places.size())
					{
						for (const auto& [cv, wt]: st.raw_assumptions)
						{
							const auto av =
								eval_concrete(eval_concrete, ValueId::FromIndex(cv), env, 0);
							if (!av || ((*av != 0) != wt))
								return false;
						}
						const auto ov = eval_concrete(
							eval_concrete, m_fn.operands[inst.first_operand], env, 0);
						return ov.has_value() && (*ov == 0);
					}
					for (KernelInt128 val: cands[idx])
					{
						env[places[idx]] = val;
						if (self(self, idx + 1))
							return true;
					}
					return false;
				};
				(void)clause_index;
				return search(search, 0);
			}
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

			if (!module && options.strict_kernel && certificate.obligations.empty())
			{
				add_error(
					SourceSpan{},
					"standalone strict verification rejects empty proof certificate",
					"a standalone certificate with zero obligations cannot certify a program without its VerificationModule"
				);
				return res;
			}

			std::unordered_map<std::uint32_t, std::unordered_set<std::uint32_t>> needed_by_fn;
			if (module)
			{
				for (const ObligationCertificate& ob: certificate.obligations)
				{
					if (ob.function_id.IsValid() && ob.instruction_id.IsValid()
					    && ob.function_id.value < module->functions.size())
						needed_by_fn[ob.function_id.value].insert(ob.instruction_id.value);
				}
			}
			std::unordered_map<std::uint32_t, std::unique_ptr<IrProvenanceAnalyzer>> analyzers;
			auto get_analyzer = [&](std::uint32_t fn_idx) -> const IrProvenanceAnalyzer*
			{
				if (!module || fn_idx >= module->functions.size())
					return nullptr;
				auto it = analyzers.find(fn_idx);
				if (it != analyzers.end())
					return it->second.get();
				static const std::unordered_set<std::uint32_t> kEmptySet;
				const auto nit = needed_by_fn.find(fn_idx);
				auto ptr = std::make_unique<IrProvenanceAnalyzer>(
					*module,
					module->functions[fn_idx],
					nit != needed_by_fn.end() ? nit->second : kEmptySet
				);
				const IrProvenanceAnalyzer* raw = ptr.get();
				analyzers.emplace(fn_idx, std::move(ptr));
				return raw;
			};

			std::unordered_map<ObligationKey, std::uint32_t, ObligationKeyHash> verified_counts;
			std::unordered_map<ObligationKey, std::uint32_t, ObligationKeyHash> seen_counts;
			verified_counts.reserve(certificate.obligations.size());
			seen_counts.reserve(certificate.obligations.size());

			for (const ObligationCertificate& ob: certificate.obligations)
			{
				++res.total_obligations;
				std::string err;
				bool        ok = false;

				const VerificationFunction*          ir_fn          = nullptr;
				const VerificationInstruction*       ir_inst        = nullptr;
				const IrProvenanceAnalyzer*          analyzer       = nullptr;
				const IrProvenanceAnalyzer::IrState* ir_st          = nullptr;
				bool                                 ir_unreachable = false;
				bool                                 ir_valid       = true;
				if (module)
				{
					if (!ob.function_id.IsValid() || !ob.instruction_id.IsValid())
					{
						err      = "module-bound certificate entry missing function_id or "
						           "instruction_id";
						ir_valid = false;
					}
					else if (ob.function_id.value >= module->functions.size())
					{
						err      = "certificate references out-of-range function id";
						ir_valid = false;
					}
					else
					{
						ir_fn = &module->functions[ob.function_id.value];
						if (ob.block_id.IsValid() && ob.block_id.value >= ir_fn->blocks.size())
						{
							err      = "certificate references out-of-range block id";
							ir_valid = false;
						}
						if (ir_valid)
						{
							if (ob.instruction_id.value >= ir_fn->instructions.size())
							{
								err      = "certificate references out-of-range instruction id";
								ir_valid = false;
							}
							else
							{
								ir_inst  = &ir_fn->instructions[ob.instruction_id.value];
								analyzer = get_analyzer(ob.function_id.value);
								if (analyzer)
								{
									ir_st = analyzer->PreInstState(ob.instruction_id.value);
									ir_unreachable =
										analyzer->IsInstUnreachable(ob.instruction_id.value);
								}
								if (!ir_st && !ir_unreachable)
								{
									err      = "proof kernel could not establish pre-instruction "
									           "IR state for obligation";
									ir_valid = false;
								}
							}
						}
					}
				}
				if (ir_valid && ob.function_id.IsValid() && ob.instruction_id.IsValid())
				{
					const ObligationKey dup_key{
						ob.function_id.value,
						ob.instruction_id.value,
						static_cast<std::uint8_t>(ob.kind),
						ob.clause_index,
					};
					if (seen_counts.count(dup_key) != 0)
					{
						err      = "duplicate certificate entry for obligation clause";
						ir_valid = false;
					}
				}

				if (ir_valid)
				switch (ob.witness.kind)
				{
					case ProofWitnessKind::ConstantEval:
						if (ob.kind != VerificationObligationKind::RequiresClause
						    && ob.kind != VerificationObligationKind::ConversionProducesValidEnum
						    && ob.kind != VerificationObligationKind::PossibleCondition)
						{
							err = "constant witness is not admissible for this safety obligation";
							break;
						}
						if (!ob.witness.constant_holds)
						{
							err = "constant witness evaluates to false";
							break;
						}
						if (!module && options.strict_kernel)
						{
							err = "standalone strict verification cannot verify ConstantEval "
							      "without VerificationModule";
							break;
						}
						if (module && analyzer && ir_inst && ir_st)
						{
							ok = analyzer->VerifyConstantEvalProvenance(
								*ir_inst, ob.kind, ob.clause_index, *ir_st, err);
						}
						else
							ok = true;
						if (ok)
						{
							++res.constant_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::IntervalArithmetic:
						if (module && ir_fn && ir_inst)
						{
							const VerificationInstruction& inst = *ir_inst;
							if (ob.kind == VerificationObligationKind::ArithmeticFits
							    && ob.witness.operation != inst.operation)
							{
								err = "interval witness operation does not match VerificationIR "
								      "instruction";
								break;
							}
							if (ob.kind == VerificationObligationKind::ShiftCountInRange)
							{
								const VerificationType* lhs_ty = nullptr;
								if (inst.operand_count >= 1 && inst.first_operand < ir_fn->operands.size())
								{
									const ValueId lv = ir_fn->operands[inst.first_operand];
									if (lv.IsValid() && lv.value < ir_fn->values.size())
									{
										const VerificationTypeId ltid = ir_fn->values[lv.value].type;
										if (ltid.IsValid() && ltid.value < module->types.size())
										{
											lhs_ty = &module->types[ltid.value];
											if (lhs_ty->kind == VerificationTypeKind::Vector
											    && lhs_ty->element.IsValid()
											    && lhs_ty->element.value < module->types.size())
												lhs_ty = &module->types[lhs_ty->element.value];
										}
									}
								}
								if (lhs_ty && lhs_ty->bit_width > 0
								    && ob.witness.target_bit_width != lhs_ty->bit_width)
								{
									err = "shift-count witness bit width does not match "
									      "VerificationIR left operand";
									break;
								}
							}
							if ((ob.kind == VerificationObligationKind::ArithmeticFits
							     || ob.kind == VerificationObligationKind::SignedDivisionFits
							     || ob.kind
							            == VerificationObligationKind::ConversionPreservesValue)
							    && inst.type.IsValid()
							    && inst.type.value < module->types.size())
							{
								const VerificationType& it = module->types[inst.type.value];
								const VerificationType* check_ty = &it;
								if (it.kind == VerificationTypeKind::Vector && it.element.IsValid()
								    && it.element.value < module->types.size())
									check_ty = &module->types[it.element.value];
								if ((check_ty->kind == VerificationTypeKind::Integer
								     || check_ty->kind == VerificationTypeKind::Enum)
								    && (ob.witness.target_bit_width != check_ty->bit_width
								        || ob.witness.target_is_signed != check_ty->is_signed))
								{
									err = "interval witness target type does not match "
									      "VerificationIR instruction";
									break;
								}
							}
						}
						ok = VerifyIntervalWitness(ob.kind, ob.witness, err);
						if (ok && module && analyzer && ir_inst && ir_st)
							ok = analyzer->VerifyIntervalProvenance(
								*ir_inst, ob.kind, ob.witness, *ir_st, err);
						if (ok)
						{
							++res.interval_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::FarkasTree:
						if (options.strict_kernel && ob.witness.farkas.vc_hash == 0)
							err = "strict kernel mode requires non-zero vc_hash on Farkas witness";
						else
							ok = VerifyFarkasCertificate(ob.witness.farkas, err);
						if (ok && module && analyzer && ir_inst && ir_st)
							ok = analyzer->VerifyFarkasProvenance(
								*ir_inst, ob.kind, ob.clause_index, ob.witness, *ir_st, err);
						if (ok)
						{
							++res.farkas_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::RupProof:
						if (options.strict_kernel && ob.witness.rup.vc_hash == 0)
							err = "strict kernel mode requires non-zero vc_hash on RUP witness";
						else
							ok = VerifyRupCertificate(ob.witness.rup, err);
						if (ok && module && analyzer && ir_inst && ir_st)
							ok = analyzer->VerifyRupProvenance(
								*ir_inst, ob.kind, ob.clause_index, ob.witness, *ir_st, err);
						if (ok)
						{
							++res.rup_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::FloatInterval:
						if (ob.kind != VerificationObligationKind::FloatToIntFits)
							err = "float interval witness attached to non-float obligation";
						else
						{
							bool ty_ok = true;
							if (module && ir_fn && ir_inst)
							{
								if (ir_inst->type.IsValid()
								    && ir_inst->type.value < module->types.size())
								{
									const VerificationType& dt = module->types[ir_inst->type.value];
									const VerificationType* check_ty = &dt;
									if (dt.kind == VerificationTypeKind::Vector
									    && dt.element.IsValid()
									    && dt.element.value < module->types.size())
										check_ty = &module->types[dt.element.value];
									if (check_ty->kind == VerificationTypeKind::Integer
									    && (ob.witness.target_bit_width != check_ty->bit_width
									        || ob.witness.target_is_signed != check_ty->is_signed))
									{
										err   = "float interval witness destination integer type "
										        "does not match VerificationIR instruction";
										ty_ok = false;
									}
								}
								if (ty_ok && ir_inst->operand_count >= 1
								    && ir_inst->first_operand < ir_fn->operands.size())
								{
									const ValueId sv = ir_fn->operands[ir_inst->first_operand];
									if (sv.IsValid() && sv.value < ir_fn->values.size())
									{
										const VerificationTypeId stid = ir_fn->values[sv.value].type;
										if (stid.IsValid() && stid.value < module->types.size())
										{
											const VerificationType* st = &module->types[stid.value];
											if (st->kind == VerificationTypeKind::Vector
											    && st->element.IsValid()
											    && st->element.value < module->types.size())
												st = &module->types[st->element.value];
											if (st->kind == VerificationTypeKind::Float
											    && st->bit_width > 0
											    && ob.witness.float_bit_width != st->bit_width)
											{
												err   = "float interval witness source precision "
												        "does not match VerificationIR operand";
												ty_ok = false;
											}
										}
									}
								}
							}
							if (ty_ok)
								ok = VerifyFloatIntervalWitness(ob.witness, err);
							if (ok && module && analyzer && ir_inst && ir_st)
								ok = analyzer->VerifyFloatProvenance(
									*ir_inst, ob.witness, *ir_st, err);
						}
						if (ok)
						{
							++res.float_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::EnumMembership:
						if (ob.kind != VerificationObligationKind::ConversionProducesValidEnum)
							err = "enum membership witness attached to non-enum obligation";
						else if (module && ir_inst && ir_inst->type.IsValid()
						         && ob.witness.enum_type != ir_inst->type)
							err = "enum membership witness target type does not match "
							      "VerificationIR instruction";
						else
							ok = VerifyEnumWitness(module, ob.witness, err);
						if (ok && module && analyzer && ir_inst && ir_st)
							ok = analyzer->VerifyEnumProvenance(*ir_inst, ob.witness, *ir_st, err);
						if (ok)
						{
							++res.enum_verified;
							++res.elementary_verified;
						}
						break;
					case ProofWitnessKind::DomainStep:
						++res.domain_step_present;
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
				if (ob.function_id.IsValid() && ob.instruction_id.IsValid())
				{
					++seen_counts[ObligationKey{
						ob.function_id.value,
						ob.instruction_id.value,
						static_cast<std::uint8_t>(ob.kind),
						ob.clause_index,
					}];
				}
				if (!ok)
				{
					++res.rejected_obligations;
					add_error(
						ob.span,
						std::string("proof kernel rejected `")
							+ VerificationObligationKindName(ob.kind) + "` certificate",
						std::move(err)
					);
				}
				else if (ob.function_id.IsValid() && ob.instruction_id.IsValid())
				{
					++verified_counts[ObligationKey{
						ob.function_id.value,
						ob.instruction_id.value,
						static_cast<std::uint8_t>(ob.kind),
						ob.clause_index,
					}];
				}
			}

			// Independent IR obligation coverage check: ensure no reachable instruction-level
			// proof obligation in VerificationModule was silently dropped by the prover.
			if (module && options.check_ir_coverage)
			{
				auto require_covered = [&](const VerificationFunction&      fn,
				                           std::uint32_t                    inst_idx,
				                           const VerificationInstruction&   inst,
				                           VerificationObligationKind       kind,
				                           std::uint32_t                    min_count = 1u)
				{
					std::uint32_t covered = 0;
					for (std::uint32_t ci = 0; ci < min_count; ++ci)
					{
						const ObligationKey key{
							fn.id.value,
							inst_idx,
							static_cast<std::uint8_t>(kind),
							ci,
						};
						if (seen_counts.count(key) != 0)
							++covered;
					}
					if (covered < min_count)
					{
						SourceSpan span;
						if (inst.origin.IsValid() && inst.origin.value < module->origins.size())
							span = module->origins[inst.origin.value].span;
						add_error(
							span,
							std::string("proof kernel detected missing certificate for `")
								+ VerificationObligationKindName(kind) + "`",
							min_count > 1
								? "expected " + std::to_string(min_count) + " distinct clause "
								  "certificates (indices 0.." + std::to_string(min_count - 1)
								  + "), found " + std::to_string(covered)
								: "prover omitted an obligation required by VerificationIR"
						);
					}
				};

				for (const VerificationFunction& fn: module->functions)
				{
					if (fn.is_imported || fn.is_extern || !fn.entry.IsValid())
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
								case VerificationOperation::RotateLeft:
								case VerificationOperation::RotateRight:
									if (!inst.in_wrapping)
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
								case VerificationOperation::VectorCast:
									if (inst.type.IsValid() && inst.type.value < module->types.size()
									    && inst.operand_count >= 1
									    && inst.first_operand < fn.operands.size())
									{
										const VerificationType& dst_vt =
											module->types[inst.type.value];
										const ValueId src_v = fn.operands[inst.first_operand];
										if (dst_vt.kind == VerificationTypeKind::Vector
										    && dst_vt.element.IsValid()
										    && dst_vt.element.value < module->types.size()
										    && src_v.IsValid()
										    && src_v.value < fn.values.size())
										{
											const VerificationType& dst_el =
												module->types[dst_vt.element.value];
											const VerificationTypeId src_tid =
												fn.values[src_v.value].type;
											if (src_tid.IsValid()
											    && src_tid.value < module->types.size())
											{
												const VerificationType& src_vt =
													module->types[src_tid.value];
												if (src_vt.kind == VerificationTypeKind::Vector
												    && src_vt.element.IsValid()
												    && src_vt.element.value < module->types.size())
												{
													const VerificationType& src_el =
														module->types[src_vt.element.value];
													if (src_el.kind == VerificationTypeKind::Float
													    && dst_el.kind
													           == VerificationTypeKind::Integer)
														require_covered(
															fn,
															iid.value,
															inst,
															VerificationObligationKind::
																FloatToIntFits
														);
													else if (!inst.in_wrapping
													         && src_el.kind
													                == VerificationTypeKind::Integer
													         && dst_el.kind
													                == VerificationTypeKind::Integer)
														require_covered(
															fn,
															iid.value,
															inst,
															VerificationObligationKind::
																ConversionPreservesValue
														);
												}
											}
										}
									}
									break;
								case VerificationOperation::Index:
									{
										// Only raw-pointer indexing inside `unsafe` is exempt
										// from bounds proof obligations; slices and fixed arrays
										// still require proved bounds even inside `unsafe`.
										bool is_unsafe_raw_ptr = false;
										if (inst.in_unsafe && inst.operand_count >= 1
										    && inst.first_operand < fn.operands.size())
										{
											const ValueId bv = fn.operands[inst.first_operand];
											if (bv.IsValid() && bv.value < fn.values.size())
											{
												const VerificationTypeId btid =
													fn.values[bv.value].type;
												if (btid.IsValid()
												    && btid.value < module->types.size()
												    && module->types[btid.value].kind
												           == VerificationTypeKind::Pointer)
													is_unsafe_raw_ptr = true;
											}
										}
										if (!is_unsafe_raw_ptr)
											require_covered(
												fn,
												iid.value,
												inst,
												VerificationObligationKind::IndexInBounds
											);
									}
									break;
								case VerificationOperation::VectorExtract:
								case VerificationOperation::VectorInsert:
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
								case VerificationOperation::RawPointer:
									if (!inst.in_unsafe)
										require_covered(
											fn,
											iid.value,
											inst,
											VerificationObligationKind::RawPointerSafety
										);
									break;
								case VerificationOperation::Call:
								case VerificationOperation::SpecCall:
								case VerificationOperation::LemmaCall:
									if (inst.callee.IsValid()
									    && inst.callee.value < module->functions.size())
									{
										const VerificationFunction& callee =
											module->functions[inst.callee.value];
										std::uint32_t assume_count = 0;
										if (callee.entry.IsValid()
										    && callee.entry.value < callee.blocks.size())
										{
											// Count all entry-block (and contract-prelude) Assume
											// clauses matching CheckCallContracts.
											for (const VerificationInstruction& ci:
											     callee.instructions)
												if (ci.operation == VerificationOperation::Assume)
													++assume_count;
										}
										if (assume_count > 0)
											require_covered(
												fn,
												iid.value,
												inst,
												VerificationObligationKind::RequiresClause,
												assume_count
											);
									}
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
		// Read strings directly from the module table so `rhenium_proof_kernel`
		// stays 100% independent of `VerificationIR.cpp` (standalone TCB binary).
		auto module_string = [&](VerificationStringId id) -> std::string_view
		{
			if (!id.IsValid() || id.value >= module.strings.size())
				return {};
			const VerificationString& rec = module.strings[id.value];
			if (rec.offset > module.string_bytes.size()
			    || rec.length > module.string_bytes.size() - rec.offset)
				return {};
			return std::string_view(module.string_bytes.data() + rec.offset, rec.length);
		};
		ByteWriter w;
		w.U32(static_cast<std::uint32_t>(module.types.size()));
		for (const VerificationType& t: module.types)
		{
			w.U8(static_cast<std::uint8_t>(t.kind));
			w.U32(t.element.value);
			w.U64(t.array_length);
			w.U64(t.byte_size);
			w.U32(t.bit_width);
			w.Bool(t.is_signed);
			w.Bool(t.is_const);
			w.Bool(t.is_secret);
			w.String(module_string(t.name));
		}
		w.U32(static_cast<std::uint32_t>(module.enums.size()));
		for (const VerificationEnum& e: module.enums)
		{
			w.String(module_string(e.name));
			w.U32(e.type.value);
			w.U32(e.first_case);
			w.U32(e.case_count);
		}
		w.U32(static_cast<std::uint32_t>(module.enum_case_values.size()));
		for (std::uint64_t cv: module.enum_case_values)
			w.U64(cv);
		w.U32(static_cast<std::uint32_t>(module.functions.size()));
		for (const VerificationFunction& fn: module.functions)
		{
			w.U32(fn.id.value);
			w.String(module_string(fn.name));
			w.U32(fn.return_type.value);
			w.U32(fn.entry.value);
			w.U32(fn.ensures_block.value);
			w.Bool(fn.is_imported);
			w.Bool(fn.is_extern);
			w.Bool(fn.is_spec);
			w.Bool(fn.is_lemma);
			w.Bool(fn.has_explicit_ensures);
			w.Bool(fn.has_explicit_modifies);
			w.U32(static_cast<std::uint32_t>(fn.modifies_params.size()));
			for (std::uint8_t m: fn.modifies_params)
				w.U8(m);
			w.U32(static_cast<std::uint32_t>(fn.target_features.size()));
			for (const std::string& feat: fn.target_features)
				w.String(feat);
			w.U32(static_cast<std::uint32_t>(fn.symbols.size()));
			for (const VerificationSymbol& s: fn.symbols)
			{
				w.U8(static_cast<std::uint8_t>(s.kind));
				if (s.kind == VerificationSymbolKind::Global)
					w.String(module_string(s.name));
				w.U32(s.type.value);
				w.U32(s.place.value);
				w.U32(s.snapshot_of.value);
				w.Bool(s.is_mutable);
				w.Bool(s.noalias);
				w.Bool(s.out);
			}
			w.U32(static_cast<std::uint32_t>(fn.places.size()));
			for (const VerificationPlace& p: fn.places)
			{
				w.U8(static_cast<std::uint8_t>(p.kind));
				w.U32(p.symbol.value);
				w.U32(p.type.value);
				w.U32(p.region.value);
				w.U32(p.parent.value);
				w.U32(p.field_index);
				w.Bool(p.is_mutable);
			}
			w.U32(static_cast<std::uint32_t>(fn.regions.size()));
			for (const VerificationRegion& r: fn.regions)
			{
				w.U8(static_cast<std::uint8_t>(r.kind));
				w.U32(r.root.value);
				w.U32(r.parent.value);
				w.Bool(r.has_const_element_range);
				w.U64(r.const_element_min_mag);
				w.Bool(r.const_element_min_neg);
				w.U64(r.const_element_max_mag);
				w.Bool(r.const_element_max_neg);
			}
			w.U32(static_cast<std::uint32_t>(fn.address_taken_places.size()));
			for (PlaceId p: fn.address_taken_places)
				w.U32(p.value);
			w.U32(static_cast<std::uint32_t>(fn.region_alias_edges.size()));
			for (const auto& [a, b]: fn.region_alias_edges)
			{
				w.U32(a.value);
				w.U32(b.value);
			}
			w.U32(static_cast<std::uint32_t>(fn.unknown_alias_regions.size()));
			for (RegionId r: fn.unknown_alias_regions)
				w.U32(r.value);
			w.U32(static_cast<std::uint32_t>(fn.blocks.size()));
			for (const VerificationBlock& blk: fn.blocks)
			{
				w.U32(blk.first_instruction.value);
				w.U32(blk.last_instruction.value);
				w.U8(static_cast<std::uint8_t>(blk.terminator.kind));
				w.U32(blk.terminator.value.value);
				w.U32(blk.terminator.first_edge);
				w.U32(blk.terminator.edge_count);
			}
			w.U32(static_cast<std::uint32_t>(fn.instructions.size()));
			for (const VerificationInstruction& inst: fn.instructions)
			{
				w.U8(static_cast<std::uint8_t>(inst.operation));
				w.U32(inst.next.value);
				w.U32(inst.result.value);
				w.U32(inst.type.value);
				w.U32(inst.place.value);
				w.U32(inst.region.value);
				w.U32(inst.callee.value);
				w.U32(inst.sub_block.value);
				w.String(module_string(inst.member));
				w.U32(inst.first_operand);
				w.U32(inst.operand_count);
				w.U32(inst.first_phi_input);
				w.U32(inst.phi_input_count);
				w.U32(inst.first_effect);
				w.U32(inst.effect_count);
				w.U64(inst.immediate);
				w.U8(static_cast<std::uint8_t>(inst.invariant_role));
				w.Bool(inst.in_wrapping);
				w.Bool(inst.in_unsafe);
				w.Bool(inst.immediate_negative);
			}
			w.U32(static_cast<std::uint32_t>(fn.values.size()));
			for (const VerificationValue& val: fn.values)
			{
				w.U32(val.type.value);
				w.U32(val.definition.value);
				w.U32(val.origin.value);
			}
			w.U32(static_cast<std::uint32_t>(fn.operands.size()));
			for (const ValueId& op: fn.operands)
				w.U32(op.value);
			w.U32(static_cast<std::uint32_t>(fn.phi_inputs.size()));
			for (const VerificationPhiInput& phi: fn.phi_inputs)
			{
				w.U32(phi.predecessor.value);
				w.U32(phi.value.value);
			}
			w.U32(static_cast<std::uint32_t>(fn.effects.size()));
			for (const VerificationEffect& ef: fn.effects)
			{
				w.U8(static_cast<std::uint8_t>(ef.kind));
				w.U32(ef.place.value);
				w.U32(ef.region.value);
			}
			w.U32(static_cast<std::uint32_t>(fn.edges.size()));
			for (const VerificationEdge& edge: fn.edges)
			{
				w.U32(edge.from.value);
				w.U32(edge.to.value);
				w.U32(edge.condition.value);
				w.U8(static_cast<std::uint8_t>(edge.kind));
				w.U64(edge.case_lower);
				w.U64(edge.case_upper);
				w.Bool(edge.case_lower_negative);
				w.Bool(edge.case_upper_negative);
			}
		}
		return Sha256U64(w.Data().data(), w.Data().size());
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
		std::vector<ActiveConstraintRef> active;
		active.reserve(certificate.base_constraints.size() + 128u);
		for (const KernelLinearConstraint& c: certificate.base_constraints)
			active.push_back(ActiveConstraintRef{c.terms.data(), c.terms.size(), c.rhs});
		std::size_t         steps_remaining        = 4096;
		std::size_t         coeff_visits_remaining = 8u * 1024u * 1024u;
		FarkasVerifyScratch scratch;
		return VerifyFarkasNode(
			certificate,
			certificate.root,
			active,
			0,
			steps_remaining,
			coeff_visits_remaining,
			scratch,
			error_out
		);
	}

	bool VerifyFarkasCertificateBound(
		const KernelFarkasCertificate& certificate,
		std::uint64_t                  expected_vc_hash,
		std::string&                   error_out
	)
	{
		if (expected_vc_hash != 0 && certificate.vc_hash != expected_vc_hash)
		{
			error_out = "Farkas certificate vc_hash does not match expected query hash";
			return false;
		}
		return VerifyFarkasCertificate(certificate, error_out);
	}

	bool VerifyRupCertificate(
		const KernelRupCertificate& certificate,
		std::string&                error_out
	)
	{
		constexpr std::uint32_t kMaxVars       = 1u << 22;
		constexpr std::size_t   kMaxClauses    = 1u << 20;
		constexpr std::size_t   kMaxSteps      = 1u << 20;
		constexpr std::size_t   kMaxPropVisits = 8u * 1024u * 1024u;
		constexpr std::uint32_t kNoSlot        = 0xFFFFFFFFu;

		if (certificate.num_vars > kMaxVars)
		{
			error_out = "RUP certificate exceeds maximum variable count";
			return false;
		}
		const std::size_t n_init  = certificate.initial_clauses.size();
		const std::size_t n_steps = certificate.steps.size();
		if (n_init > kMaxClauses || n_steps > kMaxSteps)
		{
			error_out = "RUP certificate exceeds clause/step limits";
			return false;
		}
		const std::uint32_t max_lit = certificate.num_vars * 2u;

		// Pre-scan exact literal pool size & max clause ID for single-allocation arena & dense ID map.
		std::size_t   total_lits = 0;
		std::uint32_t max_cid    = 0;
		std::size_t   n_adds     = n_init;
		for (const KernelRupClause& c: certificate.initial_clauses)
		{
			total_lits += c.lits.size();
			if (c.id > max_cid)
				max_cid = c.id;
		}
		for (const KernelRupStep& st: certificate.steps)
		{
			if (!st.is_delete)
			{
				total_lits += st.lits.size();
				++n_adds;
			}
			if (st.clause_id > max_cid)
				max_cid = st.clause_id;
		}
		if (total_lits >= (std::size_t{1} << 30))
		{
			error_out = "RUP certificate exceeds maximum literal pool size";
			return false;
		}

		// Contiguous literal arena + single-word packed clause metadata `(taut<<63)|(len<<32)|off`
		// directly inside the clause-ID table (1 memory load per hint, ZERO id->slot->clause chasing!).
		constexpr std::uint64_t kEmptyPacked = ~std::uint64_t{0};
		auto pack_clause = [](std::uint32_t off, std::uint32_t len, bool taut) noexcept -> std::uint64_t
		{
			return (static_cast<std::uint64_t>(taut ? 1u : 0u) << 63u)
			     | (static_cast<std::uint64_t>(len) << 32u) | static_cast<std::uint64_t>(off);
		};

		struct RupClauseDesc
		{
			std::uint32_t cid;
			std::uint32_t off;
			std::uint32_t len;
			std::uint8_t  alive;
			std::uint8_t  taut;
		};
		std::vector<std::uint32_t> arena;
		arena.reserve(total_lits);
		// Lazily populated ONLY when an unhinted step activates 2WL (ZERO bytes/writes on hinted proofs!).
		std::vector<RupClauseDesc> clauses;

		// Fast clause-ID -> packed descriptor: dense uint64_t array when IDs are compact,
		// flat open-addressed hash table fallback for arbitrary sparse 32-bit clause IDs.
		const bool use_dense_ids =
			(max_cid <= (1u << 22))
			&& (static_cast<std::size_t>(max_cid) <= 4u * (n_adds + 64u));
		std::vector<std::uint64_t> dense_packed;
		struct SparseIdEntry
		{
			std::uint32_t key    = 0u;
			std::uint8_t  st     = 0u;  // 0 = empty, 1 = occupied, 2 = tombstone
			std::uint64_t packed = kEmptyPacked;
		};
		std::vector<SparseIdEntry> sparse_id_map;
		std::uint32_t              sparse_mask     = 0u;
		std::size_t                sparse_used     = 0u;
		std::size_t                sparse_occupied = 0u;

		auto mix32 = [](std::uint32_t x) noexcept -> std::uint32_t
		{
			x ^= x >> 16u;
			x *= 0x7feb352du;
			x ^= x >> 15u;
			x *= 0x846ca68bu;
			x ^= x >> 16u;
			return x;
		};

		auto sparse_rehash = [&](std::size_t cap)
		{
			std::vector<SparseIdEntry> next(cap);
			const std::uint32_t        mask = static_cast<std::uint32_t>(cap - 1u);
			for (const SparseIdEntry& e: sparse_id_map)
			{
				if (e.st != 1u)
					continue;
				std::uint32_t h = mix32(e.key) & mask;
				while (next[h].st == 1u)
					h = (h + 1u) & mask;
				next[h] = e;
			}
			sparse_id_map.swap(next);
			sparse_mask = mask;
			sparse_used = sparse_occupied;
		};

		if (use_dense_ids)
		{
			dense_packed.assign(static_cast<std::size_t>(max_cid) + 1u, kEmptyPacked);
		}
		else
		{
			std::size_t cap = 64u;
			while (cap < (n_adds + 16u) * 2u)
				cap <<= 1u;
			sparse_id_map.resize(cap);
			sparse_mask = static_cast<std::uint32_t>(cap - 1u);
		}

		auto id_find_packed = [&](std::uint32_t cid) noexcept -> std::uint64_t
		{
			if (use_dense_ids)
				return cid < dense_packed.size() ? dense_packed[cid] : kEmptyPacked;
			std::uint32_t h = mix32(cid) & sparse_mask;
			for (;;)
			{
				const SparseIdEntry& e = sparse_id_map[h];
				if (e.st == 0u)
					return kEmptyPacked;
				if (e.st == 1u && e.key == cid)
					return e.packed;
				h = (h + 1u) & sparse_mask;
			}
		};

		auto id_insert_packed = [&](std::uint32_t cid, std::uint64_t packed) -> bool
		{
			if (use_dense_ids)
			{
				if (dense_packed[cid] != kEmptyPacked)
					return false;
				dense_packed[cid] = packed;
				return true;
			}
			if ((sparse_used + 1u) * 10u >= sparse_id_map.size() * 7u)
			{
				std::size_t new_cap = sparse_id_map.size();
				if (sparse_occupied * 2u >= new_cap)
					new_cap <<= 1u;
				sparse_rehash(new_cap);
			}
			std::uint32_t h          = mix32(cid) & sparse_mask;
			std::uint32_t first_tomb = kNoSlot;
			for (;;)
			{
				SparseIdEntry& e = sparse_id_map[h];
				if (e.st == 0u)
				{
					const std::uint32_t dst = (first_tomb != kNoSlot) ? first_tomb : h;
					if (first_tomb == kNoSlot)
						++sparse_used;
					sparse_id_map[dst] = SparseIdEntry{cid, 1u, packed};
					++sparse_occupied;
					return true;
				}
				if (e.st == 1u && e.key == cid)
					return false;
				if (e.st == 2u && first_tomb == kNoSlot)
					first_tomb = h;
				h = (h + 1u) & sparse_mask;
			}
		};

		auto id_erase_packed = [&](std::uint32_t cid) noexcept -> bool
		{
			if (use_dense_ids)
			{
				if (cid >= dense_packed.size() || dense_packed[cid] == kEmptyPacked)
					return false;
				dense_packed[cid] = kEmptyPacked;
				return true;
			}
			std::uint32_t h = mix32(cid) & sparse_mask;
			for (;;)
			{
				SparseIdEntry& e = sparse_id_map[h];
				if (e.st == 0u)
					return false;
				if (e.st == 1u && e.key == cid)
				{
					e.st     = 2u;
					e.packed = kEmptyPacked;
					--sparse_occupied;
					return true;
				}
				h = (h + 1u) & sparse_mask;
			}
		};

		// Branchless 1-byte literal assignment table:
		//   lit_val[l] == 0 (unassigned), 1 (true), 2 (false).
		// Setting literal `l` true sets `lit_val[l] = 1` and `lit_val[l^1] = 2`.
		// Pre-allocated fixed-size trail eliminates every capacity check on push!
		std::vector<std::uint8_t>  lit_val(max_lit, 0u);
		std::vector<std::uint32_t> trail_buf(certificate.num_vars);
		std::uint32_t* const       trail_ptr = trail_buf.data();
		std::size_t                trail_len = 0u;
		std::uint8_t* const        lv_ptr    = lit_val.data();

		auto assign_true = [&](std::uint32_t lit) noexcept -> bool
		{
			const std::uint8_t cur = lv_ptr[lit];
			if (cur == 1u)
				return true;
			if (cur == 2u)
				return false;
			lv_ptr[lit]            = 1u;
			lv_ptr[lit ^ 1u]       = 2u;
			trail_ptr[trail_len++] = lit;
			return true;
		};
		auto unwind_trail = [&]() noexcept
		{
			for (std::size_t ti = 0; ti < trail_len; ++ti)
			{
				const std::uint32_t l = trail_ptr[ti];
				lv_ptr[l]             = 0u;
				lv_ptr[l ^ 1u]        = 0u;
			}
			trail_len = 0u;
		};

		// Validate & load EVERY initial clause in O(len) per clause (zero std::sort!).
		bool derived_empty = false;
		for (const KernelRupClause& c: certificate.initial_clauses)
		{
			if (c.id == 0u)
			{
				error_out = "RUP initial clause has reserved id 0";
				return false;
			}
			const std::uint32_t off     = static_cast<std::uint32_t>(arena.size());
			bool                is_taut = false;
			const std::size_t   raw_n   = c.lits.size();
			if (raw_n <= 3u)
			{
				for (std::uint32_t lit: c.lits)
				{
					if (lit >= max_lit)
					{
						error_out = "RUP initial clause literal out of range";
						return false;
					}
				}
				if (raw_n == 1u)
				{
					arena.push_back(c.lits[0]);
				}
				else if (raw_n == 2u)
				{
					const std::uint32_t a = c.lits[0], b = c.lits[1];
					arena.push_back(a);
					if (b != a)
					{
						if (b == (a ^ 1u))
							is_taut = true;
						arena.push_back(b);
					}
				}
				else if (raw_n == 3u)
				{
					const std::uint32_t a = c.lits[0], b = c.lits[1], d = c.lits[2];
					arena.push_back(a);
					if (b != a)
					{
						if (b == (a ^ 1u))
							is_taut = true;
						arena.push_back(b);
					}
					if (d != a && d != b)
					{
						if (d == (a ^ 1u) || d == (b ^ 1u))
							is_taut = true;
						arena.push_back(d);
					}
				}
			}
			else
			{
				// O(len) dedup + tautology check using `lit_val` (all zeros here).
				for (std::uint32_t lit: c.lits)
				{
					if (lit >= max_lit)
					{
						unwind_trail();
						error_out = "RUP initial clause literal out of range";
						return false;
					}
					const std::uint8_t cur = lv_ptr[lit];
					if (cur == 0u)
					{
						arena.push_back(lit);
						lv_ptr[lit]            = 1u;
						lv_ptr[lit ^ 1u]       = 2u;
						trail_ptr[trail_len++] = lit;
					}
					else if (cur == 2u)
					{
						is_taut = true;
					}
				}
				unwind_trail();
			}
			// Canonicalize every tautology to zero stored arena bytes & length 0 so replay
			// budget accounting is 100% invariant to duplicate literal spelling (fixes F07!).
			std::uint32_t packed_off = off;
			std::uint32_t packed_len = static_cast<std::uint32_t>(arena.size()) - off;
			if (__builtin_expect(is_taut, 0))
			{
				arena.resize(off);
				packed_off = 0u;
				packed_len = 0u;
			}
			if (!id_insert_packed(c.id, pack_clause(packed_off, packed_len, is_taut)))
			{
				error_out = "RUP duplicate initial clause id " + std::to_string(c.id);
				return false;
			}
			if (c.lits.empty())
				derived_empty = true;
		}
		if (derived_empty)
		{
			if (!certificate.steps.empty())
			{
				error_out = "RUP certificate contains trailing steps after initial empty clause";
				return false;
			}
			return true;
		}

		// Lazy Two-Watched-Literals (2WL) state using a single flat watch pool (ZERO cost when
		// all steps are LRAT-hinted, and ~4 total allocations when unhinted!).
		constexpr std::uint32_t kNoWatch = 0xFFFFFFFFu;
		struct WatchNode
		{
			std::uint32_t slot;
			std::uint32_t blocker;
			std::uint32_t next;
		};
		bool                                          wl_ready = false;
		std::vector<std::uint32_t>                    unit_slots;
		std::vector<std::uint32_t>                    watch_head;
		std::vector<WatchNode>                        watch_pool;
		std::vector<std::uint32_t>                    wl_dense_slot;
		std::unordered_map<std::uint32_t, std::uint32_t> wl_sparse_slot;

		auto wl_push_watch = [&](std::uint32_t lit, std::uint32_t slot, std::uint32_t blocker)
		{
			const std::uint32_t idx = static_cast<std::uint32_t>(watch_pool.size());
			watch_pool.push_back(WatchNode{slot, blocker, watch_head[lit]});
			watch_head[lit] = idx;
		};

		auto attach_clause_2wl = [&](std::uint32_t slot)
		{
			const RupClauseDesc& d = clauses[slot];
			if (!d.alive || d.taut || d.len == 0u)
				return;
			if (d.len == 1u)
			{
				unit_slots.push_back(slot);
				return;
			}
			const std::uint32_t l0 = arena[d.off];
			const std::uint32_t l1 = arena[d.off + 1u];
			wl_push_watch(l0, slot, l1);
			wl_push_watch(l1, slot, l0);
		};

		auto wl_record_slot = [&](std::uint32_t cid, std::uint32_t slot)
		{
			if (use_dense_ids)
				wl_dense_slot[cid] = slot;
			else
				wl_sparse_slot[cid] = slot;
		};

		auto wl_mark_deleted = [&](std::uint32_t cid)
		{
			if (use_dense_ids)
			{
				if (cid < wl_dense_slot.size() && wl_dense_slot[cid] != kNoSlot)
				{
					clauses[wl_dense_slot[cid]].alive = 0u;
					wl_dense_slot[cid]                = kNoSlot;
				}
			}
			else
			{
				auto it = wl_sparse_slot.find(cid);
				if (it != wl_sparse_slot.end())
				{
					clauses[it->second].alive = 0u;
					wl_sparse_slot.erase(it);
				}
			}
		};

		auto ensure_2wl = [&]()
		{
			if (wl_ready)
				return;
			wl_ready = true;
			clauses.reserve(n_adds);
			watch_head.assign(max_lit, kNoWatch);
			watch_pool.reserve(n_adds * 2u + 64u);
			if (use_dense_ids)
			{
				wl_dense_slot.assign(dense_packed.size(), kNoSlot);
				for (std::size_t cid = 1u; cid < dense_packed.size(); ++cid)
				{
					const std::uint64_t p = dense_packed[cid];
					if (p == kEmptyPacked)
						continue;
					const std::uint32_t off  = static_cast<std::uint32_t>(p);
					const std::uint32_t len  = static_cast<std::uint32_t>((p >> 32u) & 0x7FFFFFFFu);
					const std::uint8_t  taut = static_cast<std::uint8_t>((p >> 63u) & 1u);
					const std::uint32_t s    = static_cast<std::uint32_t>(clauses.size());
					clauses.push_back(
						RupClauseDesc{static_cast<std::uint32_t>(cid), off, len, 1u, taut}
					);
					wl_dense_slot[cid] = s;
					attach_clause_2wl(s);
				}
			}
			else
			{
				for (const SparseIdEntry& e: sparse_id_map)
				{
					if (e.st != 1u)
						continue;
					const std::uint64_t p    = e.packed;
					const std::uint32_t off  = static_cast<std::uint32_t>(p);
					const std::uint32_t len  = static_cast<std::uint32_t>((p >> 32u) & 0x7FFFFFFFu);
					const std::uint8_t  taut = static_cast<std::uint8_t>((p >> 63u) & 1u);
					const std::uint32_t s    = static_cast<std::uint32_t>(clauses.size());
					clauses.push_back(RupClauseDesc{e.key, off, len, 1u, taut});
					wl_sparse_slot[e.key] = s;
					attach_clause_2wl(s);
				}
			}
		};

		std::size_t prop_visits = 0;

		for (std::size_t si = 0; si < n_steps; ++si)
		{
			const KernelRupStep& step = certificate.steps[si];
			if (step.is_delete)
			{
				if (!step.lits.empty() || !step.hints.empty())
				{
					error_out = "RUP delete step must not contain literals or hints";
					return false;
				}
				if (!id_erase_packed(step.clause_id))
				{
					error_out = "RUP delete step references unknown clause id "
					          + std::to_string(step.clause_id);
					return false;
				}
				if (wl_ready)
					wl_mark_deleted(step.clause_id);
				if (++prop_visits > kMaxPropVisits)
				{
					error_out = "RUP verification exceeded propagation budget";
					return false;
				}
				continue;
			}

			if (step.clause_id == 0u)
			{
				error_out = "RUP addition step has reserved clause id 0";
				return false;
			}
			if (id_find_packed(step.clause_id) != kEmptyPacked)
			{
				error_out = "RUP addition step reuses active clause id "
				          + std::to_string(step.clause_id);
				return false;
			}

			// Single-pass O(len) validation + dedup + tautology detection + negation assumption!
			// At step start `lit_val` is all 0s:
			//   - `lv_ptr[lit] == 0`: unseen -> append to arena, assume `lit^1` true (`lv[lit^1]=1, lv[lit]=2`)
			//   - `lv_ptr[lit] == 2`: duplicate `lit` -> skip
			//   - `lv_ptr[lit] == 1`: `lit^1` already in clause -> tautology!
			const std::uint32_t step_off     = static_cast<std::uint32_t>(arena.size());
			bool                step_is_taut = false;
			for (std::uint32_t lit: step.lits)
			{
				if (__builtin_expect(lit >= max_lit, 0))
				{
					unwind_trail();
					error_out = "RUP step literal out of range";
					return false;
				}
				const std::uint8_t cur = lv_ptr[lit];
				if (cur == 0u)
				{
					arena.push_back(lit);
					const std::uint32_t neg = lit ^ 1u;
					lv_ptr[neg]             = 1u;
					lv_ptr[lit]             = 2u;
					trail_ptr[trail_len++]  = neg;
				}
				else if (cur == 1u)
				{
					step_is_taut = true;
				}
			}
			const std::uint32_t step_len = static_cast<std::uint32_t>(arena.size()) - step_off;

			// For tautologies, rewind arena to canonical 0-length tautology (F07) and still
			// validate that every provided hint ID references an active clause!
			if (__builtin_expect(step_is_taut, 0))
			{
				unwind_trail();
				arena.resize(step_off);
				for (std::uint32_t hid: step.hints)
				{
					if (id_find_packed(hid) == kEmptyPacked)
					{
						error_out = "RUP hint references missing/deleted clause id "
						          + std::to_string(hid);
						return false;
					}
					if (++prop_visits > kMaxPropVisits)
					{
						error_out = "RUP verification exceeded propagation budget";
						return false;
					}
				}
				id_insert_packed(step.clause_id, pack_clause(0u, 0u, true));
				if (wl_ready)
				{
					const std::uint32_t slot = static_cast<std::uint32_t>(clauses.size());
					clauses.push_back(RupClauseDesc{step.clause_id, 0u, 0u, 1u, 1u});
					wl_record_slot(step.clause_id, slot);
				}
				continue;
			}

			bool conflict = false;
			if (!step.hints.empty())
			{
				// LRAT-style ordered unit-propagation hint replay (O(sum of hint sizes)).
				const std::uint32_t* __restrict__ const arena_ptr = arena.data();
				const std::uint32_t* __restrict__ const hints_ptr = step.hints.data();
				const std::size_t                       n_hints   = step.hints.size();
				const std::uint64_t* __restrict__ const dense_ptr =
					use_dense_ids ? dense_packed.data() : nullptr;
				const std::size_t                dense_sz  = dense_packed.size();
				std::uint8_t* __restrict__ const lv_local  = lv_ptr;
				std::uint32_t* __restrict__ const tr_local = trail_ptr;
				std::size_t                      tlen      = trail_len;
				std::size_t                      visits    = prop_visits;

				auto validate_trailing_hints = [&](std::size_t start_hi) -> bool
				{
					for (std::size_t rem = start_hi; rem < n_hints; ++rem)
					{
						if (++visits > kMaxPropVisits)
						{
							trail_len   = tlen;
							prop_visits = visits;
							unwind_trail();
							error_out = "RUP verification exceeded propagation budget";
							return false;
						}
						if (id_find_packed(hints_ptr[rem]) == kEmptyPacked)
						{
							trail_len   = tlen;
							prop_visits = visits;
							unwind_trail();
							error_out = "RUP trailing hint references missing/deleted clause id "
							          + std::to_string(hints_ptr[rem]);
							return false;
						}
					}
					return true;
				};

				for (std::size_t hi = 0; hi < n_hints; ++hi)
				{
					if (use_dense_ids && hi + 2u < n_hints)
					{
						const std::uint32_t ph = hints_ptr[hi + 2u];
						if (ph < dense_sz)
							__builtin_prefetch(dense_ptr + ph, 0, 1);
					}
					const std::uint32_t hid    = hints_ptr[hi];
					const std::uint64_t packed =
						use_dense_ids ? (hid < dense_sz ? dense_ptr[hid] : kEmptyPacked)
						              : id_find_packed(hid);
					if (__builtin_expect(packed == kEmptyPacked, 0))
					{
						trail_len   = tlen;
						prop_visits = visits;
						unwind_trail();
						error_out = "RUP hint references missing/deleted clause id "
						          + std::to_string(hid);
						return false;
					}
					const std::uint32_t hoff = static_cast<std::uint32_t>(packed);
					const std::uint32_t hlen =
						static_cast<std::uint32_t>((packed >> 32u) & 0x7FFFFFFFu);
					const bool htaut = (packed >> 63u) != 0u;
					if (__builtin_expect(htaut, 0))
					{
						// Fixed spelling-independent charge for any tautological hint (F07!).
						if (++visits > kMaxPropVisits)
						{
							trail_len   = tlen;
							prop_visits = visits;
							unwind_trail();
							error_out = "RUP verification exceeded propagation budget";
							return false;
						}
						continue;
					}
					visits += static_cast<std::size_t>(hlen) + 1u;
					if (__builtin_expect(visits > kMaxPropVisits, 0))
					{
						trail_len   = tlen;
						prop_visits = visits;
						unwind_trail();
						error_out = "RUP verification exceeded propagation budget";
						return false;
					}
					const std::uint32_t* const hlits = arena_ptr + hoff;

					// Branchless literal-value scan (ZERO data-dependent branches per literal and
					// ZERO `hlen` dispatch mispredictions!).
					// Invariant: every `lv_local[l]` is in `{0 (unassigned), 1 (true), 2 (false)}`.
					// - `(or_v & 1u) != 0u` iff at least one literal is true (`1u`, satisfied).
					// - Otherwise every `v` is in `{0u, 2u}`, so `rem = 2*hlen - sum_v == 2 * (#unassigned)`:
					//     rem == 2u -> unique unassigned literal `unit_lit` (unit propagation!)
					//     rem == 0u -> all literals falsified (conflict!)
					//     rem >= 4u -> >= 2 unassigned literals (invalid hint!).
					std::uint32_t or_v     = 0u;
					std::uint32_t sum_v    = 0u;
					std::uint32_t unit_lit = 0u;
					for (std::uint32_t k = 0; k < hlen; ++k)
					{
						const std::uint32_t l = hlits[k];
						const std::uint32_t v = lv_local[l];
						or_v  |= v;
						sum_v += v;
						unit_lit = (v == 0u) ? l : unit_lit;
					}
					if (__builtin_expect((or_v & 1u) != 0u, 0))
						continue;
					const std::uint32_t rem = (hlen << 1u) - sum_v;
					if (__builtin_expect(rem == 2u, 1))
					{
						lv_local[unit_lit]      = 1u;
						lv_local[unit_lit ^ 1u] = 2u;
						tr_local[tlen++]        = unit_lit;
						continue;
					}
					if (rem == 0u)
					{
						conflict = true;
						if (!validate_trailing_hints(hi + 1u))
							return false;
						break;
					}
					trail_len   = tlen;
					prop_visits = visits;
					unwind_trail();
					error_out = "RUP hint clause " + std::to_string(hid)
					          + " is not unit or falsified";
					return false;
				}
				trail_len   = tlen;
				prop_visits = visits;
			}
			else
			{
				// Unhinted RUP: Two-Watched-Literals BFS unit propagation on a single flat watch pool!
				ensure_2wl();
				for (std::size_t ui = 0; ui < unit_slots.size();)
				{
					const std::uint32_t uslot = unit_slots[ui];
					if (!clauses[uslot].alive)
					{
						unit_slots[ui] = unit_slots.back();
						unit_slots.pop_back();
						continue;
					}
					prop_visits += 2u;
					if (prop_visits > kMaxPropVisits)
					{
						unwind_trail();
						error_out = "RUP verification exceeded propagation budget";
						return false;
					}
					const std::uint32_t ulit = arena[clauses[uslot].off];
					if (!assign_true(ulit))
					{
						conflict = true;
						break;
					}
					++ui;
				}
				for (std::size_t qhead = 0; qhead < trail_len && !conflict; ++qhead)
				{
					const std::uint32_t false_lit = trail_ptr[qhead] ^ 1u;
					std::uint32_t       prev_idx  = kNoWatch;
					std::uint32_t       cur_idx   = watch_head[false_lit];
					while (cur_idx != kNoWatch)
					{
						const std::uint32_t next_idx = watch_pool[cur_idx].next;
						const std::uint32_t cslot    = watch_pool[cur_idx].slot;
						const RupClauseDesc cd       = clauses[cslot];
						if (!cd.alive)
						{
							if (prev_idx == kNoWatch)
								watch_head[false_lit] = next_idx;
							else
								watch_pool[prev_idx].next = next_idx;
							cur_idx = next_idx;
							continue;
						}
						if (++prop_visits > kMaxPropVisits)
						{
							unwind_trail();
							error_out = "RUP verification exceeded propagation budget";
							return false;
						}
						if (lv_ptr[watch_pool[cur_idx].blocker] == 1u)
						{
							prev_idx = cur_idx;
							cur_idx  = next_idx;
							continue;
						}
						std::uint32_t* const cl = arena.data() + cd.off;
						if (cl[0] == false_lit)
							std::swap(cl[0], cl[1]);
						const std::uint32_t first = cl[0];
						const std::uint8_t  fv    = lv_ptr[first];
						if (fv == 1u)
						{
							watch_pool[cur_idx].blocker = first;
							prev_idx                    = cur_idx;
							cur_idx                     = next_idx;
							continue;
						}
						bool moved = false;
						for (std::uint32_t k = 2u; k < cd.len; ++k)
						{
							if (++prop_visits > kMaxPropVisits)
							{
								unwind_trail();
								error_out = "RUP verification exceeded propagation budget";
								return false;
							}
							if (lv_ptr[cl[k]] != 2u)
							{
								std::swap(cl[1], cl[k]);
								// Unlink `cur_idx` from `false_lit` and relink at head of `cl[1]` (ZERO allocation!).
								if (prev_idx == kNoWatch)
									watch_head[false_lit] = next_idx;
								else
									watch_pool[prev_idx].next = next_idx;
								watch_pool[cur_idx].blocker = first;
								watch_pool[cur_idx].next    = watch_head[cl[1]];
								watch_head[cl[1]]           = cur_idx;
								moved                       = true;
								break;
							}
						}
						if (moved)
						{
							cur_idx = next_idx;
							continue;
						}
						if (fv == 2u)
						{
							conflict = true;
							break;
						}
						// Unit propagation of `first` (`fv == 0u`)!
						lv_ptr[first]          = 1u;
						lv_ptr[first ^ 1u]     = 2u;
						trail_ptr[trail_len++] = first;
						prev_idx               = cur_idx;
						cur_idx                = next_idx;
					}
				}
			}

			unwind_trail();
			if (!conflict)
			{
				error_out = "RUP step " + std::to_string(si) + " (clause id "
				          + std::to_string(step.clause_id) + ") failed unit-propagation check";
				return false;
			}
			id_insert_packed(step.clause_id, pack_clause(step_off, step_len, false));
			if (wl_ready)
			{
				const std::uint32_t new_slot = static_cast<std::uint32_t>(clauses.size());
				clauses.push_back(RupClauseDesc{step.clause_id, step_off, step_len, 1u, 0u});
				wl_record_slot(step.clause_id, new_slot);
				attach_clause_2wl(new_slot);
			}
			if (step.lits.empty())
			{
				derived_empty = true;
				if (si + 1u != n_steps)
				{
					error_out = "RUP certificate contains trailing steps after deriving empty clause";
					return false;
				}
				break;
			}
		}

		if (!derived_empty)
		{
			error_out = "RUP certificate did not derive the empty clause";
			return false;
		}
		return true;
	}

	bool VerifyRupCertificateBound(
		const KernelRupCertificate& certificate,
		std::uint64_t               expected_vc_hash,
		std::string&                error_out
	)
	{
		if (expected_vc_hash != 0 && certificate.vc_hash != expected_vc_hash)
		{
			error_out = "RUP certificate vc_hash does not match expected query hash";
			return false;
		}
		return VerifyRupCertificate(certificate, error_out);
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
			w.U32(ob.clause_index);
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
						w.Bool(pw.has_ir_bindings);
						if (pw.has_ir_bindings)
						{
							w.U32(static_cast<std::uint32_t>(pw.ir_bindings.size()));
							for (const KernelIrVarBinding& b: pw.ir_bindings)
							{
								w.U32(b.var_id);
								w.U8(static_cast<std::uint8_t>(b.kind));
								w.U32(b.ir_id);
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
				case ProofWitnessKind::RupProof:
					{
						const KernelRupCertificate& rc = pw.rup;
						w.U32(rc.num_vars);
						w.U64(rc.vc_hash);
						w.U32(static_cast<std::uint32_t>(rc.initial_clauses.size()));
						for (const KernelRupClause& c: rc.initial_clauses)
						{
							w.U32(c.id);
							w.U32(static_cast<std::uint32_t>(c.lits.size()));
							for (std::uint32_t lit: c.lits)
								w.U32(lit);
						}
						w.U32(static_cast<std::uint32_t>(rc.steps.size()));
						for (const KernelRupStep& s: rc.steps)
						{
							w.Bool(s.is_delete);
							w.U32(s.clause_id);
							w.U32(static_cast<std::uint32_t>(s.lits.size()));
							for (std::uint32_t lit: s.lits)
								w.U32(lit);
							w.U32(static_cast<std::uint32_t>(s.hints.size()));
							for (std::uint32_t h: s.hints)
								w.U32(h);
						}
						w.Bool(pw.has_ir_bindings);
						if (pw.has_ir_bindings)
						{
							w.U32(static_cast<std::uint32_t>(pw.ir_bindings.size()));
							for (const KernelIrVarBinding& b: pw.ir_bindings)
							{
								w.U32(b.var_id);
								w.U8(static_cast<std::uint8_t>(b.kind));
								w.U32(b.ir_id);
							}
						}
						break;
					}
			}
		}

		const auto digest = Sha256(w.Data().data(), w.Data().size());
		for (std::uint8_t b: digest)
			w.U8(b);
		return w.Take();
	}

	std::optional<ProofCertificate> DeserializeProofCertificate(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	)
	{
		if (!data || size < 40)
		{
			error_out = "proof certificate file is too small";
			return std::nullopt;
		}
		if (std::memcmp(data, kCertMagic, 4) != 0)
		{
			error_out = "invalid proof certificate magic header (expected `RCRT`)";
			return std::nullopt;
		}
		const auto expected_digest = Sha256(data, size - 32);
		if (std::memcmp(expected_digest.data(), data + size - 32, 32) != 0)
		{
			error_out = "proof certificate checksum mismatch (file corrupted or tampered)";
			return std::nullopt;
		}

		ByteReader r(data + 4, size - 36);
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
			ob.clause_index         = r.U32();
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
						pw.has_ir_bindings = r.Bool();
						if (pw.has_ir_bindings)
						{
							const std::uint32_t bn = r.U32();
							if (!r.Ok() || bn > 4096u)
							{
								error_out = "invalid Farkas IR binding count in certificate";
								return std::nullopt;
							}
							pw.ir_bindings.reserve(bn);
							for (std::uint32_t k = 0; k < bn; ++k)
							{
								KernelIrVarBinding b;
								b.var_id = r.U32();
								b.kind   = static_cast<KernelIrVarKind>(r.U8());
								b.ir_id  = r.U32();
								pw.ir_bindings.push_back(b);
							}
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
				case ProofWitnessKind::RupProof:
					{
						KernelRupCertificate& rc = pw.rup;
						rc.num_vars              = r.U32();
						rc.vc_hash               = r.U64();
						const std::uint32_t ic_n = r.U32();
						if (!r.Ok() || ic_n > (1u << 20))
						{
							error_out = "invalid RUP initial clause count in certificate";
							return std::nullopt;
						}
						rc.initial_clauses.reserve(ic_n);
						for (std::uint32_t i = 0; i < ic_n; ++i)
						{
							KernelRupClause c;
							c.id                   = r.U32();
							const std::uint32_t ln = r.U32();
							if (!r.Ok() || ln > 65536u)
							{
								error_out = "invalid RUP clause literal count in certificate";
								return std::nullopt;
							}
							c.lits.reserve(ln);
							for (std::uint32_t j = 0; j < ln; ++j)
								c.lits.push_back(r.U32());
							rc.initial_clauses.push_back(std::move(c));
						}
						const std::uint32_t st_n = r.U32();
						if (!r.Ok() || st_n > (1u << 20))
						{
							error_out = "invalid RUP step count in certificate";
							return std::nullopt;
						}
						rc.steps.reserve(st_n);
						for (std::uint32_t i = 0; i < st_n; ++i)
						{
							KernelRupStep s;
							s.is_delete            = r.Bool();
							s.clause_id            = r.U32();
							const std::uint32_t ln = r.U32();
							if (!r.Ok() || ln > 65536u)
							{
								error_out = "invalid RUP step literal count in certificate";
								return std::nullopt;
							}
							s.lits.reserve(ln);
							for (std::uint32_t j = 0; j < ln; ++j)
								s.lits.push_back(r.U32());
							const std::uint32_t hn = r.U32();
							if (!r.Ok() || hn > 65536u)
							{
								error_out = "invalid RUP step hint count in certificate";
								return std::nullopt;
							}
							s.hints.reserve(hn);
							for (std::uint32_t j = 0; j < hn; ++j)
								s.hints.push_back(r.U32());
							rc.steps.push_back(std::move(s));
						}
						pw.has_ir_bindings = r.Bool();
						if (pw.has_ir_bindings)
						{
							const std::uint32_t bn = r.U32();
							if (!r.Ok() || bn > 4096u)
							{
								error_out = "invalid RUP IR binding count in certificate";
								return std::nullopt;
							}
							pw.ir_bindings.reserve(bn);
							for (std::uint32_t k = 0; k < bn; ++k)
							{
								KernelIrVarBinding b;
								b.var_id = r.U32();
								b.kind   = static_cast<KernelIrVarKind>(r.U8());
								b.ir_id  = r.U32();
								pw.ir_bindings.push_back(b);
							}
						}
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
		const std::vector<std::uint8_t> bytes    = SerializeProofCertificate(certificate);
		std::string                     tmp_tmpl = path + ".tmp.XXXXXX";
		std::vector<char>               tmp_buf(tmp_tmpl.begin(), tmp_tmpl.end());
		tmp_buf.push_back('\0');
		const int fd = mkstemp(tmp_buf.data());
		if (fd < 0)
		{
			error_out = "cannot open `" + path + "` for writing";
			return false;
		}
		std::size_t written = 0;
		bool        ok      = true;
		while (written < bytes.size())
		{
			const ssize_t n = write(fd, bytes.data() + written, bytes.size() - written);
			if (n <= 0)
			{
				ok = false;
				break;
			}
			written += static_cast<std::size_t>(n);
		}
		if (close(fd) != 0)
			ok = false;
		if (!ok)
		{
			std::remove(tmp_buf.data());
			error_out = "failed writing proof certificate `" + path + "`";
			return false;
		}
		if (std::rename(tmp_buf.data(), path.c_str()) != 0)
		{
			std::remove(tmp_buf.data());
			error_out = "failed finalizing proof certificate `" + path + "`";
			return false;
		}
		return true;
	}

	std::optional<ProofCertificate> ReadProofCertificateFile(
		const std::string& path,
		std::string&       error_out
	)
	{
		namespace fs = std::filesystem;
		std::error_code ec;
		if (fs::is_directory(path, ec))
		{
			error_out = "proof certificate path `" + path + "` is a directory";
			return std::nullopt;
		}
		std::ifstream in(path, std::ios::binary);
		if (!in)
		{
			error_out = "cannot open proof certificate `" + path + "`";
			return std::nullopt;
		}
		std::vector<std::uint8_t> bytes;
		char                      buf[4096];
		while (in.read(buf, sizeof(buf)) || in.gcount() > 0)
		{
			bytes.insert(
				bytes.end(),
				reinterpret_cast<const std::uint8_t*>(buf),
				reinterpret_cast<const std::uint8_t*>(buf) + in.gcount()
			);
			if (in.eof())
				break;
		}
		if (in.bad())
		{
			error_out = "failed reading proof certificate `" + path + "`";
			return std::nullopt;
		}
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
		    << "status: ";
		if (!result.ok)
		{
			out << "REJECTED";
		}
		else if (result.domain_step_present == 0)
		{
			out << "VERIFIED (kernel-only, 0 prover-trusted steps)";
		}
		else
		{
			out << "VERIFIED (prover-trusted: " << result.domain_step_present
			    << " abstract-interpretation steps)";
		}
		out << "\n"
		    << "obligations: " << result.total_obligations
		    << " (elementary=" << result.elementary_verified
		    << " [interval=" << result.interval_verified
		    << ", farkas=" << result.farkas_verified
		    << ", rup=" << result.rup_verified
		    << ", float=" << result.float_verified
		    << ", enum=" << result.enum_verified
		    << ", const=" << result.constant_verified
		    << "], domain_step=" << result.domain_step_accepted
		    << (result.domain_step_present != result.domain_step_accepted
		            ? ("/" + std::to_string(result.domain_step_present))
		            : std::string())
		    << (result.rejected_obligations > 0
		            ? (", rejected=" + std::to_string(result.rejected_obligations))
		            : std::string())
		    << ")\n";
		return out.str();
	}

	int RunVerifyCertCLI(
		const std::vector<std::string>& arguments,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error
	)
	{
		KernelVerifyOptions options;
		bool                print_summary = true;
		std::string         cert_path;

		for (const std::string& arg: arguments)
		{
			if (arg == "-h" || arg == "--help")
			{
				standard_output
					<< "Usage: rhenium-verify-cert [OPTIONS] CERT.rhcert\n\n"
					<< "Independently verify a Rhenium binary proof certificate using only\n"
					<< "the standalone proof-checking kernel (zero prover/SMT/LLVM deps).\n\n"
					<< "Options:\n"
					<< "  -h, --help     Show this help\n"
					<< "  --minimal-tcb  Reject non-elementary domain-step witnesses (minimal TCB)\n"
					<< "  --quiet        Suppress summary output on success\n";
				return 0;
			}
			if (arg == "--minimal-tcb" || arg == "--strict")
			{
				options.strict_kernel = true;
				continue;
			}
			if (arg == "--quiet")
			{
				print_summary = false;
				continue;
			}
			if (!arg.empty() && arg[0] == '-')
			{
				standard_error << "rhenium-verify-cert: unknown option `" << arg << "`\n";
				return 2;
			}
			if (!cert_path.empty())
			{
				standard_error << "rhenium-verify-cert: expected a single certificate path\n";
				return 2;
			}
			cert_path = arg;
		}

		if (cert_path.empty())
		{
			standard_error << "rhenium-verify-cert: missing `.rhcert` path\n";
			return 2;
		}

		std::string error;
		const auto  cert = ReadProofCertificateFile(cert_path, error);
		if (!cert)
		{
			standard_error << "rhenium-verify-cert: " << error << "\n";
			return 1;
		}

		const KernelVerifyResult result = VerifyStandaloneCertificate(*cert, options);
		if (print_summary || !result.ok)
			standard_output << FormatProofCertificateSummary(*cert, result);
		for (const Diagnostic& d: result.diagnostics)
			standard_error << FormatDiagnostic(d, cert_path) << "\n";
		return result.ok ? 0 : 1;
	}
}  // namespace Rhenium
