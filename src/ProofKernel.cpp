#include "ProofKernel.h"

#if defined(_WIN32)
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#ifndef NOGDI
#define NOGDI
#endif
#include <windows.h>
#include <chrono>
#include <random>
#else
#include <unistd.h>
#endif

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

		// High-throughput FIPS 180-4 SHA-256 (bit-exact with Rhenium::Sha256).
		// Under `-Oz` (WASM kernel), delegates to Rhenium::Sha256 to preserve tiny code size.
#if !defined(__OPTIMIZE_SIZE__)
		static constexpr std::uint32_t kSha256RoundK[64] = {
			0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u,
			0x923f82a4u, 0xab1c5ed5u, 0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
			0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u, 0xe49b69c1u, 0xefbe4786u,
			0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
			0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u,
			0x06ca6351u, 0x14292967u, 0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
			0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u, 0xa2bfe8a1u, 0xa81a664bu,
			0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
			0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au,
			0x5b9cca4fu, 0x682e6ff3u, 0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
			0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u,
		};

		static inline std::uint32_t ShaRotr32(std::uint32_t x, unsigned n) noexcept
		{
			return (x >> n) | (x << (32u - n));
		}

		static inline std::uint32_t ShaLoadBe32(const std::uint8_t* p) noexcept
		{
			std::uint32_t v = 0;
			std::memcpy(&v, p, 4u);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
			return __builtin_bswap32(v);
#else
			return (static_cast<std::uint32_t>(p[0]) << 24u)
			     | (static_cast<std::uint32_t>(p[1]) << 16u)
			     | (static_cast<std::uint32_t>(p[2]) << 8u)
			     | static_cast<std::uint32_t>(p[3]);
#endif
		}

#define RHN_SHA256_ROUND(a, b, c, d, e, f, g, hh, kw)                                          \
	do                                                                                         \
	{                                                                                          \
		const std::uint32_t _s1 = ShaRotr32((e), 6) ^ ShaRotr32((e), 11) ^ ShaRotr32((e), 25); \
		const std::uint32_t _ch = ((e) & (f)) ^ ((~(e)) & (g));                                \
		const std::uint32_t _t1 = (hh) + _s1 + _ch + (kw);                                     \
		const std::uint32_t _s0 = ShaRotr32((a), 2) ^ ShaRotr32((a), 13) ^ ShaRotr32((a), 22); \
		const std::uint32_t _mj = ((a) & (b)) ^ ((a) & (c)) ^ ((b) & (c));                     \
		(d) += _t1;                                                                            \
		(hh) = _t1 + _s0 + _mj;                                                                \
	} while (0)

#define RHN_SHA256_WSTEP(j)                                                                 \
	(w[(j) & 15u] += (ShaRotr32(w[((j) + 1u) & 15u], 7) ^ ShaRotr32(w[((j) + 1u) & 15u], 18) \
	                  ^ (w[((j) + 1u) & 15u] >> 3))                                          \
	               + w[((j) + 9u) & 15u]                                                     \
	               + (ShaRotr32(w[((j) + 14u) & 15u], 17) ^ ShaRotr32(w[((j) + 14u) & 15u], 19) \
	                  ^ (w[((j) + 14u) & 15u] >> 10)))

#define RHN_SHA256_R8_INIT(r)                                                               \
	RHN_SHA256_ROUND(a, b, c, d, e, f, g, hh, kSha256RoundK[(r) + 0u] + w[(r) + 0u]);       \
	RHN_SHA256_ROUND(hh, a, b, c, d, e, f, g, kSha256RoundK[(r) + 1u] + w[(r) + 1u]);       \
	RHN_SHA256_ROUND(g, hh, a, b, c, d, e, f, kSha256RoundK[(r) + 2u] + w[(r) + 2u]);       \
	RHN_SHA256_ROUND(f, g, hh, a, b, c, d, e, kSha256RoundK[(r) + 3u] + w[(r) + 3u]);       \
	RHN_SHA256_ROUND(e, f, g, hh, a, b, c, d, kSha256RoundK[(r) + 4u] + w[(r) + 4u]);       \
	RHN_SHA256_ROUND(d, e, f, g, hh, a, b, c, kSha256RoundK[(r) + 5u] + w[(r) + 5u]);       \
	RHN_SHA256_ROUND(c, d, e, f, g, hh, a, b, kSha256RoundK[(r) + 6u] + w[(r) + 6u]);       \
	RHN_SHA256_ROUND(b, c, d, e, f, g, hh, a, kSha256RoundK[(r) + 7u] + w[(r) + 7u])

#define RHN_SHA256_R8_EXT(r)                                                                \
	RHN_SHA256_ROUND(a, b, c, d, e, f, g, hh, kSha256RoundK[(r) + 0u] + RHN_SHA256_WSTEP((r) + 0u)); \
	RHN_SHA256_ROUND(hh, a, b, c, d, e, f, g, kSha256RoundK[(r) + 1u] + RHN_SHA256_WSTEP((r) + 1u)); \
	RHN_SHA256_ROUND(g, hh, a, b, c, d, e, f, kSha256RoundK[(r) + 2u] + RHN_SHA256_WSTEP((r) + 2u)); \
	RHN_SHA256_ROUND(f, g, hh, a, b, c, d, e, kSha256RoundK[(r) + 3u] + RHN_SHA256_WSTEP((r) + 3u)); \
	RHN_SHA256_ROUND(e, f, g, hh, a, b, c, d, kSha256RoundK[(r) + 4u] + RHN_SHA256_WSTEP((r) + 4u)); \
	RHN_SHA256_ROUND(d, e, f, g, hh, a, b, c, kSha256RoundK[(r) + 5u] + RHN_SHA256_WSTEP((r) + 5u)); \
	RHN_SHA256_ROUND(c, d, e, f, g, hh, a, b, kSha256RoundK[(r) + 6u] + RHN_SHA256_WSTEP((r) + 6u)); \
	RHN_SHA256_ROUND(b, c, d, e, f, g, hh, a, kSha256RoundK[(r) + 7u] + RHN_SHA256_WSTEP((r) + 7u))

#define RHN_SHA256_BLOCKS_BODY()                                                            \
	std::uint32_t h0 = h[0], h1 = h[1], h2 = h[2], h3 = h[3];                               \
	std::uint32_t h4 = h[4], h5 = h[5], h6 = h[6], h7 = h[7];                               \
	for (std::size_t bi = 0u; bi < n_blocks; ++bi)                                          \
	{                                                                                       \
		const std::uint8_t* const blk = data + bi * 64u;                                    \
		std::uint32_t             w[16];                                                    \
		for (unsigned i = 0u; i < 16u; ++i)                                                 \
			w[i] = ShaLoadBe32(blk + i * 4u);                                               \
		std::uint32_t a = h0, b = h1, c = h2, d = h3;                                       \
		std::uint32_t e = h4, f = h5, g = h6, hh = h7;                                      \
		RHN_SHA256_R8_INIT(0u);                                                             \
		RHN_SHA256_R8_INIT(8u);                                                             \
		RHN_SHA256_R8_EXT(16u);                                                             \
		RHN_SHA256_R8_EXT(24u);                                                             \
		RHN_SHA256_R8_EXT(32u);                                                             \
		RHN_SHA256_R8_EXT(40u);                                                             \
		RHN_SHA256_R8_EXT(48u);                                                             \
		RHN_SHA256_R8_EXT(56u);                                                             \
		h0 += a;                                                                            \
		h1 += b;                                                                            \
		h2 += c;                                                                            \
		h3 += d;                                                                            \
		h4 += e;                                                                            \
		h5 += f;                                                                            \
		h6 += g;                                                                            \
		h7 += hh;                                                                           \
	}                                                                                       \
	h[0] = h0;                                                                              \
	h[1] = h1;                                                                              \
	h[2] = h2;                                                                              \
	h[3] = h3;                                                                              \
	h[4] = h4;                                                                              \
	h[5] = h5;                                                                              \
	h[6] = h6;                                                                              \
	h[7] = h7

		void KernelSha256BlocksScalar(
			std::uint32_t       h[8],
			const std::uint8_t* data,
			std::size_t         n_blocks
		) noexcept
		{
			RHN_SHA256_BLOCKS_BODY();
		}

#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
		__attribute__((target("bmi,bmi2"))) void KernelSha256BlocksBmi2(
			std::uint32_t       h[8],
			const std::uint8_t* data,
			std::size_t         n_blocks
		) noexcept
		{
			RHN_SHA256_BLOCKS_BODY();
		}
#endif

#undef RHN_SHA256_BLOCKS_BODY
#undef RHN_SHA256_R8_EXT
#undef RHN_SHA256_R8_INIT
#undef RHN_SHA256_WSTEP
#undef RHN_SHA256_ROUND
#endif

		std::array<std::uint8_t, 32> KernelSha256(const std::uint8_t* data, std::size_t size)
		{
#if defined(__OPTIMIZE_SIZE__)
			return Sha256(data, size);
#else
			std::uint32_t h[8] = {
				0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
				0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u,
			};
			auto compress = [&](const std::uint8_t* p, std::size_t n_blocks) noexcept
			{
				if (n_blocks == 0u)
					return;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
				static const bool kUseBmi2 =
					__builtin_cpu_supports("bmi") && __builtin_cpu_supports("bmi2");
				if (kUseBmi2)
				{
					KernelSha256BlocksBmi2(h, p, n_blocks);
					return;
				}
#endif
				KernelSha256BlocksScalar(h, p, n_blocks);
			};

			const std::size_t full_blocks = size / 64u;
			compress(data, full_blocks);

			std::uint8_t      tail[128] = {};
			const std::size_t rem       = size - full_blocks * 64u;
			if (rem > 0u)
				std::memcpy(tail, data + full_blocks * 64u, rem);
			tail[rem]                     = 0x80u;
			const std::size_t tail_blocks = rem < 56u ? 1u : 2u;
			const std::size_t total_len   = tail_blocks * 64u;
			const std::uint64_t bit_len   = static_cast<std::uint64_t>(size) * 8u;
			for (unsigned i = 0u; i < 8u; ++i)
				tail[total_len - 1u - i] = static_cast<std::uint8_t>((bit_len >> (i * 8u)) & 0xffu);
			compress(tail, tail_blocks);

			std::array<std::uint8_t, 32> out{};
			for (unsigned i = 0u; i < 8u; ++i)
			{
				out[i * 4u + 0u] = static_cast<std::uint8_t>((h[i] >> 24u) & 0xffu);
				out[i * 4u + 1u] = static_cast<std::uint8_t>((h[i] >> 16u) & 0xffu);
				out[i * 4u + 2u] = static_cast<std::uint8_t>((h[i] >> 8u) & 0xffu);
				out[i * 4u + 3u] = static_cast<std::uint8_t>(h[i] & 0xffu);
			}
			return out;
#endif
		}

		// Contiguous sorted vector-backed map eliminating per-entry heap-node churn
		// in `IrProvenanceAnalyzer::IrState` (single memcpy on state copy, O(|a|+|b|) merge join).
		template <typename K, typename V>
		class FlatSortedMap
		{
		public:
			using value_type     = std::pair<K, V>;
			using iterator       = typename std::vector<value_type>::iterator;
			using const_iterator = typename std::vector<value_type>::const_iterator;

			bool           empty() const noexcept { return m_data.empty(); }
			std::size_t    size() const noexcept { return m_data.size(); }
			void           clear() noexcept { m_data.clear(); }
			void           reserve(std::size_t n) { m_data.reserve(n); }
			iterator       begin() noexcept { return m_data.begin(); }
			iterator       end() noexcept { return m_data.end(); }
			const_iterator begin() const noexcept { return m_data.begin(); }
			const_iterator end() const noexcept { return m_data.end(); }

			const_iterator find(K key) const noexcept
			{
				const value_type* const p  = m_data.data();
				std::size_t             lo = 0u;
				std::size_t             hi = m_data.size();
				while (lo < hi)
				{
					const std::size_t mid = lo + ((hi - lo) >> 1u);
					if (p[mid].first < key)
						lo = mid + 1u;
					else
						hi = mid;
				}
				if (lo < m_data.size() && p[lo].first == key)
					return m_data.begin() + static_cast<std::ptrdiff_t>(lo);
				return m_data.end();
			}

			iterator find(K key) noexcept
			{
				const const_iterator cit = static_cast<const FlatSortedMap*>(this)->find(key);
				return m_data.begin() + (cit - m_data.cbegin());
			}

			std::size_t count(K key) const noexcept { return find(key) != end() ? 1u : 0u; }

			V& operator[](K key)
			{
				if (!m_data.empty())
				{
					if (m_data.back().first == key)
						return m_data.back().second;
					if (m_data.back().first < key)
					{
						m_data.emplace_back(key, V{});
						return m_data.back().second;
					}
				}
				const value_type* const p  = m_data.data();
				std::size_t             lo = 0u;
				std::size_t             hi = m_data.size();
				while (lo < hi)
				{
					const std::size_t mid = lo + ((hi - lo) >> 1u);
					if (p[mid].first < key)
						lo = mid + 1u;
					else
						hi = mid;
				}
				if (lo < m_data.size() && m_data[lo].first == key)
					return m_data[lo].second;
				auto it = m_data.emplace(
					m_data.begin() + static_cast<std::ptrdiff_t>(lo), key, V{}
				);
				return it->second;
			}

			void append_sorted(K key, const V& val) { m_data.emplace_back(key, val); }

			std::pair<iterator, bool> emplace(K key, const V& val)
			{
				if (!m_data.empty() && m_data.back().first < key)
				{
					m_data.emplace_back(key, val);
					return {m_data.end() - 1, true};
				}
				const value_type* const p  = m_data.data();
				std::size_t             lo = 0u;
				std::size_t             hi = m_data.size();
				while (lo < hi)
				{
					const std::size_t mid = lo + ((hi - lo) >> 1u);
					if (p[mid].first < key)
						lo = mid + 1u;
					else
						hi = mid;
				}
				if (lo < m_data.size() && m_data[lo].first == key)
					return {m_data.begin() + static_cast<std::ptrdiff_t>(lo), false};
				auto it = m_data.emplace(
					m_data.begin() + static_cast<std::ptrdiff_t>(lo), key, val
				);
				return {it, true};
			}

			std::size_t erase(K key)
			{
				auto it = find(key);
				if (it == m_data.end())
					return 0u;
				m_data.erase(it);
				return 1u;
			}

			iterator erase(iterator it) { return m_data.erase(it); }

			bool operator==(const FlatSortedMap& o) const { return m_data == o.m_data; }
			bool operator!=(const FlatSortedMap& o) const { return m_data != o.m_data; }

		private:
			std::vector<value_type> m_data;
		};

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

		bool KernelEnumValueMatchesCases(
			KernelInt128         value,
			std::uint32_t        target_bit_width,
			bool                 target_is_signed,
			bool                 in_wrapping,
			const std::uint64_t* cases,
			std::size_t          case_count,
			std::string&         error_out
		)
		{
			if (target_bit_width == 0 || target_bit_width > 128)
			{
				error_out = "enum witness has invalid target bit width";
				return false;
			}
			auto fits_target = [&](KernelInt128 v) -> bool
			{
				if (target_bit_width == 128)
					return target_is_signed || v >= 0;
				return FitsIntType(v, target_bit_width, target_is_signed);
			};

			KernelInt128 candidate = value;
			if (!in_wrapping)
			{
				if (!fits_target(value))
				{
					error_out = "enum witness value outside target enum underlying range";
					return false;
				}
			}
			else if (target_bit_width == 128)
			{
				// For `u128`, any negative `KernelInt128` wraps to `2^128 + value >= 2^127`,
				// which exceeds every declared `uint64_t` enum case value.
				if (!target_is_signed && value < 0)
				{
					error_out = "wrapping u128 enum witness value is not a declared case";
					return false;
				}
			}
			else
			{
				const KernelUInt128 mask     = (KernelUInt128{1} << target_bit_width) - 1u;
				const KernelUInt128 low      = static_cast<KernelUInt128>(value) & mask;
				const KernelUInt128 sign_bit = KernelUInt128{1} << (target_bit_width - 1u);
				if (target_is_signed && (low & sign_bit) != 0)
					candidate = static_cast<KernelInt128>(low - sign_bit)
					          - static_cast<KernelInt128>(sign_bit);
				else
					candidate = static_cast<KernelInt128>(low);
			}

			for (std::size_t i = 0; i < case_count; ++i)
			{
				const std::uint64_t cv       = cases[i];
				const KernelInt128  case_val =
					target_is_signed
						? (cv >= (std::uint64_t{1} << 63)
						       ? (static_cast<KernelInt128>(cv - (std::uint64_t{1} << 63))
						          - static_cast<KernelInt128>(std::uint64_t{1} << 63))
						       : static_cast<KernelInt128>(cv))
						: static_cast<KernelInt128>(cv);
				if (fits_target(case_val) && case_val == candidate)
					return true;
			}
			error_out = "enum witness value is not a declared case";
			return false;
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
			const std::vector<std::uint64_t>* cases_ptr        = &w.enum_cases;
			std::vector<std::uint64_t>        ir_cases;
			std::uint32_t                     target_bit_width = w.target_bit_width;
			bool                              target_is_signed = w.target_is_signed;
			if (module)
			{
				if (!w.enum_type.IsValid() || w.enum_type.value >= module->types.size()
				    || module->types[w.enum_type.value].kind != VerificationTypeKind::Enum)
				{
					error_out = "enum witness references invalid enum type in VerificationIR";
					return false;
				}
				const VerificationType& ety = module->types[w.enum_type.value];
				if (w.target_bit_width != ety.bit_width || w.target_is_signed != ety.is_signed)
				{
					error_out = "enum witness underlying integer type does not match VerificationIR";
					return false;
				}
				target_bit_width = ety.bit_width;
				target_is_signed = ety.is_signed;
				for (const VerificationEnum& e: module->enums)
				{
					if (e.type != w.enum_type)
						continue;
					if (e.first_case <= module->enum_case_values.size()
					    && e.case_count <= module->enum_case_values.size() - e.first_case)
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
			if (target_bit_width == 0 || target_bit_width > 128)
			{
				error_out = "enum witness has invalid target bit width";
				return false;
			}
			KernelInt128 span = 0;
			if (!CheckedSub128(w.enum_interval.hi, w.enum_interval.lo, span) || span < 0
			    || span > 1024)
			{
				error_out = "enum witness value interval too wide for kernel verification";
				return false;
			}
			for (KernelInt128 v = w.enum_interval.lo;; ++v)
			{
				if (!KernelEnumValueMatchesCases(
						v,
						target_bit_width,
						target_is_signed,
						w.enum_wrapping,
						cases_ptr->data(),
						cases_ptr->size(),
						error_out
					))
					return false;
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

		class FlatObligationKeySet
		{
		public:
			void Reserve(std::size_t expected)
			{
				std::size_t cap = 16u;
				while (cap < (std::size_t{1} << 24) && cap * 7u < expected * 10u + 10u)
					cap <<= 1u;
				if (cap > m_slots.size())
					Rehash(cap);
			}

			bool Contains(const ObligationKey& key) const noexcept
			{
				if (m_slots.empty())
					return false;
				const std::size_t mask = m_slots.size() - 1u;
				std::size_t       pos  = HashKey(key) & mask;
				for (;;)
				{
					const Slot& s = m_slots[pos];
					if (!s.occupied)
						return false;
					if (s.key == key)
						return true;
					pos = (pos + 1u) & mask;
				}
			}

			bool Insert(const ObligationKey& key)
			{
				if (m_slots.empty())
					Rehash(16u);
				else if ((m_size + 1u) * 10u >= m_slots.size() * 7u)
					Rehash(m_slots.size() << 1u);
				const std::size_t mask = m_slots.size() - 1u;
				std::size_t       pos  = HashKey(key) & mask;
				for (;;)
				{
					Slot& s = m_slots[pos];
					if (!s.occupied)
					{
						s.occupied = true;
						s.key      = key;
						++m_size;
						return true;
					}
					if (s.key == key)
						return false;
					pos = (pos + 1u) & mask;
				}
			}

		private:
			struct Slot
			{
				ObligationKey key;
				bool          occupied = false;
			};

			static inline std::size_t HashKey(const ObligationKey& k) noexcept
			{
				auto mix = [](std::uint64_t x) noexcept -> std::uint64_t
				{
					x += 0x9e3779b97f4a7c15ULL;
					x = (x ^ (x >> 30u)) * 0xbf58476d1ce4e5b9ULL;
					x = (x ^ (x >> 27u)) * 0x94d049bb133111ebULL;
					return x ^ (x >> 31u);
				};
				std::uint64_t h = mix((static_cast<std::uint64_t>(k.fn) << 32u) | k.inst);
				h               = mix(h ^ static_cast<std::uint64_t>(k.clause_index));
				h               = mix(h ^ static_cast<std::uint64_t>(k.kind));
				return static_cast<std::size_t>(h);
			}

			void Rehash(std::size_t new_cap)
			{
				std::vector<Slot> next(new_cap);
				const std::size_t mask = new_cap - 1u;
				for (const Slot& s: m_slots)
				{
					if (!s.occupied)
						continue;
					std::size_t pos = HashKey(s.key) & mask;
					while (next[pos].occupied)
						pos = (pos + 1u) & mask;
					next[pos] = s;
				}
				m_slots.swap(next);
			}

			std::vector<Slot> m_slots;
			std::size_t       m_size = 0u;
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
			void Reserve(std::size_t n) { m_buf.reserve(n); }
			void U8(std::uint8_t v) { m_buf.push_back(v); }
			void Bool(bool v) { U8(v ? 1u : 0u); }
			void U32(std::uint32_t v)
			{
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				const std::size_t off = m_buf.size();
				m_buf.resize(off + 4u);
				std::memcpy(m_buf.data() + off, &v, 4u);
#else
				for (unsigned i = 0; i < 4; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
#endif
			}
			void U64(std::uint64_t v)
			{
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				const std::size_t off = m_buf.size();
				m_buf.resize(off + 8u);
				std::memcpy(m_buf.data() + off, &v, 8u);
#else
				for (unsigned i = 0; i < 8; ++i)
					U8(static_cast<std::uint8_t>((v >> (i * 8u)) & 0xffu));
#endif
			}
			void Bytes32(const std::array<std::uint8_t, 32>& bytes)
			{
				m_buf.insert(m_buf.end(), bytes.begin(), bytes.end());
			}
			void I128(KernelInt128 v)
			{
				const KernelUInt128 u  = static_cast<KernelUInt128>(v);
				const std::uint64_t lo = static_cast<std::uint64_t>(u);
				const std::uint64_t hi = static_cast<std::uint64_t>(u >> 64u);
				U64(lo);
				U64(hi);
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
			bool Ok() const noexcept { return !m_error; }
			bool AtEnd() const noexcept { return m_pos == m_size; }

			static inline std::uint32_t LoadU32Unchecked(const std::uint8_t* p) noexcept
			{
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				std::uint32_t v = 0;
				std::memcpy(&v, p, 4u);
				return v;
#else
				return static_cast<std::uint32_t>(p[0])
				     | (static_cast<std::uint32_t>(p[1]) << 8u)
				     | (static_cast<std::uint32_t>(p[2]) << 16u)
				     | (static_cast<std::uint32_t>(p[3]) << 24u);
#endif
			}

			static inline std::uint64_t LoadU64Unchecked(const std::uint8_t* p) noexcept
			{
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				std::uint64_t v = 0;
				std::memcpy(&v, p, 8u);
				return v;
#else
				return static_cast<std::uint64_t>(LoadU32Unchecked(p))
				     | (static_cast<std::uint64_t>(LoadU32Unchecked(p + 4u)) << 32u);
#endif
			}

			static inline KernelInt128 LoadI128Unchecked(const std::uint8_t* p) noexcept
			{
				const std::uint64_t lo = LoadU64Unchecked(p);
				const std::uint64_t hi = LoadU64Unchecked(p + 8u);
				return static_cast<KernelInt128>(
					static_cast<KernelUInt128>(lo) | (static_cast<KernelUInt128>(hi) << 64u)
				);
			}

			std::uint8_t U8() noexcept
			{
				if (__builtin_expect(m_error || m_size - m_pos < 1u, 0))
				{
					m_error = true;
					return 0;
				}
				return m_data[m_pos++];
			}
			bool Bool() noexcept { return U8() != 0; }
			std::uint32_t U32() noexcept
			{
				if (__builtin_expect(m_error || m_size - m_pos < 4u, 0))
				{
					m_error = true;
					return 0;
				}
				const std::uint32_t v = LoadU32Unchecked(m_data + m_pos);
				m_pos += 4u;
				return v;
			}
			std::uint64_t U64() noexcept
			{
				if (__builtin_expect(m_error || m_size - m_pos < 8u, 0))
				{
					m_error = true;
					return 0;
				}
				const std::uint64_t v = LoadU64Unchecked(m_data + m_pos);
				m_pos += 8u;
				return v;
			}
			std::array<std::uint8_t, 32> Bytes32() noexcept
			{
				std::array<std::uint8_t, 32> out{};
				if (__builtin_expect(m_error || 32u > m_size - m_pos, 0))
				{
					m_error = true;
					return out;
				}
				std::memcpy(out.data(), m_data + m_pos, 32u);
				m_pos += 32u;
				return out;
			}
			KernelInt128 I128() noexcept
			{
				if (__builtin_expect(m_error || m_size - m_pos < 16u, 0))
				{
					m_error = true;
					return 0;
				}
				const KernelInt128 v = LoadI128Unchecked(m_data + m_pos);
				m_pos += 16u;
				return v;
			}
			double Double() noexcept
			{
				const std::uint64_t bits = U64();
				double              d    = 0.0;
				std::memcpy(&d, &bits, sizeof(d));
				return d;
			}
			std::string String()
			{
				const std::uint32_t len = U32();
				if (__builtin_expect(m_error || len > m_size - m_pos, 0))
				{
					m_error = true;
					return {};
				}
				std::string out(reinterpret_cast<const char*>(m_data + m_pos), len);
				m_pos += len;
				return out;
			}
			SourceSpan Span() noexcept
			{
				SourceSpan sp;
				if (__builtin_expect(m_error || m_size - m_pos < 32u, 0))
				{
					m_error = true;
					return sp;
				}
				const std::uint8_t* const p = m_data + m_pos;
				sp.begin.offset             = static_cast<std::size_t>(LoadU64Unchecked(p + 0u));
				sp.begin.line               = LoadU32Unchecked(p + 8u);
				sp.begin.column             = LoadU32Unchecked(p + 12u);
				sp.end.offset               = static_cast<std::size_t>(LoadU64Unchecked(p + 16u));
				sp.end.line                 = LoadU32Unchecked(p + 24u);
				sp.end.column               = LoadU32Unchecked(p + 28u);
				m_pos += 32u;
				return sp;
			}
			void ReadU32Vec(std::uint32_t n, std::vector<std::uint32_t>& out)
			{
				const std::size_t need = static_cast<std::size_t>(n) * 4u;
				if (__builtin_expect(m_error || need > m_size - m_pos, 0))
				{
					m_error = true;
					return;
				}
				out.resize(n);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				if (need > 0u)
					std::memcpy(out.data(), m_data + m_pos, need);
#else
				const std::uint8_t* p = m_data + m_pos;
				for (std::uint32_t i = 0; i < n; ++i, p += 4u)
					out[i] = LoadU32Unchecked(p);
#endif
				m_pos += need;
			}
			void ReadU64Vec(std::uint32_t n, std::vector<std::uint64_t>& out)
			{
				const std::size_t need = static_cast<std::size_t>(n) * 8u;
				if (__builtin_expect(m_error || need > m_size - m_pos, 0))
				{
					m_error = true;
					return;
				}
				out.resize(n);
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
				if (need > 0u)
					std::memcpy(out.data(), m_data + m_pos, need);
#else
				const std::uint8_t* p = m_data + m_pos;
				for (std::uint32_t i = 0; i < n; ++i, p += 8u)
					out[i] = LoadU64Unchecked(p);
#endif
				m_pos += need;
			}
			void ReadTermPairs(
				std::uint32_t                                        n,
				std::vector<std::pair<std::uint32_t, KernelInt128>>& out
			)
			{
				const std::size_t need = static_cast<std::size_t>(n) * 20u;
				if (__builtin_expect(m_error || need > m_size - m_pos, 0))
				{
					m_error = true;
					return;
				}
				out.resize(n);
				const std::uint8_t* p = m_data + m_pos;
				for (std::uint32_t i = 0; i < n; ++i, p += 20u)
				{
					out[i].first  = LoadU32Unchecked(p);
					out[i].second = LoadI128Unchecked(p + 4u);
				}
				m_pos += need;
			}
			KernelLinearConstraint Constraint()
			{
				KernelLinearConstraint c;
				const std::uint32_t    n = U32();
				if (__builtin_expect(m_error || n > 1024u, 0))
				{
					m_error = true;
					return c;
				}
				const std::size_t need = static_cast<std::size_t>(n) * 20u + 16u;
				if (__builtin_expect(need > m_size - m_pos, 0))
				{
					m_error = true;
					return c;
				}
				c.terms.resize(n);
				const std::uint8_t* p = m_data + m_pos;
				for (std::uint32_t i = 0; i < n; ++i, p += 20u)
				{
					c.terms[i].first  = LoadU32Unchecked(p);
					c.terms[i].second = LoadI128Unchecked(p + 4u);
				}
				c.rhs = LoadI128Unchecked(p);
				m_pos += need;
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

		OptInterval EvalBitCountIv(
			VerificationOperation op,
			OptInterval           arg,
			std::uint32_t         bw
		)
		{
			if (bw == 0u || bw > 64u)
				return OptInterval::Unknown();
			const KernelUInt128 max_u =
				(bw == 64u) ? kU64Max : ((KernelUInt128{1} << bw) - 1u);
			if (arg.known && arg.lo == arg.hi && arg.lo >= 0
			    && static_cast<KernelUInt128>(arg.lo) <= max_u)
			{
				const std::uint64_t v = static_cast<std::uint64_t>(arg.lo);
				std::uint32_t       c = 0u;
				if (op == VerificationOperation::CountTrailingZeros)
				{
					if (v == 0u)
						c = bw;
					else
						while (c < bw && ((v >> c) & 1u) == 0u)
							++c;
				}
				else if (op == VerificationOperation::CountLeadingZeros)
				{
					if (v == 0u)
						c = bw;
					else
						while (c < bw && ((v >> (bw - 1u - c)) & 1u) == 0u)
							++c;
				}
				else
				{
					for (std::uint32_t i = 0u; i < bw; ++i)
						c += static_cast<std::uint32_t>((v >> i) & 1u);
				}
				return OptInterval::Exact(static_cast<KernelInt128>(c));
			}
			if (arg.known && arg.lo >= 1 && static_cast<KernelUInt128>(arg.hi) <= max_u)
			{
				if (op == VerificationOperation::PopCount)
					return OptInterval::Range(1, static_cast<KernelInt128>(bw));
				return OptInterval::Range(0, static_cast<KernelInt128>(bw - 1u));
			}
			return OptInterval::Range(0, static_cast<KernelInt128>(bw));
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

		bool IsStrictlySortedNonZero(
			const std::vector<std::pair<std::uint32_t, KernelInt128>>& terms
		) noexcept
		{
			for (std::size_t i = 0; i < terms.size(); ++i)
			{
				if (terms[i].second == 0)
					return false;
				if (i > 0 && terms[i - 1].first >= terms[i].first)
					return false;
			}
			return true;
		}

		KernelLinearConstraint NormalizeLinearConstraint(const KernelLinearConstraint& in)
		{
			if (IsStrictlySortedNonZero(in.terms))
				return in;
			KernelLinearConstraint out;
			out.rhs = in.rhs;
			out.terms.reserve(in.terms.size());
			for (const auto& [v, c]: in.terms)
				if (c != 0)
					out.terms.emplace_back(v, c);
			// Stable sort preserves exact left-to-right duplicate accumulation order
			// (matching CheckedAdd128 overflow behavior identically to the map version).
			if (out.terms.size() <= 16)
			{
				for (std::size_t i = 1; i < out.terms.size(); ++i)
				{
					const auto  key = out.terms[i];
					std::size_t j   = i;
					while (j > 0 && out.terms[j - 1].first > key.first)
					{
						out.terms[j] = out.terms[j - 1];
						--j;
					}
					out.terms[j] = key;
				}
			}
			else
			{
				std::stable_sort(
					out.terms.begin(),
					out.terms.end(),
					[](const auto& a, const auto& b) { return a.first < b.first; }
				);
			}
			std::size_t w = 0;
			for (std::size_t i = 0; i < out.terms.size();)
			{
				const std::uint32_t key = out.terms[i].first;
				KernelInt128        sum = out.terms[i].second;
				++i;
				while (i < out.terms.size() && out.terms[i].first == key)
				{
					if (!CheckedAdd128(sum, out.terms[i].second, sum))
						return in;
					++i;
				}
				if (sum != 0)
					out.terms[w++] = {key, sum};
			}
			out.terms.resize(w);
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

		bool LinearConstraintImpliedBySingleRaw(
			const std::pair<std::uint32_t, KernelInt128>* tt,
			std::size_t                                   target_len,
			KernelInt128                                  target_rhs,
			const std::pair<std::uint32_t, KernelInt128>* premise_terms,
			std::size_t                                   premise_len,
			KernelInt128                                  premise_rhs
		) noexcept
		{
			if (target_len != premise_len)
				return false;
			if (premise_len == 0u)
				return target_rhs >= premise_rhs;
			if (tt[0].first != premise_terms[0].first)
				return false;
			if (premise_len >= 2u
			    && tt[premise_len - 1u].first != premise_terms[premise_len - 1u].first)
				return false;
			const KernelInt128 tc0 = tt[0].second;
			const KernelInt128 pc0 = premise_terms[0].second;
			if (tc0 == pc0 && tc0 != 0)
			{
				for (std::size_t i = 1u; i < premise_len; ++i)
				{
					if (tt[i].first != premise_terms[i].first
					    || tt[i].second != premise_terms[i].second || tt[i].second == 0)
						return false;
				}
				return target_rhs >= premise_rhs;
			}
			KernelInt128 scale_num = 0;
			KernelInt128 scale_den = 0;
			for (std::size_t i = 0; i < premise_len; ++i)
			{
				if (tt[i].first != premise_terms[i].first)
					return false;
				const KernelInt128 tc = tt[i].second;
				const KernelInt128 pc = premise_terms[i].second;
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
			if (!CheckedMul128(target_rhs, scale_den, lhs_r)
			    || !CheckedMul128(premise_rhs, scale_num, rhs_r))
				return false;
			return lhs_r >= rhs_r;
		}

		bool LinearConstraintImpliedBySingleTerms(
			const KernelLinearConstraint&                 target,
			const std::pair<std::uint32_t, KernelInt128>* premise_terms,
			std::size_t                                   premise_len,
			KernelInt128                                  premise_rhs
		)
		{
			return LinearConstraintImpliedBySingleRaw(
				target.terms.data(), target.terms.size(), target.rhs, premise_terms, premise_len,
				premise_rhs
			);
		}

		bool LinearConstraintImpliedBySingle(
			const KernelLinearConstraint& target,
			const KernelLinearConstraint& premise
		)
		{
			return LinearConstraintImpliedBySingleTerms(
				target, premise.terms.data(), premise.terms.size(), premise.rhs
			);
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
			struct LinearForm
			{
				bool                                                valid = false;
				std::vector<std::pair<std::uint32_t, KernelInt128>> terms;
				KernelInt128                                        constant = 0;
			};

			struct IrState
			{
				bool                                             reachable     = false;
				bool                                             contradictory = false;
				FlatSortedMap<std::uint32_t, OptInterval>        val_iv;
				FlatSortedMap<std::uint32_t, OptInterval>        place_iv;
				FlatSortedMap<std::uint32_t, OptInterval>        val_len_iv;
				FlatSortedMap<std::uint32_t, OptInterval>        place_len_iv;
				FlatSortedMap<std::uint32_t, OptInterval>        region_elem_iv;
				FlatSortedMap<std::uint32_t, IrFloatBounds>      val_float;
				FlatSortedMap<std::uint32_t, IrFloatBounds>      place_float;
				FlatSortedMap<std::uint32_t, std::uint32_t>      val_place_alias;
				FlatSortedMap<std::uint32_t, std::uint32_t>      val_len_of_val;
				FlatSortedMap<std::uint32_t, std::uint32_t>      val_len_of_place;
				FlatSortedMap<std::uint32_t, std::uint32_t>      place_alias;
				FlatSortedMap<std::uint32_t, std::uint32_t>      place_len_alias;
				FlatSortedMap<std::uint32_t, std::uint32_t>      val_saved_place;
				struct LinearFactMeta
				{
					std::uint64_t var_mask   = 0u;
					std::uint64_t terms_hash = 0u;
					std::uint32_t first_var  = 0u;
					std::uint32_t last_var   = 0u;
					std::uint32_t len        = 0u;
					std::uint32_t sign_flags = 0u;
				};
				std::vector<KernelLinearConstraint>              linear_facts;
				std::vector<LinearFactMeta>                      linear_fact_meta;
				std::uint64_t                                    linear_facts_epoch = 0u;
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>
				                                                 disj_facts;
				std::vector<std::pair<std::uint32_t, bool>>      raw_assumptions;
				bool                                             has_unmodeled_assumption = false;
				struct StateDisj
				{
					FlatSortedMap<std::uint32_t, OptInterval>           place_iv_a;
					FlatSortedMap<std::uint32_t, OptInterval>           place_iv_b;
					std::vector<std::pair<std::uint32_t, KernelInt128>> excl_a;
					std::vector<std::pair<std::uint32_t, KernelInt128>> excl_b;
					std::vector<KernelLinearConstraint>                 lin_a;
					std::vector<KernelLinearConstraint>                 lin_b;
				};
				std::vector<StateDisj>                           state_disjs;
				// Element-fact cache for constant-index loads `(place_id << 32 | idx) -> iv`,
				// invalidated on any write to the region.
				FlatSortedMap<std::uint64_t, OptInterval>        const_elem_iv;
				FlatSortedMap<std::uint32_t, std::uint64_t>      val_elem_key;
				// Exact constant-step congruence tracking `place_id -> (modulus, residue)`
				// (e.g. `i = 0; i += 2` => `i % 2 == 0`).
				FlatSortedMap<std::uint32_t, std::pair<KernelInt128, KernelInt128>> place_mod;
				// Non-place IR atom congruences `atom_id -> (modulus, residue)` from
				// verified `x % d == r` guards (e.g. `source.len % 4 == 0`).
				FlatSortedMap<std::uint32_t, std::pair<KernelInt128, KernelInt128>> atom_mod;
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
				// Guarded callee element postcondition (`result < 0 || seq[usize(result)] == val`),
				// invalidated on any write to `seq`'s region or mutation of `seq_place`/`guard_place`.
				struct GuardedElemEq
				{
					std::uint32_t         guard_val   = ~0u;
					std::uint32_t         guard_place = ~0u;
					VerificationOperation guard_op    = VerificationOperation::Less;
					KernelInt128          guard_rhs   = 0;
					std::uint32_t         seq_place   = ~0u;
					OptInterval           rhs_iv;
					bool operator==(const GuardedElemEq& o) const
					{
						return guard_val == o.guard_val && guard_place == o.guard_place
						    && guard_op == o.guard_op && guard_rhs == o.guard_rhs
						    && seq_place == o.seq_place && rhs_iv.known == o.rhs_iv.known
						    && (!rhs_iv.known || (rhs_iv.lo == o.rhs_iv.lo && rhs_iv.hi == o.rhs_iv.hi));
					}
				};
				std::vector<GuardedElemEq> guarded_elem_eqs;
				// Symbolic pure `SpecCall` tracking (`ValueId -> canonical SpecTerm atom`,
				// and active `SpecTerm` atoms whose argument places remain unmodified).
				FlatSortedMap<std::uint32_t, std::uint32_t>      val_spec_atom;
				std::vector<std::uint32_t>                       spec_atoms;
				// Versioned array state & quantified invariants directly on VerificationIR:
				// - `array_ver[seq_place]` is a collision-free 64-bit tag:
				//     - top bits `00`: concrete store/alloc (`inst_idx + 1`)
				//     - top bits `01`: merge/loop-header (`0x4000000000000000 | (blk << 30) | place`)
				//     - top bits `10`: opaque write/call (`0x8000000000000000 | (inst_idx << 16) | eff`)
				// - `zero_init_vers` records `(seq_place, ver)` for automatic integer/bool/enum
				//   allocations guaranteed zero-initialized by Rhenium.
				// - `elem_writes` records McCarthy read-over-write transitions `old_ver -> new_ver`.
				// - `forall_facts` records assumed `spec.forall` invariants anchored to
				//   `snap_array_ver` and optional bijective affine `place_subst`.
				FlatSortedMap<std::uint32_t, std::uint64_t>          array_ver;
				std::set<std::pair<std::uint32_t, std::uint64_t>>    zero_init_vers;
				struct ElemWrite
				{
					std::uint32_t seq_place = 0;
					std::uint64_t old_ver   = 0;
					std::uint64_t new_ver   = 0;
					LinearForm    idx_lf;
					LinearForm    val_lf;
					bool          operator==(const ElemWrite& o) const
					{
						return seq_place == o.seq_place && old_ver == o.old_ver
						    && new_ver == o.new_ver && idx_lf.valid == o.idx_lf.valid
						    && idx_lf.constant == o.idx_lf.constant
						    && idx_lf.terms == o.idx_lf.terms && val_lf.valid == o.val_lf.valid
						    && val_lf.constant == o.val_lf.constant
						    && val_lf.terms == o.val_lf.terms;
					}
				};
				std::vector<ElemWrite> elem_writes;
				struct IrForallFact
				{
					std::uint32_t                                    forall_inst = 0;
					std::uint32_t                                    var_place   = 0;
					LinearForm                                       lo_lf;
					LinearForm                                       hi_lf;
					bool                                             inclusive = false;
					FlatSortedMap<std::uint32_t, std::uint64_t>   snap_array_ver;
					std::unordered_map<std::uint32_t, LinearForm> place_subst;
					bool operator==(const IrForallFact& o) const
					{
						if (forall_inst != o.forall_inst || var_place != o.var_place
						    || inclusive != o.inclusive || lo_lf.valid != o.lo_lf.valid
						    || lo_lf.constant != o.lo_lf.constant || lo_lf.terms != o.lo_lf.terms
						    || hi_lf.valid != o.hi_lf.valid || hi_lf.constant != o.hi_lf.constant
						    || hi_lf.terms != o.hi_lf.terms || snap_array_ver != o.snap_array_ver
						    || place_subst.size() != o.place_subst.size())
							return false;
						for (const auto& [k, lf]: place_subst)
						{
							auto it = o.place_subst.find(k);
							if (it == o.place_subst.end() || lf.valid != it->second.valid
							    || lf.constant != it->second.constant
							    || lf.terms != it->second.terms)
								return false;
						}
						return true;
					}
				};
				std::vector<IrForallFact> forall_facts;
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

			IrProvenanceAnalyzer(
				const VerificationModule&                module,
				const VerificationFunction&              fn,
				const std::unordered_set<std::uint32_t>& needed_insts
			)
				: m_module(module), m_fn(fn)
			{
				for (const VerificationInstruction& ins: m_fn.instructions)
				{
					// Skip entry-block parameter initialization `Store(param, Parameter(param))`
					// so read-only function parameters are recognized as immutable!
					bool is_param_init = false;
					if (ins.operation == VerificationOperation::Store && ins.block == m_fn.entry
					    && ins.place.IsValid() && ins.operand_count == 1
					    && ins.first_operand < m_fn.operands.size())
					{
						const ValueId sv = m_fn.operands[ins.first_operand];
						if (sv.IsValid() && sv.value < m_fn.values.size())
						{
							const InstructionId sd = m_fn.values[sv.value].definition;
							if (sd.IsValid() && sd.value < m_fn.instructions.size()
							    && m_fn.instructions[sd.value].operation
							           == VerificationOperation::Parameter)
								is_param_init = true;
						}
					}
					if (is_param_init)
						continue;
					if (ins.operation == VerificationOperation::Store && ins.place.IsValid())
						m_mutated_places.insert(ins.place.value);
					for (std::uint32_t k = 0; k < ins.effect_count; ++k)
					{
						const std::uint32_t eidx = ins.first_effect + k;
						if (eidx < m_fn.effects.size()
						    && m_fn.effects[eidx].kind == VerificationEffectKind::WritePlace
						    && m_fn.effects[eidx].place.IsValid())
							m_mutated_places.insert(m_fn.effects[eidx].place.value);
					}
				}
				Build(needed_insts);
			}

			static IrState::LinearFactMeta MakeLinearFactMeta(
				const KernelLinearConstraint& c
			) noexcept
			{
				IrState::LinearFactMeta m;
				const std::size_t       n = c.terms.size();
				m.len                     = static_cast<std::uint32_t>(n);
				if (n == 0u)
					return m;
				m.first_var     = c.terms[0].first;
				m.last_var      = c.terms[n - 1u].first;
				std::uint64_t h = 0x9e3779b97f4a7c15ULL ^ static_cast<std::uint64_t>(n);
				bool          has_p1 = false;
				bool          has_m1 = false;
				for (std::size_t i = 0u; i < n; ++i)
				{
					const std::uint32_t v = c.terms[i].first;
					const KernelInt128  k = c.terms[i].second;
					m.var_mask |= (std::uint64_t{1} << (v & 63u));
					if (k == 1)
						has_p1 = true;
					else if (k == -1)
						has_m1 = true;
					const KernelUInt128 ku  = static_cast<KernelUInt128>(k);
					const std::uint64_t klo = static_cast<std::uint64_t>(ku);
					const std::uint64_t khi = static_cast<std::uint64_t>(ku >> 64u);
					h ^= static_cast<std::uint64_t>(v) * 0xbf58476d1ce4e5b9ULL;
					h  = (h ^ (h >> 30u)) * 0x94d049bb133111ebULL;
					h ^= klo;
					h  = (h ^ (h >> 27u)) * 0x94d049bb133111ebULL;
					h ^= khi;
					h  = (h ^ (h >> 31u)) * 0xbf58476d1ce4e5b9ULL;
				}
				m.terms_hash = h;
				if (n == 2u && has_p1 && has_m1)
					m.sign_flags |= 1u;
				else if (n == 3u && has_p1 && has_m1)
					m.sign_flags |= 2u;
				return m;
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

			OptInterval EvalValIv(ValueId v, const IrState& st, unsigned depth = 0) const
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
				// Skip point intervals (`out.lo == out.hi`): no fact can tighten an exact constant!
				if (depth == 0 && out.known && out.lo < out.hi && !st.linear_facts.empty()
				    && val.definition.IsValid()
				    && val.definition.value < m_fn.instructions.size())
				{
					const VerificationOperation op =
						m_fn.instructions[val.definition.value].operation;
					if (op == VerificationOperation::CheckedAdd
					    || op == VerificationOperation::CheckedSubtract
					    || op == VerificationOperation::CheckedMultiply
					    || op == VerificationOperation::CheckedNegate
					    || op == VerificationOperation::WrappingAdd
					    || op == VerificationOperation::WrappingSubtract
					    || op == VerificationOperation::WrappingMultiply
					    || op == VerificationOperation::WrappingNegate
					    || op == VerificationOperation::Convert
					    || op == VerificationOperation::Load)
					{
						const LinearForm lf = ExtractLinearFormConst(v, st);
						if (lf.valid && !lf.terms.empty() && lf.terms.size() <= 4u)
						{
							// Stack-normalize `lf.terms` (<= 4 terms, zero heap allocation!).
							std::pair<std::uint32_t, KernelInt128> norm_buf[4];
							std::size_t                            norm_len = 0u;
							bool                                   norm_ok  = true;
							for (const auto& [tv, tc]: lf.terms)
							{
								if (tc == 0)
									continue;
								norm_buf[norm_len++] = {tv, tc};
							}
							for (std::size_t i = 1u; i < norm_len; ++i)
							{
								const auto  key = norm_buf[i];
								std::size_t j   = i;
								while (j > 0u && norm_buf[j - 1u].first > key.first)
								{
									norm_buf[j] = norm_buf[j - 1u];
									--j;
								}
								norm_buf[j] = key;
							}
							std::size_t wlen = 0u;
							for (std::size_t i = 0u; i < norm_len;)
							{
								const std::uint32_t key = norm_buf[i].first;
								KernelInt128        sum = norm_buf[i].second;
								++i;
								while (i < norm_len && norm_buf[i].first == key)
								{
									if (!CheckedAdd128(sum, norm_buf[i].second, sum))
									{
										norm_ok = false;
										break;
									}
									++i;
								}
								if (!norm_ok)
									break;
								if (sum != 0)
									norm_buf[wlen++] = {key, sum};
							}
							if (norm_ok && wlen > 0u)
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
								const std::uint32_t v0      = norm_buf[0].first;
								const std::uint32_t v_last  = norm_buf[wlen - 1u].first;
								const KernelInt128  c0      = norm_buf[0].second;
								KernelInt128        neg_c0  = 0;
								const bool          has_neg = CheckedNeg128(c0, neg_c0);
								std::uint64_t       need_mask = 0u;
								for (std::size_t ni = 0u; ni < wlen; ++ni)
									need_mask |= (std::uint64_t{1} << (norm_buf[ni].first & 63u));

								// Single fused pass over `st.linear_facts` for both `sign = +1` and `-1`,
								// pre-filtered in L1 cache via contiguous `linear_fact_meta`.
								const std::size_t                    nf   = st.linear_facts.size();
								const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
								for (std::size_t fi = 0u; fi < nf; ++fi)
								{
									const IrState::LinearFactMeta& fm = meta[fi];
									if (fm.len < wlen || fm.len > 6u || fm.first_var > v0
									    || fm.last_var < v_last
									    || (fm.var_mask & need_mask) != need_mask)
										continue;
									const KernelLinearConstraint& c    = st.linear_facts[fi];
									const std::size_t             clen = c.terms.size();
									// Quick anchor check on `norm_buf[0]` determines `sign` in 1 scan
									// (sorted `c.terms` allows early break once `first > v0`).
									const auto* const ct   = c.terms.data();
									int               sign = 0;
									for (std::size_t ci = 0u; ci < clen; ++ci)
									{
										const std::uint32_t cf = ct[ci].first;
										if (cf >= v0)
										{
											if (cf == v0)
											{
												if (ct[ci].second == c0)
													sign = 1;
												else if (has_neg && ct[ci].second == neg_c0)
													sign = -1;
											}
											break;
										}
									}
									if (sign == 0)
										continue;
									bool shares_all = true;
									for (std::size_t ni = 1u; ni < wlen; ++ni)
									{
										const std::uint32_t vid = norm_buf[ni].first;
										KernelInt128        target_c = norm_buf[ni].second;
										if (sign < 0 && !CheckedNeg128(target_c, target_c))
										{
											shares_all = false;
											break;
										}
										bool found = false;
										for (std::size_t ci = 0u; ci < clen; ++ci)
											if (c.terms[ci].first == vid
											    && c.terms[ci].second == target_c)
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
									for (std::size_t ci = 0u; ci < clen; ++ci)
									{
										const std::uint32_t cv = c.terms[ci].first;
										bool                matched = false;
										for (std::size_t ni = 0u; ni < wlen; ++ni)
											if (norm_buf[ni].first == cv)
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
										const KernelInt128 cc = c.terms[ci].second;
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
										if (CheckedAdd128(rhs_bound, lf.constant, hi) && hi < out.hi)
											out.hi = std::max(out.lo, hi);
									}
									else
									{
										KernelInt128 neg_b = 0;
										KernelInt128 lo    = 0;
										if (CheckedNeg128(rhs_bound, neg_b)
										    && CheckedAdd128(neg_b, lf.constant, lo) && lo > out.lo)
											out.lo = std::min(out.hi, lo);
									}
									if (out.lo == out.hi)
										break;
								}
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
				const KernelLinearConstraint&              raw_target,
				const IrState&                             st,
				FlatSortedMap<std::uint32_t, OptInterval>* iv_cache = nullptr
			) const
			{
				KernelLinearConstraint        owned_target;
				const KernelLinearConstraint* target_ptr = &raw_target;
				if (!IsStrictlySortedNonZero(raw_target.terms))
				{
					owned_target = NormalizeLinearConstraint(raw_target);
					target_ptr   = &owned_target;
				}
				const KernelLinearConstraint& target = *target_ptr;
				if (target.terms.empty())
					return target.rhs >= 0;
				const bool target_sorted = IsStrictlySortedNonZero(target.terms);
				FlatSortedMap<std::uint32_t, OptInterval>  local_iv_cache;
				FlatSortedMap<std::uint32_t, OptInterval>& active_iv_cache =
					iv_cache ? *iv_cache : local_iv_cache;
				auto get_atom_iv_cached = [&](std::uint32_t aid) -> OptInterval
				{
					if (auto it = active_iv_cache.find(aid); it != active_iv_cache.end())
						return it->second;
					const OptInterval iv = EvalAtomIvConst(aid, st);
					active_iv_cache[aid] = iv;
					return iv;
				};
				auto expr_max = [&](const std::pair<std::uint32_t, KernelInt128>* terms,
				                    std::size_t                                   len,
				                    KernelInt128&                                 out_hi) -> bool
				{
					KernelInt128 hi = 0;
					for (std::size_t idx = 0; idx < len; ++idx)
					{
						const std::uint32_t aid = terms[idx].first;
						const KernelInt128  c   = terms[idx].second;
						if (c == 0)
							continue;
						const OptInterval iv = get_atom_iv_cached(aid);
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
					if (expr_max(target.terms.data(), target.terms.size(), direct_hi)
					    && direct_hi <= target.rhs)
						return true;
				}
				const std::size_t                    tlen  = target.terms.size();
				const std::uint32_t                  t0    = target.terms[0].first;
				const std::uint32_t                  tlast = target.terms[tlen - 1u].first;
				std::uint64_t                        tmask = 0u;
				for (std::size_t i = 0u; i < tlen; ++i)
					tmask |= (std::uint64_t{1} << (target.terms[i].first & 63u));
				const std::size_t                    nf   = st.linear_facts.size();
				const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
				// Check single fact implication AND `target = lf + rem` where `lf.rhs + max(rem) <= target.rhs`.
				for (std::size_t fi = 0u; fi < nf; ++fi)
				{
					const IrState::LinearFactMeta& fm = meta[fi];
					if (fm.len == tlen && fm.first_var == t0 && fm.last_var == tlast
					    && fm.var_mask == tmask
					    && LinearConstraintImpliedBySingle(target, st.linear_facts[fi]))
						return true;
					// Residual `rem = target - lf` has `<= 3` terms ONLY if `|tlen - fm.len| <= 3`
					// and (when `tlen + fm.len > 3`) `target` and `lf` share at least one atom.
					if (tlen > fm.len + 3u || fm.len > tlen + 3u)
						continue;
					if (tlen + fm.len > 3u
					    && ((tmask & fm.var_mask) == 0u || fm.first_var > tlast
					        || fm.last_var < t0))
						continue;
					const KernelLinearConstraint& lf = st.linear_facts[fi];
					if (target_sorted && IsStrictlySortedNonZero(lf.terms))
					{
						std::pair<std::uint32_t, KernelInt128> rem_buf[4];
						std::size_t                            rem_len  = 0;
						std::size_t                            ti       = 0;
						std::size_t                            li       = 0;
						bool                                   ok_r     = true;
						bool                                   too_many = false;
						bool                                   fallback = false;
						while (ti < target.terms.size() || li < lf.terms.size())
						{
							if (li == lf.terms.size()
							    || (ti < target.terms.size()
							        && target.terms[ti].first < lf.terms[li].first))
							{
								if (rem_len >= 3)
								{
									too_many = true;
									break;
								}
								rem_buf[rem_len++] = target.terms[ti++];
							}
							else if (ti == target.terms.size()
							         || lf.terms[li].first < target.terms[ti].first)
							{
								KernelInt128 nc = 0;
								if (!CheckedNeg128(lf.terms[li].second, nc))
								{
									ok_r = false;
									break;
								}
								if (rem_len >= 3)
								{
									too_many = true;
									break;
								}
								rem_buf[rem_len++] = {lf.terms[li].first, nc};
								++li;
							}
							else
							{
								KernelInt128 nc = 0;
								if (!CheckedNeg128(lf.terms[li].second, nc))
								{
									ok_r = false;
									break;
								}
								KernelInt128 sum = 0;
								if (!CheckedAdd128(target.terms[ti].second, nc, sum))
								{
									fallback = true;
									break;
								}
								if (sum != 0)
								{
									if (rem_len >= 3)
									{
										too_many = true;
										break;
									}
									rem_buf[rem_len++] = {target.terms[ti].first, sum};
								}
								++ti;
								++li;
							}
						}
						if (!fallback)
						{
							if (ok_r && !too_many)
							{
								KernelInt128 rhi   = 0;
								KernelInt128 total = 0;
								if (expr_max(rem_buf, rem_len, rhi)
								    && CheckedAdd128(lf.rhs, rhi, total) && total <= target.rhs)
									return true;
							}
							continue;
						}
					}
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
						if (expr_max(rem.terms.data(), rem.terms.size(), rhi)
						    && CheckedAdd128(lf.rhs, rhi, total) && total <= target.rhs)
							return true;
					}
				}
				// Check 2-fact sum `lf1 + lf2` (e.g. `i <= j` + `j < len` => `i < len`,
				// `off + cnt <= len` + `i < cnt` => `off + i < len`).
				if (target.terms.size() <= 3)
				{
					const std::size_t lim = std::min<std::size_t>(nf, 64u);
					for (std::size_t a = 0; a < lim; ++a)
					{
						const IrState::LinearFactMeta& m1 = meta[a];
						if (m1.len < 2u || m1.len > 3u || (m1.var_mask & tmask) == 0u
						    || m1.first_var > tlast || m1.last_var < t0)
							continue;
						const auto& f1 = st.linear_facts[a];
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
						const bool f1_sorted = target_sorted && IsStrictlySortedNonZero(f1.terms);
						std::pair<std::uint32_t, KernelInt128> need_cancel[3];
						std::size_t                            need_len    = 0;
						std::uint64_t                          need_mask   = 0u;
						bool                                   f1_possible = true;
						if (f1_sorted)
						{
							for (const auto& [fv, fc]: f1.terms)
							{
								bool in_target = false;
								for (const auto& [tv, _tc]: target.terms)
									if (tv == fv)
									{
										in_target = true;
										break;
									}
								if (!in_target)
								{
									KernelInt128 neg_fc = 0;
									if (!CheckedNeg128(fc, neg_fc))
									{
										f1_possible = false;
										break;
									}
									need_cancel[need_len++] = {fv, neg_fc};
									need_mask |= (std::uint64_t{1} << (fv & 63u));
								}
							}
						}
						if (!f1_possible)
							continue;
						for (std::size_t b = 0; b < lim; ++b)
						{
							if (b == a)
								continue;
							const IrState::LinearFactMeta& m2 = meta[b];
							if (m2.len < 2u || m2.len > 3u)
								continue;
							if (f1_sorted && (m2.var_mask & need_mask) != need_mask)
								continue;
							const auto& f2 = st.linear_facts[b];
							KernelInt128 srhs = 0;
							if (!CheckedAdd128(f1.rhs, f2.rhs, srhs))
								continue;
							if (f1_sorted && IsStrictlySortedNonZero(f2.terms))
							{
								bool cancels_all = true;
								for (std::size_t k = 0; k < need_len; ++k)
								{
									bool found = false;
									for (const auto& [fv2, fc2]: f2.terms)
										if (fv2 == need_cancel[k].first
										    && fc2 == need_cancel[k].second)
										{
											found = true;
											break;
										}
									if (!found)
									{
										cancels_all = false;
										break;
									}
								}
								if (!cancels_all)
									continue;
								std::pair<std::uint32_t, KernelInt128> sum_buf[4];
								std::size_t                            sum_len = 0;
								std::size_t                            i1      = 0;
								std::size_t                            i2      = 0;
								bool                                   ok_s    = true;
								while (i1 < f1.terms.size() || i2 < f2.terms.size())
								{
									if (i2 == f2.terms.size()
									    || (i1 < f1.terms.size()
									        && f1.terms[i1].first < f2.terms[i2].first))
									{
										if (sum_len >= target.terms.size())
										{
											ok_s = false;
											break;
										}
										sum_buf[sum_len++] = f1.terms[i1++];
									}
									else if (i1 == f1.terms.size()
									         || f2.terms[i2].first < f1.terms[i1].first)
									{
										if (sum_len >= target.terms.size())
										{
											ok_s = false;
											break;
										}
										sum_buf[sum_len++] = f2.terms[i2++];
									}
									else
									{
										KernelInt128 csum = 0;
										if (!CheckedAdd128(
												f1.terms[i1].second, f2.terms[i2].second, csum))
										{
											ok_s = false;
											break;
										}
										if (csum != 0)
										{
											if (sum_len >= target.terms.size())
											{
												ok_s = false;
												break;
											}
											sum_buf[sum_len++] = {f1.terms[i1].first, csum};
										}
										++i1;
										++i2;
									}
								}
								if (ok_s
								    && LinearConstraintImpliedBySingleTerms(
										target, sum_buf, sum_len, srhs))
									return true;
								continue;
							}
							KernelLinearConstraint sum;
							sum.rhs   = srhs;
							sum.terms = f1.terms;
							sum.terms.insert(sum.terms.end(), f2.terms.begin(), f2.terms.end());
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
						edges.reserve(nf);
						for (std::size_t fi = 0u; fi < nf; ++fi)
						{
							const std::uint32_t sf = meta[fi].sign_flags;
							if ((sf & 3u) == 0u)
								continue;
							const auto& f = st.linear_facts[fi];
							if ((sf & 1u) != 0u)
							{
								if (f.terms[0].second == 1 && f.terms[1].second == -1)
									edges.push_back(DiffEdge{f.terms[0].first, f.terms[1].first, f.rhs});
								else if (f.terms[0].second == -1 && f.terms[1].second == 1)
									edges.push_back(DiffEdge{f.terms[1].first, f.terms[0].first, f.rhs});
							}
							else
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
										get_atom_iv_cached(f.terms[drop].first);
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
						auto run_bellman_ford = [&]() -> bool
						{
							if (edges.empty())
								return false;
							FlatSortedMap<std::uint32_t, KernelInt128> dist;
							dist.reserve(16u);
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
										updated   = true;
										if (e.v == *dst_a && cand <= target.rhs)
											return true;
									}
								}
								if (!updated)
									break;
							}
							return false;
						};
						// Fast path: check direct 2-term/projected edges before O(|tri|^2)
						// 3-term + 3-term cancellation!
						if (run_bellman_ford())
							return true;
						// Also add 2-term difference edges produced by exact 3-term + 3-term
						// cancellation (e.g. `(v1 - end + pos <= 0) + (end - pos - chunk <= 0)`
						// => `v1 - chunk <= 0`).
						const std::size_t edges_before_tri = edges.size();
						{
							struct TriRef
							{
								const KernelLinearConstraint* f        = nullptr;
								std::uint64_t                 pos_mask = 0u;
								std::uint64_t                 neg_mask = 0u;
							};
							std::vector<TriRef> tri;
							tri.reserve(24u);
							for (std::size_t fi = 0u; fi < nf && tri.size() < 48u; ++fi)
							{
								if (meta[fi].len == 3u)
								{
									const auto& f = st.linear_facts[fi];
									TriRef tr{&f, 0u, 0u};
									for (const auto& [v, cc]: f.terms)
									{
										if (cc > 0)
											tr.pos_mask |= (std::uint64_t{1} << (v & 63u));
										else if (cc < 0)
											tr.neg_mask |= (std::uint64_t{1} << (v & 63u));
									}
									tri.push_back(tr);
								}
							}
							for (std::size_t i = 0; i < tri.size(); ++i)
								for (std::size_t j = i + 1; j < tri.size(); ++j)
								{
									if (((tri[i].pos_mask & tri[j].neg_mask)
									     | (tri[i].neg_mask & tri[j].pos_mask))
									    == 0u)
										continue;
									KernelInt128 srhs = 0;
									if (!CheckedAdd128(tri[i].f->rhs, tri[j].f->rhs, srhs))
										continue;
									if (IsStrictlySortedNonZero(tri[i].f->terms)
									    && IsStrictlySortedNonZero(tri[j].f->terms))
									{
										std::pair<std::uint32_t, KernelInt128> sum_buf[3];
										std::size_t                            sum_len = 0;
										std::size_t                            i1      = 0;
										std::size_t                            i2      = 0;
										bool                                   ok_s    = true;
										const auto&                            t1 = tri[i].f->terms;
										const auto&                            t2 = tri[j].f->terms;
										while (i1 < t1.size() || i2 < t2.size())
										{
											if (i2 == t2.size()
											    || (i1 < t1.size() && t1[i1].first < t2[i2].first))
											{
												if (sum_len >= 2)
												{
													ok_s = false;
													break;
												}
												sum_buf[sum_len++] = t1[i1++];
											}
											else if (i1 == t1.size()
											         || t2[i2].first < t1[i1].first)
											{
												if (sum_len >= 2)
												{
													ok_s = false;
													break;
												}
												sum_buf[sum_len++] = t2[i2++];
											}
											else
											{
												KernelInt128 csum = 0;
												if (!CheckedAdd128(
														t1[i1].second, t2[i2].second, csum))
												{
													ok_s = false;
													break;
												}
												if (csum != 0)
												{
													if (sum_len >= 2)
													{
														ok_s = false;
														break;
													}
													sum_buf[sum_len++] = {t1[i1].first, csum};
												}
												++i1;
												++i2;
											}
										}
										if (ok_s && sum_len == 2)
										{
											if (sum_buf[0].second == 1 && sum_buf[1].second == -1)
												edges.push_back(
													DiffEdge{sum_buf[0].first, sum_buf[1].first, srhs});
											else if (sum_buf[0].second == -1
											         && sum_buf[1].second == 1)
												edges.push_back(
													DiffEdge{sum_buf[1].first, sum_buf[0].first, srhs});
										}
										continue;
									}
									KernelLinearConstraint sum;
									sum.rhs   = srhs;
									sum.terms = tri[i].f->terms;
									sum.terms.insert(
										sum.terms.end(),
										tri[j].f->terms.begin(),
										tri[j].f->terms.end());
									sum = NormalizeLinearConstraint(sum);
									if (sum.terms.size() == 2)
									{
										if (sum.terms[0].second == 1 && sum.terms[1].second == -1)
											edges.push_back(
												DiffEdge{sum.terms[0].first, sum.terms[1].first, sum.rhs});
										else if (sum.terms[0].second == -1 && sum.terms[1].second == 1)
											edges.push_back(
												DiffEdge{sum.terms[1].first, sum.terms[0].first, sum.rhs});
									}
								}
						}
						if (edges.size() > edges_before_tri && run_bellman_ford())
							return true;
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
				if ((def.operation == VerificationOperation::FloatingEqual
				     || def.operation == VerificationOperation::FloatingNotEqual
				     || def.operation == VerificationOperation::FloatingLess
				     || def.operation == VerificationOperation::FloatingLessEqual
				     || def.operation == VerificationOperation::FloatingGreater
				     || def.operation == VerificationOperation::FloatingGreaterEqual)
				    && def.operand_count == 2 && def.first_operand + 1 < m_fn.operands.size())
				{
					const IrFloatBounds lf = EvalFloat(m_fn.operands[def.first_operand], st);
					const IrFloatBounds rf = EvalFloat(m_fn.operands[def.first_operand + 1], st);
					if (lf.finite && lf.has_lo && lf.has_hi && rf.finite && rf.has_lo
					    && rf.has_hi)
					{
						switch (def.operation)
						{
							case VerificationOperation::FloatingEqual:
								if (lf.lo == lf.hi && rf.lo == rf.hi && lf.lo == rf.lo)
									return true;
								if (lf.hi < rf.lo || rf.hi < lf.lo)
									return false;
								break;
							case VerificationOperation::FloatingNotEqual:
								if (lf.hi < rf.lo || rf.hi < lf.lo)
									return true;
								if (lf.lo == lf.hi && rf.lo == rf.hi && lf.lo == rf.lo)
									return false;
								break;
							case VerificationOperation::FloatingLess:
								if (lf.hi < rf.lo)
									return true;
								if (lf.lo >= rf.hi)
									return false;
								break;
							case VerificationOperation::FloatingLessEqual:
								if (lf.hi <= rf.lo)
									return true;
								if (lf.lo > rf.hi)
									return false;
								break;
							case VerificationOperation::FloatingGreater:
								if (lf.lo > rf.hi)
									return true;
								if (lf.hi <= rf.lo)
									return false;
								break;
							case VerificationOperation::FloatingGreaterEqual:
								if (lf.lo >= rf.hi)
									return true;
								if (lf.hi < rf.lo)
									return false;
								break;
							default: break;
						}
					}
				}
				{
					bool    bc      = false;
					ValueId lhs_v   = ValueId::Invalid();
					ValueId rhs_v   = ValueId::Invalid();
					BlockId rhs_blk = BlockId::Invalid();
					if (TryMatchShortCircuitPhi(m_fn, def, bc, lhs_v, rhs_v, &rhs_blk))
					{
						const auto lb = EvalBool(lhs_v, st, depth + 1);
						if (!bc)
						{
							if (lb && !*lb)
								return false;
							if (lb && *lb && BlockHasNoWrites(m_fn, rhs_blk))
							{
								IrState rhs_st = st;
								for (InstructionId ri = m_fn.blocks[rhs_blk.value].first_instruction;
								     ri.IsValid() && ri.value < m_fn.instructions.size();
								     ri = m_fn.instructions[ri.value].next)
								{
									const auto& rinst = m_fn.instructions[ri.value];
									if (rinst.operation == VerificationOperation::Load
									    && rinst.result.IsValid() && rinst.place.IsValid()
									    && rhs_st.val_place_alias.count(rinst.result.value) == 0)
									{
										rhs_st.val_place_alias[rinst.result.value] =
											rinst.place.value;
										const OptInterval piv = EvalPlaceIv(rinst.place, st);
										if (piv.known)
											rhs_st.val_iv[rinst.result.value] = piv;
										if (auto fit = st.place_float.find(rinst.place.value);
										    fit != st.place_float.end())
											rhs_st.val_float[rinst.result.value] = fit->second;
									}
								}
								return EvalBool(rhs_v, rhs_st, depth + 1);
							}
						}
						else
						{
							if (lb && *lb)
								return true;
							if (lb && !*lb && BlockHasNoWrites(m_fn, rhs_blk))
							{
								IrState rhs_st = st;
								for (InstructionId ri = m_fn.blocks[rhs_blk.value].first_instruction;
								     ri.IsValid() && ri.value < m_fn.instructions.size();
								     ri = m_fn.instructions[ri.value].next)
								{
									const auto& rinst = m_fn.instructions[ri.value];
									if (rinst.operation == VerificationOperation::Load
									    && rinst.result.IsValid() && rinst.place.IsValid()
									    && rhs_st.val_place_alias.count(rinst.result.value) == 0)
									{
										rhs_st.val_place_alias[rinst.result.value] =
											rinst.place.value;
										const OptInterval piv = EvalPlaceIv(rinst.place, st);
										if (piv.known)
											rhs_st.val_iv[rinst.result.value] = piv;
										if (auto fit = st.place_float.find(rinst.place.value);
										    fit != st.place_float.end())
											rhs_st.val_float[rinst.result.value] = fit->second;
									}
								}
								return EvalBool(rhs_v, rhs_st, depth + 1);
							}
						}
					}
				}
				return std::nullopt;
			}

			IrFloatBounds EvalCalleeFloat(
				const VerificationFunction&                       callee,
				ValueId                                           v,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				const IrState&                                    caller_st,
				unsigned                                          depth = 0
			) const
			{
				if (depth > 24 || !v.IsValid() || v.value >= callee.values.size())
					return {};
				const InstructionId did = callee.values[v.value].definition;
				if (!did.IsValid() || did.value >= callee.instructions.size())
					return {};
				const VerificationInstruction& def = callee.instructions[did.value];
				if (def.operation == VerificationOperation::FloatConstant)
				{
					const std::uint32_t bw =
						(def.type.IsValid() && def.type.value < m_module.types.size()
						 && m_module.types[def.type.value].bit_width > 0)
							? m_module.types[def.type.value].bit_width
							: 64u;
					double d = 0.0;
					if (ParseKernelFloatLiteral(KernelModuleString(m_module, def.member), bw, d)
					    && std::isfinite(d))
						return IrFloatBounds{true, true, true, d, d};
					return {};
				}
				if ((def.operation == VerificationOperation::Parameter
				     || def.operation == VerificationOperation::Load)
				    && def.place.IsValid())
				{
					if (auto it = param_map.find(def.place.value); it != param_map.end())
						return EvalFloat(it->second, caller_st);
					const PlaceId cp = ResolveCalleePlaceInCaller(callee, def.place, param_map);
					if (cp.IsValid())
					{
						if (auto fit = caller_st.place_float.find(cp.value);
						    fit != caller_st.place_float.end())
							return fit->second;
					}
				}
				if (def.operation == VerificationOperation::FloatingNegate
				    && def.operand_count == 1 && def.first_operand < callee.operands.size())
				{
					const IrFloatBounds a = EvalCalleeFloat(
						callee, callee.operands[def.first_operand], param_map, caller_st,
						depth + 1);
					if (a.finite && a.has_lo && a.has_hi)
						return IrFloatBounds{true, true, true, -a.hi, -a.lo};
				}
				return {};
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
				{
					bool    bc    = false;
					ValueId lhs_v = ValueId::Invalid();
					ValueId rhs_v = ValueId::Invalid();
					if (TryMatchShortCircuitPhi(callee, def, bc, lhs_v, rhs_v))
					{
						const auto lb = EvalCalleeBool(callee, lhs_v, param_map, caller_st, depth + 1);
						if (!bc)
						{
							if (lb && !*lb)
								return false;
							if (lb && *lb)
								return EvalCalleeBool(callee, rhs_v, param_map, caller_st, depth + 1);
						}
						else
						{
							if (lb && *lb)
								return true;
							if (lb && !*lb)
								return EvalCalleeBool(callee, rhs_v, param_map, caller_st, depth + 1);
						}
					}
				}
				if (def.operation == VerificationOperation::FloatingIsFinite
				    && def.operand_count == 1)
				{
					const IrFloatBounds fb =
						EvalCalleeFloat(callee, cop(0), param_map, caller_st);
					if (fb.finite)
						return true;
				}
				if ((def.operation == VerificationOperation::FloatingEqual
				     || def.operation == VerificationOperation::FloatingNotEqual
				     || def.operation == VerificationOperation::FloatingLess
				     || def.operation == VerificationOperation::FloatingLessEqual
				     || def.operation == VerificationOperation::FloatingGreater
				     || def.operation == VerificationOperation::FloatingGreaterEqual)
				    && def.operand_count == 2)
				{
					const IrFloatBounds lf =
						EvalCalleeFloat(callee, cop(0), param_map, caller_st);
					const IrFloatBounds rf =
						EvalCalleeFloat(callee, cop(1), param_map, caller_st);
					if (lf.finite && lf.has_lo && lf.has_hi && rf.finite && rf.has_lo
					    && rf.has_hi)
					{
						switch (def.operation)
						{
							case VerificationOperation::FloatingEqual:
								if (lf.lo == lf.hi && rf.lo == rf.hi && lf.lo == rf.lo)
									return true;
								if (lf.hi < rf.lo || rf.hi < lf.lo)
									return false;
								break;
							case VerificationOperation::FloatingNotEqual:
								if (lf.hi < rf.lo || rf.hi < lf.lo)
									return true;
								if (lf.lo == lf.hi && rf.lo == rf.hi && lf.lo == rf.lo)
									return false;
								break;
							case VerificationOperation::FloatingLess:
								if (lf.hi < rf.lo)
									return true;
								if (lf.lo >= rf.hi)
									return false;
								break;
							case VerificationOperation::FloatingLessEqual:
								if (lf.hi <= rf.lo)
									return true;
								if (lf.lo > rf.hi)
									return false;
								break;
							case VerificationOperation::FloatingGreater:
								if (lf.lo > rf.hi)
									return true;
								if (lf.hi <= rf.lo)
									return false;
								break;
							case VerificationOperation::FloatingGreaterEqual:
								if (lf.lo >= rf.hi)
									return true;
								if (lf.hi < rf.lo)
									return false;
								break;
							default: break;
						}
					}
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
					// Sound pure-expression structural congruence reflexivity (`X == X`, `X <= X`,
					// `X >= X`) for nonlinear callee requires clauses (e.g. `usize(height) * stride
					// <= pixels.len` when caller passes `pixels[0..raw_size]` with
					// `raw_size = usize(height) * stride`). Every operand is verified linearly
					// equal in `caller_st`, so mutations invalidate stale aliases automatically.
					if (def.operation == VerificationOperation::Equal
					    || def.operation == VerificationOperation::LessEqual
					    || def.operation == VerificationOperation::GreaterEqual)
					{
						auto linear_forms_equal = [&](const LinearForm& a,
						                              const LinearForm& b) -> bool
						{
							if (!a.valid || !b.valid)
								return false;
							KernelLinearConstraint c1;
							KernelLinearConstraint c2;
							return MakeDiffLe(a, b, 0, c1) && MakeDiffLe(b, a, 0, c2)
							    && IsLinearConEntailedByIr(c1, caller_st)
							    && IsLinearConEntailedByIr(c2, caller_st);
						};
						auto resolve_caller_len_val = [&](ValueId seq) -> ValueId
						{
							if (!seq.IsValid() || seq.value >= m_fn.values.size())
								return ValueId::Invalid();
							const InstructionId sd = m_fn.values[seq.value].definition;
							if (!sd.IsValid() || sd.value >= m_fn.instructions.size())
								return ValueId::Invalid();
							const VerificationInstruction& si = m_fn.instructions[sd.value];
							if (si.operation == VerificationOperation::SubSlice
							    && si.operand_count >= 3
							    && si.first_operand + 2 < m_fn.operands.size())
							{
								const ValueId start_v = m_fn.operands[si.first_operand + 1];
								const ValueId end_v   = m_fn.operands[si.first_operand + 2];
								const OptInterval siv = EvalValIv(start_v, caller_st);
								if (siv.known && siv.lo == 0 && siv.hi == 0)
									return end_v;
							}
							return ValueId::Invalid();
						};
						auto unwrap_caller_val = [&](const auto& self, ValueId v,
						                             unsigned d) -> ValueId
						{
							if (d > 8 || !v.IsValid() || v.value >= m_fn.values.size())
								return v;
							const InstructionId vd = m_fn.values[v.value].definition;
							if (!vd.IsValid() || vd.value >= m_fn.instructions.size())
								return v;
							const VerificationInstruction& vi = m_fn.instructions[vd.value];
							const bool is_nonbool_convert =
								vi.operation == VerificationOperation::Convert && !vi.in_wrapping
								&& vi.type.IsValid() && vi.type.value < m_module.types.size()
								&& m_module.types[vi.type.value].kind != VerificationTypeKind::Bool
								&& vi.operand_count >= 1 && vi.first_operand < m_fn.operands.size()
								&& m_fn.operands[vi.first_operand].IsValid()
								&& m_fn.operands[vi.first_operand].value < m_fn.values.size()
								&& m_fn.values[m_fn.operands[vi.first_operand].value].type.IsValid()
								&& m_fn.values[m_fn.operands[vi.first_operand].value].type.value
								       < m_module.types.size()
								&& m_module
								       .types[m_fn.values[m_fn.operands[vi.first_operand].value]
								                  .type.value]
								       .kind
								       != VerificationTypeKind::Bool;
							if (is_nonbool_convert
							    || vi.operation == VerificationOperation::Declassify)
							{
								if (vi.operand_count >= 1
								    && vi.first_operand < m_fn.operands.size())
									return self(self, m_fn.operands[vi.first_operand], d + 1);
							}
							if ((vi.operation == VerificationOperation::Load
							     || vi.operation == VerificationOperation::Parameter)
							    && vi.place.IsValid())
							{
								const auto ait = caller_st.val_place_alias.find(v.value);
								if (ait != caller_st.val_place_alias.end())
								{
									const std::uint32_t cp =
										CanonicalPlace(ait->second, caller_st);
									for (const auto& [cand_v, cand_p]: caller_st.val_place_alias)
									{
										if (CanonicalPlace(cand_p, caller_st) != cp
										    || cand_v >= m_fn.values.size())
											continue;
										const InstructionId cd = m_fn.values[cand_v].definition;
										if (!cd.IsValid() || cd.value >= m_fn.instructions.size())
											continue;
										const auto cop_kind = m_fn.instructions[cd.value].operation;
										if (cop_kind == VerificationOperation::CheckedMultiply
										    || cop_kind == VerificationOperation::Divide
										    || cop_kind == VerificationOperation::Remainder
										    || cop_kind == VerificationOperation::BitAnd
										    || cop_kind == VerificationOperation::BitOr
										    || cop_kind == VerificationOperation::BitXor)
											return ValueId::FromIndex(cand_v);
									}
								}
							}
							return v;
						};
						auto callee_to_caller_expr = [&](ValueId cv, ValueId& out_cv,
						                                 bool& is_caller_val) -> bool
						{
							out_cv        = cv;
							is_caller_val = false;
							if (!cv.IsValid() || cv.value >= callee.values.size())
								return false;
							const InstructionId cd = callee.values[cv.value].definition;
							if (!cd.IsValid() || cd.value >= callee.instructions.size())
								return false;
							const VerificationInstruction& ci = callee.instructions[cd.value];
							if (ci.operation == VerificationOperation::Length
							    && ci.operand_count >= 1
							    && ci.first_operand < callee.operands.size())
							{
								const ValueId cseq = callee.operands[ci.first_operand];
								if (cseq.IsValid() && cseq.value < callee.values.size())
								{
									const InstructionId sd = callee.values[cseq.value].definition;
									if (sd.IsValid() && sd.value < callee.instructions.size())
									{
										const VerificationInstruction& si =
											callee.instructions[sd.value];
										if ((si.operation == VerificationOperation::Load
										     || si.operation == VerificationOperation::Parameter)
										    && si.place.IsValid())
										{
											if (auto pit = param_map.find(si.place.value);
											    pit != param_map.end())
											{
												const ValueId len_v =
													resolve_caller_len_val(pit->second);
												if (len_v.IsValid())
												{
													out_cv        = len_v;
													is_caller_val = true;
													return true;
												}
											}
										}
									}
								}
							}
							return true;
						};
						auto callee_matches_caller = [&](const auto& self, ValueId cv,
						                                 ValueId caller_v, unsigned d) -> bool
						{
							if (d > 8 || !cv.IsValid() || !caller_v.IsValid()
							    || cv.value >= callee.values.size()
							    || caller_v.value >= m_fn.values.size())
								return false;
							const LinearForm clf = ExtractCalleeLinearForm(
								callee, cv, param_map, caller_st, false);
							const LinearForm vlf = ExtractLinearFormConst(caller_v, caller_st);
							if (clf.valid && vlf.valid && linear_forms_equal(clf, vlf))
								return true;
							const InstructionId cd = callee.values[cv.value].definition;
							if (!cd.IsValid() || cd.value >= callee.instructions.size())
								return false;
							const VerificationInstruction& ci = callee.instructions[cd.value];
							const bool is_callee_nonbool_convert =
								ci.operation == VerificationOperation::Convert && !ci.in_wrapping
								&& ci.type.IsValid() && ci.type.value < m_module.types.size()
								&& m_module.types[ci.type.value].kind != VerificationTypeKind::Bool
								&& ci.operand_count >= 1
								&& ci.first_operand < callee.operands.size()
								&& callee.operands[ci.first_operand].IsValid()
								&& callee.operands[ci.first_operand].value < callee.values.size()
								&& callee.values[callee.operands[ci.first_operand].value]
								       .type.IsValid()
								&& callee.values[callee.operands[ci.first_operand].value].type.value
								       < m_module.types.size()
								&& m_module
								       .types[callee.values[callee.operands[ci.first_operand].value]
								                  .type.value]
								       .kind
								       != VerificationTypeKind::Bool;
							if (is_callee_nonbool_convert
							    || ci.operation == VerificationOperation::Declassify)
							{
								if (ci.operand_count >= 1
								    && ci.first_operand < callee.operands.size())
									return self(
										self, callee.operands[ci.first_operand], caller_v, d + 1);
							}
							const ValueId u_caller =
								unwrap_caller_val(unwrap_caller_val, caller_v, 0);
							if (!u_caller.IsValid() || u_caller.value >= m_fn.values.size())
								return false;
							const InstructionId ud = m_fn.values[u_caller.value].definition;
							if (!ud.IsValid() || ud.value >= m_fn.instructions.size())
								return false;
							const VerificationInstruction& ui = m_fn.instructions[ud.value];
							if (ci.operation == ui.operation && ci.operand_count == 2
							    && ui.operand_count == 2
							    && ci.first_operand + 1 < callee.operands.size()
							    && ui.first_operand + 1 < m_fn.operands.size()
							    && (ci.operation == VerificationOperation::CheckedMultiply
							        || ci.operation == VerificationOperation::Divide
							        || ci.operation == VerificationOperation::Remainder
							        || ci.operation == VerificationOperation::BitAnd
							        || ci.operation == VerificationOperation::BitOr
							        || ci.operation == VerificationOperation::BitXor))
							{
								const ValueId ca0 = callee.operands[ci.first_operand];
								const ValueId ca1 = callee.operands[ci.first_operand + 1];
								const ValueId ua0 = m_fn.operands[ui.first_operand];
								const ValueId ua1 = m_fn.operands[ui.first_operand + 1];
								if (self(self, ca0, ua0, d + 1) && self(self, ca1, ua1, d + 1))
									return true;
								const bool comm =
									(ci.operation == VerificationOperation::CheckedMultiply
									 || ci.operation == VerificationOperation::BitAnd
									 || ci.operation == VerificationOperation::BitOr
									 || ci.operation == VerificationOperation::BitXor);
								if (comm && self(self, ca0, ua1, d + 1)
								    && self(self, ca1, ua0, d + 1))
									return true;
							}
							return false;
						};
						ValueId lhs_v = ValueId::Invalid();
						ValueId rhs_v = ValueId::Invalid();
						bool    lhs_c = false;
						bool    rhs_c = false;
						callee_to_caller_expr(cop(0), lhs_v, lhs_c);
						callee_to_caller_expr(cop(1), rhs_v, rhs_c);
						if (!lhs_c && rhs_c && callee_matches_caller(callee_matches_caller, lhs_v, rhs_v, 0))
							return true;
						if (lhs_c && !rhs_c && callee_matches_caller(callee_matches_caller, rhs_v, lhs_v, 0))
							return true;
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
							if (dst_t.kind == VerificationTypeKind::Enum)
							{
								for (const VerificationEnum& e: m_module.enums)
									if (e.type == inst.type
									    && e.first_case <= m_module.enum_case_values.size()
									    && e.case_count
									           <= m_module.enum_case_values.size() - e.first_case)
									{
										std::string match_err;
										if (KernelEnumValueMatchesCases(
												iv.lo,
												dst_t.bit_width,
												dst_t.is_signed,
												inst.in_wrapping,
												m_module.enum_case_values.data() + e.first_case,
												e.case_count,
												match_err
											))
											return true;
									}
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

			// Sound non-wrapping check: when a wrapping integer operation's operand intervals
			// provably keep the mathematical result within its declared type domain, the
			// operation cannot wrap and is mathematically identical to exact arithmetic.
			bool WrappingInstIsExact(
				const VerificationInstruction& def,
				const IrState&                 st,
				unsigned                       depth = 0
			) const
			{
				if (depth > 8)
					return false;
				const OptInterval decl = KernelDeclaredInterval(m_module, def.type);
				if (!decl.known)
					return false;
				auto dop = [&](std::uint32_t i) -> ValueId
				{
					return (i < def.operand_count && def.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[def.first_operand + i]
					         : ValueId::Invalid();
				};
				if (def.operation == VerificationOperation::Convert)
				{
					if (def.type.IsValid() && def.type.value < m_module.types.size()
					    && m_module.types[def.type.value].kind == VerificationTypeKind::Bool)
						return false;
					const OptInterval a = EvalValIv(dop(0), st, depth + 1);
					return a.known && a.lo >= decl.lo && a.hi <= decl.hi;
				}
				if (def.operation == VerificationOperation::WrappingNegate)
				{
					const OptInterval a = EvalValIv(dop(0), st, depth + 1);
					KernelInt128      lo = 0, hi = 0;
					return a.known && CheckedNeg128(a.hi, lo) && CheckedNeg128(a.lo, hi)
					    && lo >= decl.lo && hi <= decl.hi;
				}
				if (def.operation == VerificationOperation::WrappingAdd)
				{
					const OptInterval a = EvalValIv(dop(0), st, depth + 1);
					const OptInterval b = EvalValIv(dop(1), st, depth + 1);
					KernelInt128      lo = 0, hi = 0;
					return a.known && b.known && CheckedAdd128(a.lo, b.lo, lo)
					    && CheckedAdd128(a.hi, b.hi, hi) && lo >= decl.lo && hi <= decl.hi;
				}
				if (def.operation == VerificationOperation::WrappingSubtract)
				{
					const OptInterval a = EvalValIv(dop(0), st, depth + 1);
					const OptInterval b = EvalValIv(dop(1), st, depth + 1);
					KernelInt128      lo = 0, hi = 0;
					return a.known && b.known && CheckedSub128(a.lo, b.hi, lo)
					    && CheckedSub128(a.hi, b.lo, hi) && lo >= decl.lo && hi <= decl.hi;
				}
				if (def.operation == VerificationOperation::WrappingMultiply)
				{
					const OptInterval a = EvalValIv(dop(0), st, depth + 1);
					const OptInterval b = EvalValIv(dop(1), st, depth + 1);
					if (!a.known || !b.known)
						return false;
					const KernelInt128 av[2] = {a.lo, a.hi};
					const KernelInt128 bv[2] = {b.lo, b.hi};
					for (int i = 0; i < 2; ++i)
						for (int j = 0; j < 2; ++j)
						{
							KernelInt128 p = 0;
							if (!CheckedMul128(av[i], bv[j], p) || p < decl.lo || p > decl.hi)
								return false;
						}
					return true;
				}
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
						if (def.type.IsValid() && def.type.value < m_module.types.size()
						    && m_module.types[def.type.value].kind != VerificationTypeKind::Bool
						    && (!def.in_wrapping || WrappingInstIsExact(def, st)))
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
					case VerificationOperation::WrappingNegate:
						{
							if (def.operation == VerificationOperation::WrappingNegate
							    && !WrappingInstIsExact(def, st))
								return false;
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
					case VerificationOperation::WrappingAdd:
					case VerificationOperation::WrappingSubtract:
						{
							const bool is_wrap =
								def.operation == VerificationOperation::WrappingAdd
								|| def.operation == VerificationOperation::WrappingSubtract;
							if (is_wrap && !WrappingInstIsExact(def, st))
								return false;
							LinearForm a;
							LinearForm b;
							if (!MapValueToSmtLinearForm(
									dop(0), st, atom_to_smt_var, a, false, depth + 1)
							    || !MapValueToSmtLinearForm(
									dop(1), st, atom_to_smt_var, b, false, depth + 1))
								return false;
							const bool is_sub =
								def.operation == VerificationOperation::CheckedSubtract
								|| def.operation == VerificationOperation::WrappingSubtract;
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
					case VerificationOperation::WrappingMultiply:
						{
							if (def.operation == VerificationOperation::WrappingMultiply
							    && !WrappingInstIsExact(def, st))
								return false;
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
					case VerificationOperation::Phi:
						if (def.phi_input_count == 2
						    && def.first_phi_input + 1 < m_fn.phi_inputs.size())
						{
							// Value-selecting 2-arm ITE `Phi`: if its controlling branch condition
							// is provably true or provably false in `st`, map to that branch's value!
							const auto& in0 = m_fn.phi_inputs[def.first_phi_input];
							const auto& in1 = m_fn.phi_inputs[def.first_phi_input + 1];
							auto find_bp = [&](BlockId b, BlockId& out_from,
							                   VerificationEdgeKind& out_kind) -> bool
							{
								for (const VerificationEdge& e: m_fn.edges)
									if (e.to == b
									    && (e.kind == VerificationEdgeKind::True
									        || e.kind == VerificationEdgeKind::False))
									{
										out_from = e.from;
										out_kind = e.kind;
										return true;
									}
								return false;
							};
							BlockId              f0, f1;
							VerificationEdgeKind k0 = VerificationEdgeKind::Normal;
							VerificationEdgeKind k1 = VerificationEdgeKind::Normal;
							if (find_bp(in0.predecessor, f0, k0)
							    && find_bp(in1.predecessor, f1, k1) && f0 == f1 && k0 != k1
							    && f0.IsValid() && f0.value < m_fn.blocks.size())
							{
								const ValueId bcond = m_fn.blocks[f0.value].terminator.value;
								const ValueId vt =
									(k0 == VerificationEdgeKind::True) ? in0.value : in1.value;
								const ValueId vf =
									(k0 == VerificationEdgeKind::True) ? in1.value : in0.value;
								auto bv = EvalBool(bcond, st);
								if (!bv && bcond.IsValid() && bcond.value < m_fn.values.size())
								{
									const InstructionId bd = m_fn.values[bcond.value].definition;
									if (bd.IsValid() && bd.value < m_fn.instructions.size())
									{
										const auto& bi = m_fn.instructions[bd.value];
										if (bi.operand_count == 2
										    && bi.first_operand + 1 < m_fn.operands.size())
										{
											const LinearForm gl = ExtractLinearFormConst(
												m_fn.operands[bi.first_operand], st);
											const LinearForm gr = ExtractLinearFormConst(
												m_fn.operands[bi.first_operand + 1], st);
											if (gl.valid && gr.valid)
											{
												KernelLinearConstraint ct, cf;
												bool                   ok = false;
												switch (bi.operation)
												{
													case VerificationOperation::Less:
														ok = MakeDiffLe(gl, gr, -1, ct)
														  && MakeDiffLe(gr, gl, 0, cf);
														break;
													case VerificationOperation::LessEqual:
														ok = MakeDiffLe(gl, gr, 0, ct)
														  && MakeDiffLe(gr, gl, -1, cf);
														break;
													case VerificationOperation::Greater:
														ok = MakeDiffLe(gr, gl, -1, ct)
														  && MakeDiffLe(gl, gr, 0, cf);
														break;
													case VerificationOperation::GreaterEqual:
														ok = MakeDiffLe(gr, gl, 0, ct)
														  && MakeDiffLe(gl, gr, -1, cf);
														break;
													default: break;
												}
												if (ok)
												{
													if (AtomLinearEntailed(st, ct))
														bv = true;
													else if (AtomLinearEntailed(st, cf))
														bv = false;
												}
											}
										}
									}
								}
								if (bv)
									return MapValueToSmtLinearForm(
										*bv ? vt : vf, st, atom_to_smt_var, out, false, depth + 1);
							}
						}
						return false;
					case VerificationOperation::SpecCall:
						{
							if (auto sit = st.val_spec_atom.find(v.value);
							    sit != st.val_spec_atom.end())
							{
								if (auto mit = atom_to_smt_var.find(sit->second);
								    mit != atom_to_smt_var.end())
								{
									out.valid = true;
									out.terms = {{mit->second, 1}};
									return true;
								}
							}
							if (auto sid = ReconstructImmutableSpecTerm(v, st, false))
							{
								if (auto mit = atom_to_smt_var.find(*sid);
								    mit != atom_to_smt_var.end())
								{
									out.valid = true;
									out.terms = {{mit->second, 1}};
									return true;
								}
							}
							return false;
						}
					default: return false;
				}
			}

			bool VerifyForallFarkasTree(
				const VerificationInstruction& /*inst*/,
				const VerificationInstruction& f_inst,
				std::uint32_t                  f_inst_idx,
				const ProofWitness&            w,
				const IrState&                 st_in,
				std::string&                   err
			) const
			{
				if (f_inst.operand_count != 2 || f_inst.first_operand + 1 >= m_fn.operands.size()
				    || !f_inst.place.IsValid() || !f_inst.sub_block.IsValid())
				{
					err = "Farkas witness Forall instruction is malformed";
					return false;
				}
				const std::uint32_t var_place = f_inst.place.value;
				IrState             st_work   = st_in;
				const LinearForm    lo_lf     = NormalizeLinearForm(
                    const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
                        m_fn.operands[f_inst.first_operand], st_work, true));
				const LinearForm hi_lf = NormalizeLinearForm(
					const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
						m_fn.operands[f_inst.first_operand + 1], st_work, true));
				if (!lo_lf.valid || !hi_lf.valid)
				{
					err = "Farkas witness Forall bounds are not linear IR forms";
					return false;
				}
				const bool          inclusive = (f_inst.immediate != 0);
				const std::uint32_t sk_aid =
					InternAtom(AtomKey{KernelIrVarKind::Place, var_place});
				LinearForm sk_lf;
				sk_lf.valid = true;
				sk_lf.terms = {{sk_aid, 1}};

				// Fresh Skolem variable `var_place` within `[lo_lf, hi_lf]` (or `[lo_lf, hi_lf)`).
				st_work.place_iv.erase(var_place);
				if (var_place < m_fn.places.size())
				{
					const OptInterval dom =
						KernelDeclaredInterval(m_module, m_fn.places[var_place].type);
					if (dom.known)
						st_work.place_iv[var_place] = dom;
				}
				KernelLinearConstraint r_lo, r_hi;
				if (!MakeDiffLe(lo_lf, sk_lf, 0, r_lo)
				    || !MakeDiffLe(sk_lf, hi_lf, inclusive ? 0 : -1, r_hi))
				{
					err = "Farkas witness Forall range constraint overflow";
					return false;
				}
				AddLinearFact(st_work, r_lo);
				AddLinearFact(st_work, r_hi);
				PropagateLinearBounds(st_work);
				if (st_work.contradictory || AtomLinearEntailed(st_work, KernelLinearConstraint{{}, -1}))
					return true;

				// Pre-derive sound 2-fact Chvátal-Gomory unary cuts into `st_work`
				// (e.g. `sel <= k` + `sel + k <= n` => `2*sel <= n <= u32.max` => `sel <= 2^31-1`)
				// so Bellman-Ford discharges `c <= col <= sel <= 2^31-1` in O(N) time!
				{
					std::vector<KernelLinearConstraint> cg_new;
					const std::size_t nf = st_work.linear_facts.size();
					for (std::size_t i = 0; i < nf && cg_new.size() < 16; ++i)
					{
						const auto& a = st_work.linear_facts[i];
						if (a.terms.size() > 3)
							continue;
						for (std::size_t j = i + 1; j < nf && cg_new.size() < 16; ++j)
						{
							const auto& b = st_work.linear_facts[j];
							if (b.terms.size() > 3)
								continue;
							bool opposite = false;
							for (const auto& [u, cu]: a.terms)
								for (const auto& [v, cv]: b.terms)
									if (u == v && cu == -cv && (cu == 1 || cu == -1))
										opposite = true;
							if (!opposite)
								continue;
							KernelInt128 nr = 0;
							if (!CheckedAdd128(a.rhs, b.rhs, nr))
								continue;
							KernelLinearConstraint sum = a;
							sum.rhs                    = nr;
							sum.terms.insert(sum.terms.end(), b.terms.begin(), b.terms.end());
							sum = NormalizeLinearConstraint(sum);
							if (sum.terms.size() == 2)
							{
								for (int idx_x = 0; idx_x < 2; ++idx_x)
								{
									const auto [ax, cx] = sum.terms[idx_x];
									const auto [ay, cy] = sum.terms[1 - idx_x];
									if ((cx == 2 || cx == -2) && (cy == 1 || cy == -1))
									{
										const OptInterval yiv = EvalAtomIv(ay, st_work);
										if (!yiv.known)
											continue;
										const KernelInt128 y_lo = (cy > 0) ? yiv.lo : -yiv.hi;
										KernelInt128       rhs2 = 0;
										if (!CheckedSub128(sum.rhs, y_lo, rhs2))
											continue;
										const KernelInt128 q =
											(rhs2 >= 0) ? (rhs2 / 2) : -((-rhs2 + 1) / 2);
										cg_new.push_back(
											KernelLinearConstraint{{{ax, cx / 2}}, q});
									}
								}
							}
							else if (sum.terms.size() == 1
							         && (sum.terms[0].second >= 2 || sum.terms[0].second <= -2))
							{
								const KernelInt128 c = sum.terms[0].second;
								const KernelInt128 d = c > 0 ? c : -c;
								const KernelInt128 q =
									(sum.rhs >= 0) ? (sum.rhs / d) : -((-sum.rhs + d - 1) / d);
								cg_new.push_back(
									KernelLinearConstraint{{{sum.terms[0].first, c / d}}, q});
							}
						}
					}
					for (const auto& c: cg_new)
						AddLinearFact(st_work, c);
					if (!cg_new.empty())
						PropagateLinearBounds(st_work);
				}

				// Evaluate the goal `Forall` body at Skolem `var_place`.
				const ForallBodyPred goal =
					EvalForallBodyToAtoms(f_inst_idx, sk_lf, st_work.array_ver, {}, st_work);
				if (!goal.valid)
				{
					err = "Farkas witness Forall body could not be grounded in VerificationIR";
					return false;
				}

				std::vector<std::uint32_t> pool_elem;
				std::vector<std::uint32_t> pool_spec;
				std::vector<std::uint32_t> pool_ite;
				auto add_pool = [&](std::uint32_t aid)
				{
					if (IsElemAtom(aid))
					{
						if (std::find(pool_elem.begin(), pool_elem.end(), aid) == pool_elem.end())
							pool_elem.push_back(aid);
					}
					else if (IsSpecAtom(aid))
					{
						if (std::find(pool_spec.begin(), pool_spec.end(), aid) == pool_spec.end())
							pool_spec.push_back(aid);
					}
					else if (IsIteAtom(aid))
					{
						if (std::find(pool_ite.begin(), pool_ite.end(), aid) == pool_ite.end())
							pool_ite.push_back(aid);
					}
				};
				auto add_lf_atoms = [&](const LinearForm& lf)
				{
					for (const auto& [aid, c]: lf.terms)
						if (c != 0)
							add_pool(aid);
				};
				for (std::uint32_t a: goal.elem_atoms)
					add_pool(a);
				for (std::uint32_t a: goal.spec_atoms)
					add_pool(a);
				for (std::uint32_t a: goal.ite_atoms)
					add_pool(a);
				for (std::uint32_t a: st_work.spec_atoms)
					add_pool(a);

				// Collect IR-grounded 2-way disjunctions `D_atom` and guarded equalities `eq_rules`.
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>
				                           D_atom;
				std::vector<EqImpliesRule> eq_rules;
				for (const auto& d: st_work.disj_facts)
					D_atom.push_back(d);

				// Helper: evaluate exact constant of a LinearForm under `st_work`.
				auto eval_lf_exact = [&](const LinearForm& lf) -> std::optional<KernelInt128>
				{
					if (!lf.valid)
						return std::nullopt;
					KernelInt128 acc = lf.constant;
					for (const auto& [aid, c]: lf.terms)
					{
						const OptInterval iv = EvalAtomIv(aid, st_work);
						if (!iv.known || iv.lo != iv.hi)
							return std::nullopt;
						KernelInt128 p = 0;
						if (!CheckedMul128(c, iv.lo, p) || !CheckedAdd128(acc, p, acc))
							return std::nullopt;
					}
					return acc;
				};
				auto pred_to_cons = [&](const ForallBodyPred& p,
				                        std::vector<KernelLinearConstraint>& out) -> bool
				{
					KernelLinearConstraint c1, c2;
					if (p.op == VerificationOperation::Equal)
					{
						if (!MakeDiffLe(p.lhs, p.rhs, 0, c1) || !MakeDiffLe(p.rhs, p.lhs, 0, c2))
							return false;
						out = {NormalizeLinearConstraint(c1), NormalizeLinearConstraint(c2)};
						return true;
					}
					if (p.op == VerificationOperation::LessEqual && MakeDiffLe(p.lhs, p.rhs, 0, c1))
					{
						out = {NormalizeLinearConstraint(c1)};
						return true;
					}
					if (p.op == VerificationOperation::Less && MakeDiffLe(p.lhs, p.rhs, -1, c1))
					{
						out = {NormalizeLinearConstraint(c1)};
						return true;
					}
					if (p.op == VerificationOperation::GreaterEqual
					    && MakeDiffLe(p.rhs, p.lhs, 0, c1))
					{
						out = {NormalizeLinearConstraint(c1)};
						return true;
					}
					if (p.op == VerificationOperation::Greater && MakeDiffLe(p.rhs, p.lhs, -1, c1))
					{
						out = {NormalizeLinearConstraint(c1)};
						return true;
					}
					return false;
				};

				// 1) Instantiate every active `IrForallFact` in `st_work.forall_facts` at `sk_lf`.
				std::optional<AtomEntailmentCtx> work_entail_ctx;
				std::uint64_t                    work_entail_epoch = ~0ULL;
				const auto ff_snap = st_work.forall_facts;
				for (const auto& ff: ff_snap)
				{
					work_entail_ctx.reset();
					ForallBodyPred fb = EvalForallBodyToAtoms(
						ff.forall_inst, sk_lf, ff.snap_array_ver, ff.place_subst, st_work);
					if (!fb.valid)
						continue;
					for (std::uint32_t a: fb.elem_atoms)
						add_pool(a);
					for (std::uint32_t a: fb.spec_atoms)
						add_pool(a);
					for (std::uint32_t a: fb.ite_atoms)
						add_pool(a);

					KernelLinearConstraint c_lo, c_hi;
					if (!MakeDiffLe(ff.lo_lf, sk_lf, 0, c_lo)
					    || !MakeDiffLe(sk_lf, ff.hi_lf, ff.inclusive ? 0 : -1, c_hi))
						continue;
					const bool known_lo = AtomLinearEntailedCached(
						st_work, c_lo, work_entail_ctx, work_entail_epoch);
					const bool known_hi = AtomLinearEntailedCached(
						st_work, c_hi, work_entail_ctx, work_entail_epoch);

					// Check array-version compatibility across EVERY array element access in `fb`!
					// If `fb` touches multiple array accesses, every referenced array must still
					// be at its exact snapshot version; for a single access `a[sk_lf]`, allow
					// McCarthy read-over-write bridging across `ew` only when `ek.idx_lf == sk_lf`.
					bool          ver_always = true;
					bool          ver_under  = false;
					std::uint32_t old_eaid   = ~0u;
					std::uint32_t cur_eaid   = ~0u;
					if (fb.elem_atoms.size() > 1)
					{
						for (std::uint32_t eaid: fb.elem_atoms)
						{
							if (!IsElemAtom(eaid))
							{
								ver_always = false;
								break;
							}
							const ElemTermKey& ek =
								m_elem_terms[m_atoms[eaid].id - kElemAtomTag];
							const auto fvit = ff.snap_array_ver.find(ek.seq_place);
							const auto cvit = st_work.array_ver.find(ek.seq_place);
							const std::uint64_t fver =
								fvit != ff.snap_array_ver.end() ? fvit->second : 0ULL;
							const std::uint64_t cver =
								cvit != st_work.array_ver.end() ? cvit->second : 0ULL;
							if (fver != cver)
							{
								ver_always = false;
								break;
							}
						}
					}
					else if (fb.elem_atoms.size() == 1 && IsElemAtom(fb.elem_atoms[0]))
					{
						const ElemTermKey ek =
							m_elem_terms[m_atoms[fb.elem_atoms[0]].id - kElemAtomTag];
						const auto fvit = ff.snap_array_ver.find(ek.seq_place);
						const auto cvit = st_work.array_ver.find(ek.seq_place);
						const std::uint64_t fver =
							fvit != ff.snap_array_ver.end() ? fvit->second : 0ULL;
						const std::uint64_t cver =
							cvit != st_work.array_ver.end() ? cvit->second : 0ULL;
						if (fver != cver)
						{
							ver_always = false;
							if (LinearFormEqual(ek.idx_lf, sk_lf))
							{
								old_eaid = InternElemTerm(ek.seq_place, fver, sk_lf);
								cur_eaid = InternElemTerm(ek.seq_place, cver, sk_lf);
								add_pool(cur_eaid);
								for (const auto& ew: st_work.elem_writes)
								{
									if (ew.seq_place != ek.seq_place || ew.old_ver != fver
									    || ew.new_ver != cver)
										continue;
									KernelLinearConstraint lt_w, gt_w;
									if ((MakeDiffLe(sk_lf, ew.idx_lf, -1, lt_w)
									     && AtomLinearEntailedCached(
												st_work, lt_w, work_entail_ctx, work_entail_epoch))
									    || (MakeDiffLe(ew.idx_lf, sk_lf, -1, gt_w)
									        && AtomLinearEntailedCached(
												   st_work, gt_w, work_entail_ctx,
												   work_entail_epoch)))
									{
										AddLinearFact(
											st_work,
											KernelLinearConstraint{
												{{cur_eaid, 1}, {old_eaid, -1}}, 0});
										AddLinearFact(
											st_work,
											KernelLinearConstraint{
												{{old_eaid, 1}, {cur_eaid, -1}}, 0});
										ver_always = true;
										break;
									}
									// Under `ff`'s range guard (`ff.lo <= sk <= ff.hi`), does
									// `sk != ew.idx_lf` hold?
									KernelLinearConstraint above_w, below_w;
									if ((MakeDiffLe(ew.idx_lf, ff.lo_lf, -1, above_w)
									     && AtomLinearEntailedCached(
												st_work, above_w, work_entail_ctx,
												work_entail_epoch))
									    || (MakeDiffLe(
												ff.hi_lf, ew.idx_lf, ff.inclusive ? -1 : 0, below_w)
									        && AtomLinearEntailedCached(
												   st_work, below_w, work_entail_ctx,
												   work_entail_epoch)))
									{
										ver_under = true;
										break;
									}
								}
							}
						}
					}
					if (!ver_always && !ver_under)
						continue;
					// If `ver_under` (not `ver_always`), rewrite `old_eaid -> cur_eaid` in `fb`
					// because `old_eaid == cur_eaid` holds whenever `ff`'s guard holds!
					auto subst_atom_lf = [&](LinearForm& lf, std::uint32_t from_a, std::uint32_t to_a)
					{
						for (auto& [aid, c]: lf.terms)
							if (aid == from_a)
								aid = to_a;
						lf = NormalizeLinearForm(lf);
					};
					if (ver_under && !ver_always && old_eaid != ~0u && cur_eaid != ~0u)
					{
						subst_atom_lf(fb.lhs, old_eaid, cur_eaid);
						subst_atom_lf(fb.rhs, old_eaid, cur_eaid);
					}
					std::vector<KernelLinearConstraint> fb_cons;
					if (!pred_to_cons(fb, fb_cons))
						continue;
					if (known_lo && known_hi && ver_always)
					{
						for (const auto& fc: fb_cons)
							AddLinearFact(st_work, fc);
					}
					else if (known_hi && !known_lo)
					{
						KernelLinearConstraint neg_lo;
						if (NegateLinearCon(c_lo, neg_lo))
							D_atom.push_back({{neg_lo}, fb_cons});
					}
					else if (known_lo && !known_hi)
					{
						KernelLinearConstraint neg_hi;
						if (NegateLinearCon(c_hi, neg_hi))
							D_atom.push_back({{neg_hi}, fb_cons});
					}
					// Exact singleton range `ff.lo == ff.hi == const k` (inclusive):
					// ONLY when `fbk.lhs` is literally `1 * Elem(seq, fver, k) + 0` (the sole
					// array access at exact index `k`!) and `fbk.rhs` evaluates to constant `rhs_c`,
					// emit `(sk == k) => (Elem(seq, cur_ver, sk) == rhs_c)`!
					if (ff.inclusive && fb.seq_place != ~0u && fb.elem_atoms.size() == 1
					    && fb.op == VerificationOperation::Equal)
					{
						const auto klo = eval_lf_exact(ff.lo_lf);
						const auto khi = eval_lf_exact(ff.hi_lf);
						if (klo && khi && *klo == *khi)
						{
							LinearForm klf;
							klf.valid    = true;
							klf.constant = *klo;
							IrState        kst = st_work;
							ForallBodyPred fbk = EvalForallBodyToAtoms(
								ff.forall_inst, klf, ff.snap_array_ver, ff.place_subst, kst);
							const auto fvit_k = ff.snap_array_ver.find(fb.seq_place);
							const std::uint64_t fver_k =
								fvit_k != ff.snap_array_ver.end() ? fvit_k->second : 0ULL;
							const std::uint32_t expected_lhs_eaid =
								InternElemTerm(fb.seq_place, fver_k, klf);
							const bool lhs_is_exact_elem_k =
								fbk.valid && fbk.op == VerificationOperation::Equal
								&& fbk.elem_atoms.size() == 1
								&& fbk.lhs.valid && fbk.lhs.constant == 0
								&& fbk.lhs.terms.size() == 1
								&& fbk.lhs.terms[0].first == expected_lhs_eaid
								&& fbk.lhs.terms[0].second == 1;
							bool rhs_has_elem = false;
							for (const auto& [aid, c]: fbk.rhs.terms)
								if (c != 0 && IsElemAtom(aid))
									rhs_has_elem = true;
							if (lhs_is_exact_elem_k && !rhs_has_elem)
							{
								for (std::uint32_t sa: fbk.spec_atoms)
									UnfoldSpecTerm(sa, kst, 0);
								// Check if `fbk.rhs` evaluates to an exact constant (e.g. 1)!
								std::optional<KernelInt128> rhs_c;
								if (fbk.rhs.terms.empty())
									rhs_c = fbk.rhs.constant;
								else if (fbk.rhs.terms.size() == 1 && fbk.rhs.terms[0].second == 1)
								{
									const OptInterval riv = EvalAtomIv(fbk.rhs.terms[0].first, kst);
									if (riv.known && riv.lo == riv.hi)
									{
										KernelInt128 sum = 0;
										if (CheckedAdd128(riv.lo, fbk.rhs.constant, sum))
											rhs_c = sum;
									}
									else
									{
										// Also check guarded base cases of `fbk.rhs`'s SpecTerm!
										std::vector<EqImpliesRule> sub_rules;
										CollectGuardedSpecBaseCases(
											fbk.rhs.terms[0].first, kst, sub_rules);
										for (const auto& sr: sub_rules)
										{
											bool g_holds = false;
											for (const auto& [ga, gb]: sr.guards)
											{
												KernelLinearConstraint g1, g2;
												if (MakeDiffLe(ga, gb, 0, g1)
												    && MakeDiffLe(gb, ga, 0, g2)
												    && AtomLinearEntailed(kst, g1)
												    && AtomLinearEntailed(kst, g2))
												{
													g_holds = true;
													break;
												}
											}
											if (g_holds)
											{
												for (const auto& sc: sr.conseq)
													AddLinearFact(kst, sc);
												const OptInterval riv2 =
													EvalAtomIv(fbk.rhs.terms[0].first, kst);
												if (riv2.known && riv2.lo == riv2.hi)
												{
													KernelInt128 sum = 0;
													if (CheckedAdd128(
															riv2.lo, fbk.rhs.constant, sum))
														rhs_c = sum;
												}
											}
										}
									}
								}
								if (rhs_c)
								{
									const auto cvit = st_work.array_ver.find(fb.seq_place);
									const std::uint64_t cver =
										cvit != st_work.array_ver.end() ? cvit->second : 0ULL;
									const std::uint32_t e_cur =
										InternElemTerm(fb.seq_place, cver, sk_lf);
									add_pool(e_cur);
									LinearForm elf, clf;
									elf.valid    = true;
									elf.terms    = {{e_cur, 1}};
									clf.valid    = true;
									clf.constant = *rhs_c;
									KernelLinearConstraint e1, e2;
									if (MakeDiffLe(elf, clf, 0, e1) && MakeDiffLe(clf, elf, 0, e2))
									{
										EqImpliesRule er;
										er.guards = {{sk_lf, klf}};
										er.conseq = {
											NormalizeLinearConstraint(e1),
											NormalizeLinearConstraint(e2)};
										eq_rules.push_back(std::move(er));
									}
								}
							}
						}
					}
				}

				// 2) McCarthy `ElemWrite` + `zero_init_vers` rules on current array versions.
				std::set<std::tuple<std::uint32_t, std::uint64_t, std::uint64_t>> emitted_zinit;
				for (const auto& ew: st_work.elem_writes)
				{
					const auto cvit = st_work.array_ver.find(ew.seq_place);
					const std::uint64_t cver =
						cvit != st_work.array_ver.end() ? cvit->second : 0ULL;
					if (ew.new_ver != cver)
						continue;
					const std::uint32_t e_cur = InternElemTerm(ew.seq_place, cver, sk_lf);
					add_pool(e_cur);
					add_lf_atoms(ew.val_lf);
					LinearForm elf;
					elf.valid = true;
					elf.terms = {{e_cur, 1}};
					KernelLinearConstraint e1, e2;
					if (MakeDiffLe(elf, ew.val_lf, 0, e1) && MakeDiffLe(ew.val_lf, elf, 0, e2))
					{
						EqImpliesRule er;
						er.guards = {{sk_lf, ew.idx_lf}};
						er.conseq = {NormalizeLinearConstraint(e1), NormalizeLinearConstraint(e2)};
						eq_rules.push_back(std::move(er));
					}
					if (st_work.zero_init_vers.count({ew.seq_place, ew.old_ver}) != 0
					    && emitted_zinit.insert({ew.seq_place, ew.old_ver, ew.new_ver}).second)
					{
						LinearForm zero_lf;
						zero_lf.valid = true;
						KernelLinearConstraint z1, z2, ge_idx, le_idx;
						if (MakeDiffLe(elf, zero_lf, 0, z1) && MakeDiffLe(zero_lf, elf, 0, z2))
						{
							if (MakeDiffLe(ew.idx_lf, sk_lf, 0, ge_idx)
							    && AtomLinearEntailedCached(
									   st_work, ge_idx, work_entail_ctx, work_entail_epoch)
							    && MakeDiffLe(sk_lf, ew.idx_lf, 0, le_idx))
								D_atom.push_back(
									{{NormalizeLinearConstraint(le_idx)},
									 {NormalizeLinearConstraint(z1),
									  NormalizeLinearConstraint(z2)}});
							else if (MakeDiffLe(sk_lf, ew.idx_lf, 0, le_idx)
							         && AtomLinearEntailedCached(
											st_work, le_idx, work_entail_ctx, work_entail_epoch)
							         && MakeDiffLe(ew.idx_lf, sk_lf, 0, ge_idx))
								D_atom.push_back(
									{{NormalizeLinearConstraint(ge_idx)},
									 {NormalizeLinearConstraint(z1),
									  NormalizeLinearConstraint(z2)}});
						}
					}
				}

				// 3) Guarded base-case rules & conditional UF congruence on active SpecTerms.
				for (std::uint32_t sa: pool_spec)
					CollectGuardedSpecBaseCases(sa, st_work, eq_rules);
				for (std::size_t i = 0; i < pool_spec.size(); ++i)
				{
					const SpecTermKey& k1 = m_spec_terms[m_atoms[pool_spec[i]].id];
					for (std::size_t j = i + 1; j < pool_spec.size(); ++j)
					{
						const SpecTermKey& k2 = m_spec_terms[m_atoms[pool_spec[j]].id];
						if (k1.callee_fn != k2.callee_fn || k1.args.size() != k2.args.size())
							continue;
						int diff_idx = -1;
						int diff_cnt = 0;
						for (std::size_t a = 0; a < k1.args.size(); ++a)
						{
							KernelLinearConstraint c1, c2;
							if (!MakeDiffLe(k1.args[a], k2.args[a], 0, c1)
							    || !MakeDiffLe(k2.args[a], k1.args[a], 0, c2)
							    || !AtomLinearEntailedCached(
									   st_work, c1, work_entail_ctx, work_entail_epoch)
							    || !AtomLinearEntailedCached(
									   st_work, c2, work_entail_ctx, work_entail_epoch))
							{
								diff_idx = static_cast<int>(a);
								++diff_cnt;
							}
						}
						if (diff_cnt == 1)
						{
							EqImpliesRule er;
							er.guards = {{k1.args[diff_idx], k2.args[diff_idx]}};
							er.conseq = {
								NormalizeLinearConstraint(
									KernelLinearConstraint{{{pool_spec[i], 1}, {pool_spec[j], -1}}, 0}),
								NormalizeLinearConstraint(
									KernelLinearConstraint{{{pool_spec[j], 1}, {pool_spec[i], -1}}, 0})};
							eq_rules.push_back(std::move(er));
						}
					}
				}

				// 4) Defining disjunctions of all active `IteTerm` atoms.
				for (std::uint32_t iaid: pool_ite)
				{
					const IteTermKey&      ik = m_ite_terms[m_atoms[iaid].id - kIteAtomTag];
					KernelLinearConstraint ng;
					if (!NegateLinearCon(ik.guard_le, ng))
						continue;
					LinearForm ilf;
					ilf.valid = true;
					ilf.terms = {{iaid, 1}};
					KernelLinearConstraint t1, t2, e1, e2;
					if (MakeDiffLe(ilf, ik.then_lf, 0, t1) && MakeDiffLe(ik.then_lf, ilf, 0, t2)
					    && MakeDiffLe(ilf, ik.else_lf, 0, e1)
					    && MakeDiffLe(ik.else_lf, ilf, 0, e2))
						D_atom.push_back(
							{{ik.guard_le, NormalizeLinearConstraint(t1),
							  NormalizeLinearConstraint(t2)},
							 {ng, NormalizeLinearConstraint(e1), NormalizeLinearConstraint(e2)}});
				}

				// 5) Negated `Forall` goal!
				if (goal.op == VerificationOperation::Equal)
				{
					KernelLinearConstraint lt_g, gt_g;
					if (MakeDiffLe(goal.lhs, goal.rhs, -1, lt_g)
					    && MakeDiffLe(goal.rhs, goal.lhs, -1, gt_g))
						D_atom.push_back(
							{{NormalizeLinearConstraint(lt_g)},
							 {NormalizeLinearConstraint(gt_g)}});
				}
				else
				{
					KernelLinearConstraint ng;
					if (goal.op == VerificationOperation::LessEqual
					    && MakeDiffLe(goal.rhs, goal.lhs, -1, ng))
						AddLinearFact(st_work, ng);
					else if (goal.op == VerificationOperation::Less
					         && MakeDiffLe(goal.rhs, goal.lhs, 0, ng))
						AddLinearFact(st_work, ng);
					else if (goal.op == VerificationOperation::GreaterEqual
					         && MakeDiffLe(goal.lhs, goal.rhs, -1, ng))
						AddLinearFact(st_work, ng);
					else if (goal.op == VerificationOperation::Greater
					         && MakeDiffLe(goal.lhs, goal.rhs, 0, ng))
						AddLinearFact(st_work, ng);
				}

				// Collect `used_base` and `used_disj` reachable from `w.farkas.root`.
				std::unordered_set<std::uint32_t> used_base;
				std::unordered_set<std::uint32_t> used_disj;
				{
					std::vector<std::uint32_t> stack{w.farkas.root};
					std::unordered_set<std::uint32_t> visited;
					while (!stack.empty())
					{
						const std::uint32_t nid = stack.back();
						stack.pop_back();
						if (!visited.insert(nid).second || nid >= w.farkas.nodes.size())
							continue;
						const KernelProofNode& n = w.farkas.nodes[nid];
						if (n.kind == KernelProofNode::Kind::FarkasLeaf)
						{
							for (const auto& [cid, m]: n.farkas.multipliers)
								if (m > 0 && cid < w.farkas.base_constraints.size())
									used_base.insert(cid);
						}
						else if (n.kind == KernelProofNode::Kind::SmallDomainCheck)
						{
							for (std::uint32_t cid = 0; cid < w.farkas.base_constraints.size();
							     ++cid)
								used_base.insert(cid);
						}
						else if (n.kind == KernelProofNode::Kind::DisjunctionSplit)
						{
							used_disj.insert(n.disjunction_index);
							stack.push_back(n.left_child);
							stack.push_back(n.right_child);
						}
						else if (n.kind == KernelProofNode::Kind::IntBoundSplit)
						{
							stack.push_back(n.left_child);
							stack.push_back(n.right_child);
						}
					}
				}

				// 6) Build fixed SMT var -> IR atom map for all non-Aux bindings in `w.ir_bindings`.
				std::unordered_map<std::uint32_t, std::uint32_t> fixed_sigma;
				std::unordered_set<std::uint32_t>                ir_bound_vars;
				std::unordered_set<std::uint32_t>                aux_bound_vars;
				auto reconstruct_subblock_spec = [&](ValueId sv) -> std::optional<std::uint32_t>
				{
					if (!sv.IsValid() || sv.value >= m_fn.values.size())
						return std::nullopt;
					const InstructionId sd = m_fn.values[sv.value].definition;
					if (!sd.IsValid() || sd.value >= m_fn.instructions.size())
						return std::nullopt;
					const auto& si = m_fn.instructions[sd.value];
					if (si.operation != VerificationOperation::SpecCall || !si.callee.IsValid()
					    || si.callee.value >= m_module.functions.size())
						return std::nullopt;
					auto eval_sa = [&](const auto& self, ValueId av, unsigned d) -> LinearForm
					{
						LinearForm out;
						if (d > 8 || !av.IsValid() || av.value >= m_fn.values.size())
							return out;
						const InstructionId ad = m_fn.values[av.value].definition;
						if (!ad.IsValid() || ad.value >= m_fn.instructions.size())
							return out;
						const auto& ai = m_fn.instructions[ad.value];
						auto aop = [&](std::uint32_t k) -> ValueId
						{
							return (k < ai.operand_count && ai.first_operand + k < m_fn.operands.size())
							         ? m_fn.operands[ai.first_operand + k]
							         : ValueId::Invalid();
						};
						switch (ai.operation)
						{
							case VerificationOperation::IntegerConstant:
								out.valid    = true;
								out.constant = ai.immediate_negative
								                 ? -static_cast<KernelInt128>(ai.immediate)
								                 : static_cast<KernelInt128>(ai.immediate);
								return out;
							case VerificationOperation::Declassify:
								return self(self, aop(0), d + 1);
							case VerificationOperation::Convert:
								if (!ai.in_wrapping && ai.type.IsValid()
								    && ai.type.value < m_module.types.size()
								    && m_module.types[ai.type.value].kind
								           != VerificationTypeKind::Bool)
									return self(self, aop(0), d + 1);
								return out;
							case VerificationOperation::Load:
							case VerificationOperation::Parameter:
								if (ai.place.IsValid())
								{
									const std::uint32_t p =
										(ai.place.value == var_place)
											? var_place
											: CanonicalPlace(ai.place.value, st_work);
									out.valid = true;
									out.terms = {
										{InternAtom(AtomKey{KernelIrVarKind::Place, p}), 1}};
									return out;
								}
								return out;
							case VerificationOperation::CheckedAdd:
							case VerificationOperation::CheckedSubtract:
								{
									LinearForm a = self(self, aop(0), d + 1);
									LinearForm b = self(self, aop(1), d + 1);
									const bool is_sub =
										ai.operation == VerificationOperation::CheckedSubtract;
									KernelInt128 cs = 0;
									if (a.valid && b.valid
									    && (is_sub ? CheckedSub128(a.constant, b.constant, cs)
									               : CheckedAdd128(a.constant, b.constant, cs)))
									{
										a.constant = cs;
										for (const auto& [aid, c]: b.terms)
										{
											KernelInt128 sc = c;
											if (is_sub && !CheckedNeg128(c, sc))
												return LinearForm{};
											a.terms.emplace_back(aid, sc);
										}
										return NormalizeLinearForm(a);
									}
									return out;
								}
							default: return out;
						}
					};
					std::vector<LinearForm> sargs;
					for (std::uint32_t k = 0; k < si.operand_count; ++k)
					{
						if (si.first_operand + k >= m_fn.operands.size())
							return std::nullopt;
						LinearForm a = eval_sa(eval_sa, m_fn.operands[si.first_operand + k], 0);
						if (!a.valid)
							return std::nullopt;
						sargs.push_back(std::move(a));
					}
					const std::uint32_t sid = InternSpecTerm(si.callee, std::move(sargs));
					// Soundness: only accept a CSE'd subblock SpecCall if that exact SpecTerm
					// was independently produced by the goal or active Forall facts!
					if (std::find(pool_spec.begin(), pool_spec.end(), sid) != pool_spec.end())
						return sid;
					return std::nullopt;
				};

				for (const KernelIrVarBinding& b: w.ir_bindings)
				{
					if (b.kind == KernelIrVarKind::Aux)
					{
						aux_bound_vars.insert(b.var_id);
						continue;
					}
					ir_bound_vars.insert(b.var_id);
					if (b.kind == KernelIrVarKind::Place)
					{
						if (b.ir_id >= m_fn.places.size())
						{
							err = "Farkas IR binding references out-of-range PlaceId";
							return false;
						}
						const std::uint32_t cp =
							(b.ir_id == var_place) ? var_place : CanonicalPlace(b.ir_id, st_work);
						fixed_sigma[b.var_id] = InternAtom(AtomKey{KernelIrVarKind::Place, cp});
					}
					else if (b.kind == KernelIrVarKind::PlaceLength)
					{
						if (b.ir_id >= m_fn.places.size())
						{
							err = "Farkas IR binding references out-of-range PlaceId";
							return false;
						}
						fixed_sigma[b.var_id] = InternAtom(AtomKey{
							KernelIrVarKind::PlaceLength, CanonicalPlaceLen(b.ir_id, st_work)});
					}
					else if (b.kind == KernelIrVarKind::Value)
					{
						if (b.ir_id >= m_fn.values.size())
						{
							err = "Farkas IR binding references out-of-range ValueId";
							return false;
						}
						if (auto sit = st_work.val_spec_atom.find(b.ir_id);
						    sit != st_work.val_spec_atom.end())
							fixed_sigma[b.var_id] = sit->second;
						else if (auto rsid =
						             reconstruct_subblock_spec(ValueId::FromIndex(b.ir_id)))
							fixed_sigma[b.var_id] = *rsid;
						else if (auto ait = st_work.val_place_alias.find(b.ir_id);
						         ait != st_work.val_place_alias.end())
							fixed_sigma[b.var_id] = InternAtom(AtomKey{
								KernelIrVarKind::Place, CanonicalPlace(ait->second, st_work)});
						else
							fixed_sigma[b.var_id] =
								InternAtom(AtomKey{KernelIrVarKind::Value, b.ir_id});
					}
					else if (b.kind == KernelIrVarKind::ValueLength)
					{
						if (b.ir_id >= m_fn.values.size())
						{
							err = "Farkas IR binding references out-of-range ValueId";
							return false;
						}
						if (auto ait = st_work.val_place_alias.find(b.ir_id);
						    ait != st_work.val_place_alias.end())
							fixed_sigma[b.var_id] = InternAtom(AtomKey{
								KernelIrVarKind::PlaceLength,
								CanonicalPlaceLen(ait->second, st_work)});
						else
							fixed_sigma[b.var_id] =
								InternAtom(AtomKey{KernelIrVarKind::ValueLength, b.ir_id});
					}
				}

				// Discover all unbound SMT variables actually appearing in `used_base` / `used_disj`.
				std::vector<std::uint32_t> unbound_vars;
				auto note_var = [&](std::uint32_t v)
				{
					if (fixed_sigma.count(v) == 0
					    && std::find(unbound_vars.begin(), unbound_vars.end(), v)
					           == unbound_vars.end())
						unbound_vars.push_back(v);
				};
				for (std::uint32_t cid: used_base)
					for (const auto& [v, c]: w.farkas.base_constraints[cid].terms)
						if (c != 0)
							note_var(v);
				for (std::uint32_t did: used_disj)
				{
					if (did >= w.farkas.disjunctions.size())
						continue;
					for (const auto& cc: w.farkas.disjunctions[did].first)
						for (const auto& [v, c]: cc.terms)
							if (c != 0)
								note_var(v);
					for (const auto& cc: w.farkas.disjunctions[did].second)
						for (const auto& [v, c]: cc.terms)
							if (c != 0)
								note_var(v);
				}

				if (unbound_vars.size() > 6)
				{
					err = "Farkas witness for Forall has too many unbound auxiliary variables";
					return false;
				}
				std::vector<std::uint32_t> all_pool;
				for (std::uint32_t a: pool_elem)
					all_pool.push_back(a);
				for (std::uint32_t a: pool_ite)
					all_pool.push_back(a);
				for (std::uint32_t a: pool_spec)
					all_pool.push_back(a);

				// Build exact-equality Union-Find over `st_work.linear_facts` so syntactic
				// disjunction/consequent matching (`side_ok`, `matches_disj`) respects
				// proven equalities like `Place(10) == Val(89)`!
				std::unordered_map<std::uint32_t, std::uint32_t> uf_parent;
				auto uf_find = [&](std::uint32_t x) -> std::uint32_t
				{
					std::uint32_t r = x;
					while (true)
					{
						auto it = uf_parent.find(r);
						if (it == uf_parent.end() || it->second == r)
							break;
						r = it->second;
					}
					std::uint32_t cur = x;
					while (cur != r)
					{
						std::uint32_t nxt = uf_parent[cur];
						uf_parent[cur]    = r;
						cur               = nxt;
					}
					return r;
				};
				{
					std::unordered_set<std::uint64_t> le_pairs;
					for (const auto& f: st_work.linear_facts)
					{
						if (f.terms.size() == 2 && f.rhs == 0)
						{
							const auto [a, ca] = f.terms[0];
							const auto [b, cb] = f.terms[1];
							if (ca == 1 && cb == -1)
								le_pairs.insert(
									(static_cast<std::uint64_t>(a) << 32) | b);
							else if (ca == -1 && cb == 1)
								le_pairs.insert(
									(static_cast<std::uint64_t>(b) << 32) | a);
						}
					}
					for (std::uint64_t key: le_pairs)
					{
						const std::uint32_t a = static_cast<std::uint32_t>(key >> 32);
						const std::uint32_t b = static_cast<std::uint32_t>(key & 0xFFFFFFFFu);
						if (a < b
						    && le_pairs.count(
								   (static_cast<std::uint64_t>(b) << 32) | a)
						           != 0)
						{
							const std::uint32_t ra = uf_find(a);
							const std::uint32_t rb = uf_find(b);
							if (ra != rb)
							{
								if (ra < rb)
									uf_parent[rb] = ra;
								else
									uf_parent[ra] = rb;
							}
						}
					}
				}
				auto uf_remap_con = [&](const KernelLinearConstraint& in) -> KernelLinearConstraint
				{
					KernelLinearConstraint out;
					out.rhs = in.rhs;
					out.terms.reserve(in.terms.size());
					for (const auto& [a, c]: in.terms)
						if (c != 0)
							out.terms.emplace_back(uf_find(a), c);
					return NormalizeLinearConstraint(out);
				};
				auto uf_remap_arm =
					[&](const std::vector<KernelLinearConstraint>& in)
						-> std::vector<KernelLinearConstraint>
				{
					std::vector<KernelLinearConstraint> out;
					out.reserve(in.size());
					for (const auto& cc: in)
						out.push_back(uf_remap_con(cc));
					return out;
				};

				// Memoized `AtomLinearEntailed(st_work, c)` with precomputed UF, diff-graph,
				// and 2-round closed constraint pool (sound since `st_work` is fixed).
				AtomEntailmentCtx entailed_ctx(*this, st_work);
				struct ConHash
				{
					std::size_t operator()(const KernelLinearConstraint& c) const noexcept
					{
						std::size_t h = 1469598103934665603ULL;
						auto        mix = [&](std::uint64_t v)
						{
							h ^= static_cast<std::size_t>(v);
							h *= 1099511628211ULL;
						};
						mix(static_cast<std::uint64_t>(c.rhs));
						mix(static_cast<std::uint64_t>(static_cast<KernelUInt128>(c.rhs) >> 64));
						for (const auto& [a, k]: c.terms)
						{
							mix(a);
							mix(static_cast<std::uint64_t>(k));
						}
						return h;
					}
				};
				struct ConEq
				{
					bool operator()(const KernelLinearConstraint& a,
					                const KernelLinearConstraint& b) const noexcept
					{
						return LinearConstraintEqual(a, b);
					}
				};
				std::unordered_map<KernelLinearConstraint, bool, ConHash, ConEq> entailed_cache;
				auto entailed_work = [&](const KernelLinearConstraint& c) -> bool
				{
					const KernelLinearConstraint nc = NormalizeLinearConstraint(c);
					auto                         it = entailed_cache.find(nc);
					if (it != entailed_cache.end())
						return it->second;
					const bool ok = entailed_ctx.Entails(nc);
					entailed_cache.emplace(nc, ok);
					return ok;
				};

				// Candidate lists per unbound variable, pre-filtered against unary base constraints!
				std::vector<std::vector<std::uint32_t>> cand_lists(unbound_vars.size());
				for (std::size_t i = 0; i < unbound_vars.size(); ++i)
				{
					const std::uint32_t v = unbound_vars[i];
					const auto& raw_cands =
						(aux_bound_vars.count(v) == 0 && !pool_ite.empty()) ? pool_ite : all_pool;
					for (std::uint32_t cand: raw_cands)
					{
						bool unary_ok = true;
						for (std::uint32_t cid: used_base)
						{
							const auto& bc = w.farkas.base_constraints[cid];
							if (bc.terms.size() == 1 && bc.terms[0].first == v)
							{
								KernelLinearConstraint mc{{{cand, bc.terms[0].second}}, bc.rhs};
								if (!entailed_work(mc))
								{
									unary_ok = false;
									break;
								}
							}
						}
						if (unary_ok)
							cand_lists[i].push_back(cand);
					}
				}

				std::unordered_map<std::uint32_t, std::uint32_t> sigma = fixed_sigma;
				auto map_con = [&](const KernelLinearConstraint& in,
				                   KernelLinearConstraint&       out) -> bool
				{
					out.terms.clear();
					out.rhs = in.rhs;
					for (const auto& [v, c]: in.terms)
					{
						if (c == 0)
							continue;
						auto it = sigma.find(v);
						if (it == sigma.end())
							return false;
						out.terms.emplace_back(it->second, c);
					}
					out = NormalizeLinearConstraint(out);
					return true;
				};
				auto map_arm = [&](const std::vector<KernelLinearConstraint>& in,
				                   std::vector<KernelLinearConstraint>&       out) -> bool
				{
					out.clear();
					out.reserve(in.size());
					for (const auto& cc: in)
					{
						KernelLinearConstraint mc;
						if (!map_con(cc, mc))
							return false;
						out.push_back(std::move(mc));
					}
					return true;
				};
				auto check_partial_base = [&]() -> bool
				{
					for (std::uint32_t cid: used_base)
					{
						KernelLinearConstraint mc;
						if (!map_con(w.farkas.base_constraints[cid], mc))
							continue;
						if (!entailed_work(mc))
							return false;
					}
					return true;
				};
				if (!check_partial_base())
				{
					err = "Farkas witness for Forall has ungrounded base constraint";
					return false;
				}

				// Top-down inductive sequent-calculus proof tree check under fixed `sigma`:
				// every base constraint is entailed by `st_work`, and every DisjunctionSplit
				// is either tautological, entailed by `st_work`, matches `D_atom U D_local`,
				// or splits a verified `EqImpliesRule` (`A: [] || B: [conseq]`) propagating
				// `AND_i (g_i < h_i || h_i < g_i)` into `D_local` of the empty branch!
				auto verify_tree_under_sigma = [&]() -> bool
				{
					for (std::uint32_t cid: used_base)
					{
						KernelLinearConstraint mc;
						if (!map_con(w.farkas.base_constraints[cid], mc) || !entailed_work(mc))
							return false;
					}
					auto arm_entailed = [&](const std::vector<KernelLinearConstraint>& arm) -> bool
					{
						for (const auto& cc: arm)
							if (!entailed_work(cc))
								return false;
						return true;
					};
					auto side_ok = [&](const std::vector<KernelLinearConstraint>& cand,
					                   const std::vector<KernelLinearConstraint>& ref,
					                   const std::vector<KernelLinearConstraint>& other) -> bool
					{
						if (cand.empty() || ref.empty())
							return false;
						const auto uother = uf_remap_arm(other);
						for (const auto& cc: cand)
						{
							if (entailed_work(cc))
								continue;
							const KernelLinearConstraint ucc = uf_remap_con(cc);
							bool                         ok  = false;
							for (const auto& rc: ref)
								if (LinearConstraintImpliedBySingle(ucc, uf_remap_con(rc)))
								{
									ok = true;
									break;
								}
							if (!ok && uother.size() == 1
							    && IsTautologicalLinearDisjunction({ucc}, uother))
								ok = true;
							if (!ok)
								return false;
						}
						return true;
					};
					auto matches_disj =
						[&](const std::vector<KernelLinearConstraint>& da,
						    const std::vector<KernelLinearConstraint>& db,
						    const std::vector<std::pair<
								std::vector<KernelLinearConstraint>,
								std::vector<KernelLinearConstraint>>>&     d_local) -> bool
					{
						if (IsTautologicalLinearDisjunction(uf_remap_arm(da), uf_remap_arm(db)))
							return true;
						if (!da.empty() && arm_entailed(da))
							return true;
						if (!db.empty() && arm_entailed(db))
							return true;
						for (const auto& [ja, jb]: D_atom)
							if ((side_ok(da, ja, db) && side_ok(db, jb, da))
							    || (side_ok(da, jb, db) && side_ok(db, ja, da)))
								return true;
						for (const auto& [ja, jb]: d_local)
							if ((side_ok(da, ja, db) && side_ok(db, jb, da))
							    || (side_ok(da, jb, db) && side_ok(db, ja, da)))
								return true;
						return false;
					};

					std::size_t budget = 2048;
					using DisjVec = std::vector<std::pair<
						std::vector<KernelLinearConstraint>,
						std::vector<KernelLinearConstraint>>>;
					auto walk = [&](const auto& self, std::uint32_t nid, unsigned depth,
					                const DisjVec& d_local) -> bool
					{
						if (depth > 48 || budget == 0 || nid >= w.farkas.nodes.size())
							return false;
						--budget;
						const KernelProofNode& n = w.farkas.nodes[nid];
						switch (n.kind)
						{
							case KernelProofNode::Kind::FarkasLeaf:
							case KernelProofNode::Kind::SmallDomainCheck:
								return true;
							case KernelProofNode::Kind::IntBoundSplit:
								return self(self, n.left_child, depth + 1, d_local)
								    && self(self, n.right_child, depth + 1, d_local);
							case KernelProofNode::Kind::DisjunctionSplit:
								{
									if (n.disjunction_index >= w.farkas.disjunctions.size())
										return false;
									std::vector<KernelLinearConstraint> da, db;
									if (!map_arm(w.farkas.disjunctions[n.disjunction_index].first,
									             da)
									    || !map_arm(
											w.farkas.disjunctions[n.disjunction_index].second, db))
										return false;
									if (!da.empty() && !db.empty())
									{
										if (!matches_disj(da, db, d_local))
											return false;
										return self(self, n.left_child, depth + 1, d_local)
										    && self(self, n.right_child, depth + 1, d_local);
									}
									// Guarded-equality implication split: `A: [] || B: [conseq]`
									// (or symmetric `B: [] || A: [conseq]`).
									const bool empty_left = da.empty() && !db.empty();
									const bool empty_right = !da.empty() && db.empty();
									if (!empty_left && !empty_right)
										return false;
									const auto& conseq_arm = empty_left ? db : da;
									const std::uint32_t empty_child =
										empty_left ? n.left_child : n.right_child;
									const std::uint32_t conseq_child =
										empty_left ? n.right_child : n.left_child;
									for (const EqImpliesRule& rule: eq_rules)
									{
										if (!side_ok(conseq_arm, rule.conseq, {}))
											continue;
										DisjVec next_local = d_local;
										bool    ok_g       = true;
										for (const auto& [ga, gb]: rule.guards)
										{
											KernelLinearConstraint lt_g, gt_g;
											if (!MakeDiffLe(ga, gb, -1, lt_g)
											    || !MakeDiffLe(gb, ga, -1, gt_g))
											{
												ok_g = false;
												break;
											}
											next_local.push_back(
												{{NormalizeLinearConstraint(lt_g)},
												 {NormalizeLinearConstraint(gt_g)}});
										}
										if (!ok_g)
											continue;
										if (self(self, conseq_child, depth + 1, d_local)
										    && self(self, empty_child, depth + 1, next_local))
											return true;
									}
									return false;
								}
						}
						return false;
					};
					return walk(walk, w.farkas.root, 0, {});
				};

				std::size_t search_steps = 0;
				auto search = [&](const auto& self, std::size_t idx) -> bool
				{
					if (++search_steps > 2048)
						return false;
					if (idx == unbound_vars.size())
						return verify_tree_under_sigma();
					const std::uint32_t v = unbound_vars[idx];
					for (std::uint32_t cand: cand_lists[idx])
					{
						sigma[v] = cand;
						if (check_partial_base() && self(self, idx + 1))
							return true;
						sigma.erase(v);
					}
					return false;
				};
				if (search(search, 0))
					return true;
				err = "Farkas witness for Forall could not be independently verified against "
				      "VerificationIR";
				return false;
			}

			bool VerifyFarkasProvenance(
				const VerificationInstruction& inst,
				VerificationObligationKind     kind,
				std::uint32_t                  clause_index,
				const ProofWitness&            w,
				const IrState&                 st_in,
				std::string&                   err
			) const
			{
				if (st_in.contradictory)
					return true;
				if (!w.has_ir_bindings)
				{
					err = "Farkas witness missing IR variable provenance bindings";
					return false;
				}
				if ((kind == VerificationObligationKind::LoopInvariant
				     || kind == VerificationObligationKind::Assert
				     || kind == VerificationObligationKind::EnsuresClause)
				    && inst.operand_count >= 1 && inst.first_operand < m_fn.operands.size())
				{
					const ValueId cond_v = m_fn.operands[inst.first_operand];
					if (cond_v.IsValid() && cond_v.value < m_fn.values.size())
					{
						const InstructionId cd = m_fn.values[cond_v.value].definition;
						if (cd.IsValid() && cd.value < m_fn.instructions.size()
						    && m_fn.instructions[cd.value].operation
						           == VerificationOperation::Forall)
							return VerifyForallFarkasTree(
								inst, m_fn.instructions[cd.value], cd.value, w, st_in, err);
					}
				}

				// Lazy on-demand 1-step `SpecCall` unfolding & UF congruence when the
				// current state or witness references pure `spec` functions (zero cost
				// when no `SpecCall` is present!).
				bool has_spec_ctx = !st_in.spec_atoms.empty();
				if (!has_spec_ctx)
				{
					for (const KernelIrVarBinding& b: w.ir_bindings)
					{
						if (b.kind == KernelIrVarKind::Value && b.ir_id < m_fn.values.size())
						{
							const InstructionId bd = m_fn.values[b.ir_id].definition;
							if (bd.IsValid() && bd.value < m_fn.instructions.size()
							    && m_fn.instructions[bd.value].operation
							           == VerificationOperation::SpecCall)
							{
								has_spec_ctx = true;
								break;
							}
						}
					}
				}
				IrState st_work;
				if (has_spec_ctx)
				{
					st_work = st_in;
					for (const KernelIrVarBinding& b: w.ir_bindings)
					{
						if (b.kind == KernelIrVarKind::Value && b.ir_id < m_fn.values.size())
						{
							const InstructionId bd = m_fn.values[b.ir_id].definition;
							if (bd.IsValid() && bd.value < m_fn.instructions.size()
							    && m_fn.instructions[bd.value].operation
							           == VerificationOperation::SpecCall)
							{
								if (st_work.val_spec_atom.count(b.ir_id) == 0)
								{
									if (auto sid = ReconstructImmutableSpecTerm(
											ValueId::FromIndex(b.ir_id), st_work, false))
									{
										st_work.val_spec_atom[b.ir_id] = *sid;
										RegisterSpecAtom(st_work, *sid);
										const std::uint32_t vaid = InternAtom(
											AtomKey{KernelIrVarKind::Value, b.ir_id});
										AddLinearFact(
											st_work,
											KernelLinearConstraint{{{vaid, 1}, {*sid, -1}}, 0});
										AddLinearFact(
											st_work,
											KernelLinearConstraint{{{*sid, 1}, {vaid, -1}}, 0});
									}
								}
							}
						}
					}
					for (int round = 0; round < 2; ++round)
					{
						const auto snap = st_work.spec_atoms;
						for (std::uint32_t sa: snap)
							UnfoldSpecTerm(sa, st_work, 0);
						PropagateSpecCongruence(st_work);
					}
					if (AtomLinearEntailed(st_work, KernelLinearConstraint{{}, -1}))
						return true;
				}
				const IrState& st = has_spec_ctx ? st_work : st_in;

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
						if (auto sit = st.val_spec_atom.find(b.ir_id);
						    sit != st.val_spec_atom.end())
						{
							atom_to_smt_var.emplace(sit->second, svid);
							for (const auto& [v2, s2]: st.val_spec_atom)
								if (s2 == sit->second)
									atom_to_smt_var.emplace(
										InternAtom(AtomKey{KernelIrVarKind::Value, v2}), svid);
						}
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
				// Propagate IR-verified `SpecTerm` equalities `s1 == s2` into `atom_to_smt_var`
				// so `AddNegatedObligationConstraints` maps congruent/lemma-equated spec calls
				// (e.g. `choose_bounded(n, selected, cap) == choose_bounded(n, k, cap)`)!
				if (has_spec_ctx)
				{
					for (int r = 0; r < 3; ++r)
					{
						bool changed = false;
						for (std::size_t i = 0; i < st.linear_facts.size(); ++i)
						{
							const auto& c = st.linear_facts[i];
							if (c.terms.size() != 2 || c.rhs != 0)
								continue;
							std::uint32_t u = 0, v = 0;
							if (c.terms[0].second == 1 && c.terms[1].second == -1)
							{
								u = c.terms[0].first;
								v = c.terms[1].first;
							}
							else if (c.terms[0].second == -1 && c.terms[1].second == 1)
							{
								u = c.terms[1].first;
								v = c.terms[0].first;
							}
							else
								continue;
							if (!IsSpecAtom(u) && !IsSpecAtom(v))
								continue;
							const KernelLinearConstraint rev = NormalizeLinearConstraint(
								KernelLinearConstraint{{{v, 1}, {u, -1}}, 0});
							bool has_rev = false;
							for (const auto& c2: st.linear_facts)
								if (LinearConstraintEqual(c2, rev))
								{
									has_rev = true;
									break;
								}
							if (!has_rev)
								continue;
							auto iu = atom_to_smt_var.find(u);
							auto iv = atom_to_smt_var.find(v);
							if (iu != atom_to_smt_var.end() && iv == atom_to_smt_var.end())
							{
								atom_to_smt_var.emplace(v, iu->second);
								changed = true;
							}
							else if (iv != atom_to_smt_var.end() && iu == atom_to_smt_var.end())
							{
								atom_to_smt_var.emplace(u, iv->second);
								changed = true;
							}
						}
						if (!changed)
							break;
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

				// Ground solver-internal integer-division aux variables (`OP_DIV(E, d)` ->
				// `d * v_q - E <= 0` and `E - d * v_q <= d - 1` for `d > 0` and `E >= 0`) to the
				// matching VerificationIR `Divide(a, d)` ValueId. Because `d > 0`, the two integer
				// inequalities uniquely determine `v_q == floor(E / d) == a / d` over Z!
				{
					std::vector<KernelLinearConstraint> norm_div_base;
					norm_div_base.reserve(w.farkas.base_constraints.size());
					for (const auto& raw_c: w.farkas.base_constraints)
						norm_div_base.push_back(NormalizeLinearConstraint(raw_c));

					for (int round = 0; round < 3; ++round)
					{
						bool progressed = false;
						for (const VerificationInstruction& di: m_fn.instructions)
						{
							if (di.operation != VerificationOperation::Divide || !di.result.IsValid()
							    || di.operand_count != 2
							    || di.first_operand + 1 >= m_fn.operands.size())
								continue;
							const std::uint32_t dv_aid =
								InternAtom(AtomKey{KernelIrVarKind::Value, di.result.value});
							if (atom_to_smt_var.count(dv_aid) != 0)
								continue;
							const ValueId     num_v = m_fn.operands[di.first_operand];
							const ValueId     den_v = m_fn.operands[di.first_operand + 1];
							const OptInterval niv   = EvalValIv(num_v, st);
							const OptInterval div   = EvalValIv(den_v, st);
							if (!niv.known || niv.lo < 0 || !div.known || div.lo != div.hi
							    || div.lo <= 0)
								continue;
							const KernelInt128 k = div.lo;
							LinearForm         num_lf;
							if (!MapValueToSmtLinearForm(num_v, st, atom_to_smt_var, num_lf, false))
								continue;

							// Find candidate unbound solver variable `vq` occurring with coeff `k`
							// or `-k` in `norm_div_base`.
							std::unordered_set<std::uint32_t> cand_vq;
							for (const auto& bc: norm_div_base)
								for (const auto& [sv, coeff]: bc.terms)
									if ((coeff == k || coeff == -k) && var_bind.count(sv) == 0
									    && grounded_aux.count(sv) == 0)
										cand_vq.insert(sv);
							for (std::uint32_t vq: cand_vq)
							{
								LinearForm kq_lf;
								kq_lf.valid = true;
								kq_lf.terms = {{vq, k}};
								KernelLinearConstraint want_lo;
								KernelLinearConstraint want_hi;
								if (!MakeDiffLe(kq_lf, num_lf, 0, want_lo)
								    || !MakeDiffLe(num_lf, kq_lf, k - 1, want_hi))
									continue;
								bool has_lo = false;
								bool has_hi = false;
								for (const auto& bc: norm_div_base)
								{
									if (!has_lo && LinearConstraintEqual(bc, want_lo))
										has_lo = true;
									if (!has_hi && LinearConstraintEqual(bc, want_hi))
										has_hi = true;
									if (has_lo && has_hi)
										break;
								}
								if (has_lo && has_hi)
								{
									atom_to_smt_var[dv_aid] = vq;
									grounded_aux.insert(vq);
									var_bind[vq] = KernelIrVarBinding{
										vq, KernelIrVarKind::Value, di.result.value};
									smt_var_iv[vq] = EvalValIv(di.result, st);
									progressed     = true;
									break;
								}
							}
						}
						if (!progressed)
							break;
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

				// Sound IR-Atom-space scaled 2-term composition + Chvátal-Gomory GCD cut:
				// derives 2-term inequalities between bound witness variables that pass
				// through intermediate IR atoms not listed in `w.ir_bindings` (e.g.
				// `4*dest_pos == 3*src_pos`, `src_pos < src.len`, `4*cap == 3*src.len`,
				// `cap <= dest.len` => `dest_pos <= dest.len - 1`).
				auto gcd128 = [](KernelInt128 a, KernelInt128 b) -> KernelInt128
				{
					if (a < 0)
						a = -a;
					if (b < 0)
						b = -b;
					while (b != 0)
					{
						const KernelInt128 r = a % b;
						a                    = b;
						b                    = r;
					}
					return a;
				};
				struct ScaledEdge
				{
					std::uint32_t u;
					std::uint32_t v;
					KernelInt128  a;  // > 0
					KernelInt128  b;  // > 0 (meaning a*u - b*v <= r)
					KernelInt128  r;
				};
				{
					std::vector<ScaledEdge> aedges;
					auto add_aedge = [&](std::uint32_t u, std::uint32_t v, KernelInt128 a,
					                     KernelInt128 b, KernelInt128 r)
					{
						if (aedges.size() >= 128 || u == v || a <= 0 || b <= 0 || a > 64 || b > 64)
							return;
						const KernelInt128 g = gcd128(a, b);
						if (g > 1)
						{
							a /= g;
							b /= g;
							if (!FloorDiv128(r, g, r))
								return;
						}
						for (const auto& ex: aedges)
							if (ex.u == u && ex.v == v && ex.a == a && ex.b == b && ex.r <= r)
								return;
						aedges.push_back({u, v, a, b, r});
					};
					for (const auto& lf: st.linear_facts)
					{
						const auto nlf = NormalizeLinearConstraint(lf);
						if (nlf.terms.size() != 2)
							continue;
						const auto [u0, k0] = nlf.terms[0];
						const auto [u1, k1] = nlf.terms[1];
						if (k0 > 0 && k1 < 0)
							add_aedge(u0, u1, k0, -k1, nlf.rhs);
						else if (k0 < 0 && k1 > 0)
							add_aedge(u1, u0, k1, -k0, nlf.rhs);
					}
					for (const auto& sr: st.scaled_div_rels)
					{
						if (sr.d <= 0 || sr.m <= 0 || sr.arg_aid >= m_atoms.size())
							continue;
						OptInterval aiv;
						const AtomKey& ak = m_atoms[sr.arg_aid];
						if (ak.kind == KernelIrVarKind::Place)
							aiv = EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
						else if (ak.kind == KernelIrVarKind::PlaceLength)
							aiv = EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
						else if (ak.kind == KernelIrVarKind::Value)
							aiv = EvalValIv(ValueId::FromIndex(ak.id), st);
						KernelInt128 lo_plus_bias = 0;
						if (!aiv.known || !CheckedAdd128(aiv.lo, sr.bias, lo_plus_bias)
						    || lo_plus_bias < 0)
							continue;
						KernelInt128 mb = 0;
						if (CheckedMul128(sr.m, sr.bias, mb))
							add_aedge(sr.ret_aid, sr.arg_aid, sr.d, sr.m, mb);
						KernelInt128 rem_hi = 0, m_rem = 0;
						auto am_it = st.atom_mod.find(sr.arg_aid);
						if (sr.bias == 0 && am_it != st.atom_mod.end()
						    && am_it->second.first > 0 && am_it->second.first % sr.d == 0
						    && am_it->second.second % sr.d == 0)
							add_aedge(sr.arg_aid, sr.ret_aid, sr.m, sr.d, 0);
						else if (CheckedSub128(sr.d - 1, sr.bias, rem_hi)
						         && CheckedMul128(sr.m, rem_hi, m_rem))
							add_aedge(sr.arg_aid, sr.ret_aid, sr.m, sr.d, m_rem);
					}
					for (int round = 0; round < 3; ++round)
					{
						const std::size_t n_cur = aedges.size();
						for (std::size_t i = 0; i < n_cur && aedges.size() < 128; ++i)
						{
							for (std::size_t j = 0; j < n_cur && aedges.size() < 128; ++j)
							{
								if (aedges[i].v != aedges[j].u || aedges[i].u == aedges[j].v)
									continue;
								const KernelInt128 g  = gcd128(aedges[i].b, aedges[j].a);
								const KernelInt128 m1 = aedges[j].a / g;
								const KernelInt128 m2 = aedges[i].b / g;
								KernelInt128       na = 0, nb = 0, r1 = 0, r2 = 0, nr = 0;
								if (!CheckedMul128(aedges[i].a, m1, na)
								    || !CheckedMul128(aedges[j].b, m2, nb)
								    || !CheckedMul128(aedges[i].r, m1, r1)
								    || !CheckedMul128(aedges[j].r, m2, r2)
								    || !CheckedAdd128(r1, r2, nr))
									continue;
								add_aedge(aedges[i].u, aedges[j].v, na, nb, nr);
							}
						}
					}
					for (const auto& e: aedges)
					{
						auto iu = atom_to_smt_var.find(e.u);
						auto iv = atom_to_smt_var.find(e.v);
						if (iu != atom_to_smt_var.end() && iv != atom_to_smt_var.end()
						    && iu->second != iv->second)
							J.push_back(NormalizeLinearConstraint(KernelLinearConstraint{
								{{iu->second, e.a}, {iv->second, -e.b}}, e.r}));
					}
				}

				for (auto& c: J)
					c = NormalizeLinearConstraint(c);
				ExpandTransitiveDiffs(J, D);

				// Sound scaled 2-term composition + Chvátal-Gomory GCD cut + Euclid's Lemma
				// divisibility + Congruence Tightening:
				// e.g., `3*d == 4*s`, `s <= len - 1`, `4*len <= 3*el` => `d <= el - 2`,
				// `gcd(3,4)==1 => 4|d`, `4|el` => `d <= el - 4`.
				std::unordered_map<std::uint32_t, std::vector<std::pair<KernelInt128, KernelInt128>>>
					sv_mods;
				auto add_sv_mod = [&](std::uint32_t sv, KernelInt128 m, KernelInt128 r)
				{
					if (m <= 1)
						return;
					r = ((r % m) + m) % m;
					auto& vec = sv_mods[sv];
					for (const auto& ex: vec)
						if (ex.first == m && ex.second == r)
							return;
					if (vec.size() < 6)
						vec.emplace_back(m, r);
				};
				{
					std::vector<ScaledEdge> sedges;
					for (const auto& c: J)
					{
						if (c.terms.size() != 2 || sedges.size() >= 64)
							continue;
						const auto [v0, k0] = c.terms[0];
						const auto [v1, k1] = c.terms[1];
						if (k0 > 0 && k1 < 0 && k0 <= 64 && -k1 <= 64)
							sedges.push_back({v0, v1, k0, -k1, c.rhs});
						else if (k0 < 0 && k1 > 0 && -k0 <= 64 && k1 <= 64)
							sedges.push_back({v1, v0, k1, -k0, c.rhs});
					}
					for (int round = 0; round < 2; ++round)
					{
						const std::size_t n_cur = sedges.size();
						for (std::size_t i = 0; i < n_cur && sedges.size() < 128; ++i)
						{
							for (std::size_t j = 0; j < n_cur && sedges.size() < 128; ++j)
							{
								if (sedges[i].v != sedges[j].u || sedges[i].u == sedges[j].v)
									continue;
								const KernelInt128 g  = gcd128(sedges[i].b, sedges[j].a);
								const KernelInt128 m1 = sedges[j].a / g;
								const KernelInt128 m2 = sedges[i].b / g;
								KernelInt128       na = 0, nb = 0, r1 = 0, r2 = 0, nr = 0;
								if (!CheckedMul128(sedges[i].a, m1, na)
								    || !CheckedMul128(sedges[j].b, m2, nb)
								    || !CheckedMul128(sedges[i].r, m1, r1)
								    || !CheckedMul128(sedges[j].r, m2, r2)
								    || !CheckedAdd128(r1, r2, nr) || na <= 0 || nb <= 0)
									continue;
								const KernelInt128 gg = gcd128(na, nb);
								if (gg > 1)
								{
									na /= gg;
									nb /= gg;
									if (!FloorDiv128(nr, gg, nr))
										continue;
								}
								if (na > 64 || nb > 64)
									continue;
								bool dup = false;
								for (const auto& ex: sedges)
									if (ex.u == sedges[i].u && ex.v == sedges[j].v
									    && ex.a == na && ex.b == nb && ex.r <= nr)
									{
										dup = true;
										break;
									}
								if (!dup)
								{
									sedges.push_back({sedges[i].u, sedges[j].v, na, nb, nr});
									J.push_back(NormalizeLinearConstraint(KernelLinearConstraint{
										{{sedges[i].u, na}, {sedges[j].v, -nb}}, nr}));
								}
							}
						}
					}
					// Collect verified modular congruences from IR:
					// 1) `st.place_mod`
					// 2) `st.atom_mod` (e.g. `source.len % 4 == 0`)
					// 3) `st.scaled_div_rels` (`ret == q * m` => `ret % m == 0`)
					// 4) Euclid's Lemma on IR-verified equalities `a*u == b*v` (both
					//    `a*u - b*v <= 0` and `b*v - a*u <= 0` in `sedges`):
					//    `g = gcd(a, b)`, `a' = a/g`, `b' = b/g` => `b' | u` and `a' | v`!
					for (const auto& [svid, b]: var_bind)
					{
						if (b.kind == KernelIrVarKind::Place)
						{
							if (auto mit = st.place_mod.find(b.ir_id); mit != st.place_mod.end())
								add_sv_mod(svid, mit->second.first, mit->second.second);
						}
						else if (b.kind == KernelIrVarKind::Value)
						{
							if (auto ait = st.val_place_alias.find(b.ir_id);
							    ait != st.val_place_alias.end())
								if (auto mit = st.place_mod.find(ait->second);
								    mit != st.place_mod.end())
									add_sv_mod(svid, mit->second.first, mit->second.second);
						}
					}
					for (const auto& [aid, mr]: st.atom_mod)
						if (auto sit = atom_to_smt_var.find(aid); sit != atom_to_smt_var.end())
							add_sv_mod(sit->second, mr.first, mr.second);
					for (const auto& sr: st.scaled_div_rels)
						if (sr.m > 1)
							if (auto sit = atom_to_smt_var.find(sr.ret_aid);
							    sit != atom_to_smt_var.end())
								add_sv_mod(sit->second, sr.m, 0);
					for (std::size_t i = 0; i < sedges.size(); ++i)
					{
						const auto& e1 = sedges[i];
						if (e1.r != 0)
							continue;
						for (std::size_t j = i + 1; j < sedges.size(); ++j)
						{
							const auto& e2 = sedges[j];
							if (e2.r == 0 && e2.u == e1.v && e2.v == e1.u
							    && e2.a == e1.b && e2.b == e1.a)
							{
								const KernelInt128 g = gcd128(e1.a, e1.b);
								const KernelInt128 ap = e1.a / g;
								const KernelInt128 bp = e1.b / g;
								if (bp > 1)
									add_sv_mod(e1.u, bp, 0);
								if (ap > 1)
									add_sv_mod(e1.v, ap, 0);
							}
						}
					}
					if (!sv_mods.empty())
					{
						const std::size_t orig_j = J.size();
						for (std::size_t ji = 0; ji < orig_j && J.size() < 768; ++ji)
						{
							const auto& c = J[ji];
							if (c.terms.size() != 2)
								continue;
							std::uint32_t u = 0, v = 0;
							if (c.terms[0].second == 1 && c.terms[1].second == -1)
							{
								u = c.terms[0].first;
								v = c.terms[1].first;
							}
							else if (c.terms[0].second == -1 && c.terms[1].second == 1)
							{
								u = c.terms[1].first;
								v = c.terms[0].first;
							}
							else
								continue;
							auto mu = sv_mods.find(u);
							auto mv = sv_mods.find(v);
							if (mu == sv_mods.end() || mv == sv_mods.end())
								continue;
							for (const auto& [m1, r1]: mu->second)
							{
								for (const auto& [m2, r2]: mv->second)
								{
									const KernelInt128 g = gcd128(m1, m2);
									if (g > 1 && (r1 % g) == (r2 % g))
									{
										KernelInt128 q = 0, tight = 0;
										if (FloorDiv128(c.rhs, g, q) && CheckedMul128(q, g, tight)
										    && tight < c.rhs)
											J.push_back(NormalizeLinearConstraint(
												KernelLinearConstraint{{{u, 1}, {v, -1}}, tight}));
									}
								}
							}
						}
						ExpandTransitiveDiffs(J, D);
					}
				}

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
				struct ScaledAuxDef
				{
					KernelInt128  k         = 1;  // k > 1: k * va + r == target_sv
					std::uint32_t target_sv = 0;
					KernelInt128  r         = 0;  // 0 <= r < k, verified by IR `sv_mods`
				};
				std::unordered_map<std::uint32_t, RawAuxDef>    raw_aux_defs;
				std::unordered_map<std::uint32_t, ScaledAuxDef> scaled_aux_defs;
				std::unordered_set<std::uint32_t>               def_constraint_ids;
				{
					std::vector<KernelLinearConstraint> norm_base;
					norm_base.reserve(w.farkas.base_constraints.size());
					for (const auto& raw_c: w.farkas.base_constraints)
						norm_base.push_back(NormalizeLinearConstraint(raw_c));
					for (int def_round = 0; def_round < 3; ++def_round)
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
					// Sound IR-backed quotient grounding for `st.scaled_div_rels`:
					// when VerificationIR proved `ret == ((arg + bias) / d) * m` (`d > 0, m > 0`),
					// an unbound solver aux variable `vq` defined via `m * vq == ret` uniquely
					// represents the integer quotient `(arg + bias) / d`, and therefore soundly
					// entails `d * vq - arg <= bias` and `arg - d * vq <= d - 1 - bias`!
					// Soundness: each unbound `vq` may be claimed AT MOST ONCE across ALL
					// `raw_aux_defs`, `scaled_div_rels`, and `scaled_aux_defs`!
					std::unordered_set<std::uint32_t> claimed_div_aux;
					for (const auto& sr: st.scaled_div_rels)
					{
						if (sr.d <= 0 || sr.m <= 0 || sr.bias < 0 || sr.bias >= sr.d)
							continue;
						auto rit = atom_to_smt_var.find(sr.ret_aid);
						auto ait = atom_to_smt_var.find(sr.arg_aid);
						if (rit == atom_to_smt_var.end() || ait == atom_to_smt_var.end())
							continue;
						const std::uint32_t ret_sv = rit->second;
						const std::uint32_t arg_sv = ait->second;
						for (std::size_t i = 0; i < norm_base.size(); ++i)
						{
							if (def_constraint_ids.count(static_cast<std::uint32_t>(i)) != 0)
								continue;
							const auto& c = norm_base[i];
							if (c.terms.size() != 2 || c.rhs != 0)
								continue;
							std::optional<std::uint32_t> cand_q;
							if (c.terms[0].first == ret_sv && c.terms[0].second == -1
							    && c.terms[1].second == sr.m && !is_bound_ir_var(c.terms[1].first))
								cand_q = c.terms[1].first;
							else if (c.terms[1].first == ret_sv && c.terms[1].second == -1
							         && c.terms[0].second == sr.m
							         && !is_bound_ir_var(c.terms[0].first))
								cand_q = c.terms[0].first;
							else if (c.terms[0].first == ret_sv && c.terms[0].second == 1
							         && c.terms[1].second == -sr.m
							         && !is_bound_ir_var(c.terms[1].first))
								cand_q = c.terms[1].first;
							else if (c.terms[1].first == ret_sv && c.terms[1].second == 1
							         && c.terms[0].second == -sr.m
							         && !is_bound_ir_var(c.terms[0].first))
								cand_q = c.terms[0].first;
							if (!cand_q || raw_aux_defs.count(*cand_q) != 0
							    || claimed_div_aux.count(*cand_q) != 0)
								continue;
							const KernelLinearConstraint want_lo = NormalizeLinearConstraint(
								KernelLinearConstraint{{{*cand_q, sr.m}, {ret_sv, -1}}, 0});
							const KernelLinearConstraint want_hi = NormalizeLinearConstraint(
								KernelLinearConstraint{{{ret_sv, 1}, {*cand_q, -sr.m}}, 0});
							std::optional<std::size_t> i_lo;
							std::optional<std::size_t> i_hi;
							for (std::size_t j = 0; j < norm_base.size(); ++j)
							{
								if (def_constraint_ids.count(static_cast<std::uint32_t>(j)) != 0)
									continue;
								if (!i_lo && LinearConstraintEqual(norm_base[j], want_lo))
									i_lo = j;
								if (!i_hi && LinearConstraintEqual(norm_base[j], want_hi))
									i_hi = j;
							}
							if (i_lo && i_hi)
							{
								claimed_div_aux.insert(*cand_q);
								def_constraint_ids.insert(static_cast<std::uint32_t>(*i_lo));
								def_constraint_ids.insert(static_cast<std::uint32_t>(*i_hi));
								J.push_back(want_lo);
								J.push_back(want_hi);
								J.push_back(NormalizeLinearConstraint(KernelLinearConstraint{
									{{*cand_q, sr.d}, {arg_sv, -1}}, sr.bias}));
								KernelInt128 hi_rhs = 0;
								if (CheckedSub128(sr.d - 1, sr.bias, hi_rhs))
									J.push_back(NormalizeLinearConstraint(KernelLinearConstraint{
										{{arg_sv, 1}, {*cand_q, -sr.d}}, hi_rhs}));
								break;
							}
						}
					}
					// Sound exact integer quotient aux-variable elimination:
					// if an unbound solver aux var `va` is defined by opposite base constraints
					// `k * va - u <= -r` and `u - k * va <= r` (`k > 1`, `0 <= r < k`) where `u`
					// is a bound IR var AND `sv_mods` independently proves `u % k == r`, then
					// `exists va in Z. k * va + r == u` is equisatisfiable and uniquely defines
					// `va = (u - r) / k`! Eliminating `va` from any constraint `c_va*va + R <= rhs`
					// via exact positive scaling `mult = k / gcd(|c_va|, k)` preserves equivalence.
					auto sv_proves_mod = [&](std::uint32_t u, KernelInt128 k, KernelInt128 r) -> bool
					{
						auto it = sv_mods.find(u);
						if (it == sv_mods.end() || k <= 1 || r < 0 || r >= k)
							return false;
						for (const auto& [m, r0]: it->second)
							if (m > 0 && (m % k) == 0 && (((r0 % k) + k) % k) == r)
								return true;
						return false;
					};
					for (int def_round = 0; def_round < 3; ++def_round)
					for (std::size_t i = 0; i < norm_base.size(); ++i)
					{
						if (def_constraint_ids.count(static_cast<std::uint32_t>(i)) != 0)
							continue;
						const auto& c = norm_base[i];
						if (c.terms.size() != 2)
							continue;
						// Match `u - k*va <= r` (with `k > 1`, `0 <= r < k`) or `k*va - u <= -r`.
						std::optional<std::uint32_t> cand_va;
						std::uint32_t                cand_u = 0;
						KernelInt128                 cand_k = 0;
						KernelInt128                 cand_r = 0;
						for (int perm = 0; perm < 2; ++perm)
						{
							const auto [v_u, ku] = c.terms[perm];
							const auto [v_a, ka] = c.terms[1 - perm];
							if (!is_bound_ir_var(v_u) || is_bound_ir_var(v_a))
								continue;
							if (ku == 1 && ka < -1 && c.rhs >= 0 && c.rhs < -ka)
							{
								cand_va = v_a;
								cand_u  = v_u;
								cand_k  = -ka;
								cand_r  = c.rhs;
								break;
							}
							if (ku == -1 && ka > 1 && c.rhs <= 0 && -c.rhs < ka)
							{
								cand_va = v_a;
								cand_u  = v_u;
								cand_k  = ka;
								cand_r  = -c.rhs;
								break;
							}
						}
						if (!cand_va || raw_aux_defs.count(*cand_va) != 0
						    || claimed_div_aux.count(*cand_va) != 0
						    || scaled_aux_defs.count(*cand_va) != 0)
							continue;
						if (!sv_proves_mod(cand_u, cand_k, cand_r))
							continue;
						const KernelLinearConstraint want_lo = NormalizeLinearConstraint(
							KernelLinearConstraint{{{*cand_va, cand_k}, {cand_u, -1}}, -cand_r});
						const KernelLinearConstraint want_hi = NormalizeLinearConstraint(
							KernelLinearConstraint{{{cand_u, 1}, {*cand_va, -cand_k}}, cand_r});
						std::optional<std::size_t> i_lo;
						std::optional<std::size_t> i_hi;
						for (std::size_t j = 0; j < norm_base.size(); ++j)
						{
							if (def_constraint_ids.count(static_cast<std::uint32_t>(j)) != 0)
								continue;
							if (!i_lo && LinearConstraintEqual(norm_base[j], want_lo))
								i_lo = j;
							if (!i_hi && LinearConstraintEqual(norm_base[j], want_hi))
								i_hi = j;
						}
						if (i_lo && i_hi)
						{
							scaled_aux_defs[*cand_va] = ScaledAuxDef{cand_k, cand_u, cand_r};
							def_constraint_ids.insert(static_cast<std::uint32_t>(*i_lo));
							def_constraint_ids.insert(static_cast<std::uint32_t>(*i_hi));
						}
					}
				}
				// Transitively expand acyclic definitions onto bound IR variables only.
				std::unordered_map<std::uint32_t, LinearForm> aux_defs;
				{
					// Sound decided-ITE aux definitions: if a disjunction defines an unbound
					// variable `va` via `[C, va == E1] || [!C, va == E2]` and `J` ALREADY
					// entails `C` (or `!C`), then `va == E1` (or `va == E2`) holds unconditionally!
					for (const auto& [raw_da, raw_db]: w.farkas.disjunctions)
					{
						auto find_single_unbound_def =
							[&](const std::vector<KernelLinearConstraint>& arm,
							    std::uint32_t&                             out_va,
							    RawAuxDef&                                 out_def,
							    std::vector<KernelLinearConstraint>&       out_guards) -> bool
						{
							out_guards.clear();
							std::vector<KernelLinearConstraint> norms;
							for (const auto& rc: arm)
								norms.push_back(NormalizeLinearConstraint(rc));
							std::optional<std::uint32_t> found_va;
							std::size_t                  di0 = ~std::size_t{0};
							std::size_t                  di1 = ~std::size_t{0};
							for (std::size_t i = 0; i < norms.size() && !found_va; ++i)
							{
								const auto& c = norms[i];
								KernelInt128 nr = 0;
								if (c.terms.empty() || !CheckedNeg128(c.rhs, nr))
									continue;
								for (std::size_t j = i + 1; j < norms.size(); ++j)
								{
									const auto& o = norms[j];
									if (o.rhs != nr || o.terms.size() != c.terms.size())
										continue;
									bool opp = true;
									for (std::size_t t = 0; t < c.terms.size(); ++t)
									{
										KernelInt128 nk = 0;
										if (o.terms[t].first != c.terms[t].first
										    || !CheckedNeg128(c.terms[t].second, nk)
										    || o.terms[t].second != nk)
										{
											opp = false;
											break;
										}
									}
									if (!opp)
										continue;
									std::optional<std::pair<std::uint32_t, KernelInt128>> cand;
									std::size_t                                           uc = 0;
									for (const auto& [v, k]: c.terms)
										if (!is_bound_ir_var(v))
										{
											++uc;
											if (k == 1 || k == -1)
												cand = {v, k};
										}
									if (uc == 1 && cand && raw_aux_defs.count(cand->first) == 0
									    && scaled_aux_defs.count(cand->first) == 0)
									{
										const auto [va, vak] = *cand;
										RawAuxDef def;
										bool      ok = CheckedMul128(vak, c.rhs, def.cnst);
										for (const auto& [u, ku]: c.terms)
										{
											if (u == va)
												continue;
											KernelInt128 nk = 0;
											if (!CheckedMul128(-vak, ku, nk))
											{
												ok = false;
												break;
											}
											def.terms.emplace_back(u, nk);
										}
										if (ok)
										{
											found_va = va;
											out_va   = va;
											out_def  = std::move(def);
											di0      = i;
											di1      = j;
											break;
										}
									}
								}
							}
							if (!found_va)
								return false;
							for (std::size_t i = 0; i < norms.size(); ++i)
								if (i != di0 && i != di1)
									out_guards.push_back(norms[i]);
							return !out_guards.empty();
						};
						std::uint32_t                       va1 = 0, va2 = 0;
						RawAuxDef                           def1, def2;
						std::vector<KernelLinearConstraint> g1, g2;
						if (find_single_unbound_def(raw_da, va1, def1, g1)
						    && find_single_unbound_def(raw_db, va2, def2, g2) && va1 == va2
						    && IsTautologicalLinearDisjunction(g1, g2))
						{
							auto guards_entailed =
								[&](const std::vector<KernelLinearConstraint>& gs) -> bool
							{
								for (const auto& gc: gs)
									if (!is_entailed_by_ir(gc))
										return false;
								return true;
							};
							if (guards_entailed(g1))
							{
								def1.cid0 = ~0u;
								def1.cid1 = ~0u;
								raw_aux_defs.emplace(va1, std::move(def1));
							}
							else if (guards_entailed(g2))
							{
								def2.cid0 = ~0u;
								def2.cid1 = ~0u;
								raw_aux_defs.emplace(va2, std::move(def2));
							}
						}
					}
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
					if (aux_defs.empty() && scaled_aux_defs.empty())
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
					// Exact positive-scaled elimination for IR-verified quotient aux vars
					// (`k * va + r == target_sv`).
					for (int step = 0; step < 4 && !scaled_aux_defs.empty(); ++step)
					{
						std::optional<std::uint32_t> hit;
						for (const auto& [v, c]: acc)
							if (c != 0 && scaled_aux_defs.count(v) != 0)
							{
								hit = v;
								break;
							}
						if (!hit)
							break;
						const KernelInt128 c_va = acc[*hit];
						acc.erase(*hit);
						const ScaledAuxDef& sd   = scaled_aux_defs.at(*hit);
						const KernelInt128  g    = gcd128(c_va, sd.k);
						const KernelInt128  mult = sd.k / g;  // >= 1
						const KernelInt128  q    = c_va / g;  // mult * c_va == q * sd.k
						KernelInt128        new_rhs = 0;
						KernelInt128        qr      = 0;
						if (!CheckedMul128(rhs, mult, new_rhs) || !CheckedMul128(q, sd.r, qr)
						    || !CheckedAdd128(new_rhs, qr, rhs))
							return false;
						for (auto& [w, cw]: acc)
							if (!CheckedMul128(cw, mult, cw))
								return false;
						KernelInt128 new_u = 0;
						if (!CheckedAdd128(acc[sd.target_sv], q, new_u))
							return false;
						acc[sd.target_sv] = new_u;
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
							[&](const FlatSortedMap<std::uint32_t, OptInterval>&       arm_iv,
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
						// Multi-way negated-obligation soundness theorem:
						// when the negated obligation is an m-way DNF `N_1 || ... || N_m`
						// (e.g. `!(A && B && C)` or `!(x == y && z == w)`), verify by structural
						// induction that for EVERY `i in 1..m`, the Farkas proof tree refutes
						// `J U N_i` using ONLY `J U N_i` and IR-justified/tautological splits!
						std::vector<std::vector<KernelLinearConstraint>> neg_cases;
						CollectNegatedObligationCases(
							inst, kind, clause_index, st, atom_to_smt_var, neg_cases);
						if (neg_cases.size() >= 2 && neg_cases.size() <= 16)
						{
							auto tree_refutes_all = [&]() -> bool
							{
								for (const auto& ncase: neg_cases)
								{
									auto entailed_in_case =
										[&](const KernelLinearConstraint& target) -> bool
									{
										if (is_entailed_by_ir(target))
											return true;
										for (const auto& nc: ncase)
											if (LinearConstraintImpliedBySingle(target, nc))
												return true;
										return false;
									};
									auto arm_entailed_in_case =
										[&](const std::vector<KernelLinearConstraint>& arm) -> bool
									{
										for (const auto& cc: arm)
											if (!entailed_in_case(NormalizeLinearConstraint(cc)))
												return false;
										return true;
									};
									std::size_t budget = 256;
									auto walk = [&](const auto& self, std::uint32_t nid,
									                unsigned depth) -> bool
									{
										if (depth > 32 || budget == 0
										    || nid >= w.farkas.nodes.size())
											return false;
										--budget;
										const KernelProofNode& node = w.farkas.nodes[nid];
										switch (node.kind)
										{
											case KernelProofNode::Kind::FarkasLeaf:
											case KernelProofNode::Kind::SmallDomainCheck:
												return true;
											case KernelProofNode::Kind::IntBoundSplit:
												return self(self, node.left_child, depth + 1)
												    && self(self, node.right_child, depth + 1);
											case KernelProofNode::Kind::DisjunctionSplit:
												{
													if (node.disjunction_index
													    >= w.farkas.disjunctions.size())
														return false;
													const auto& [r_a, r_b] =
														w.farkas.disjunctions
															[node.disjunction_index];
													std::vector<KernelLinearConstraint> sa;
													std::vector<KernelLinearConstraint> sb;
													if (!subst_aux_arm(r_a, sa)
													    || !subst_aux_arm(r_b, sb))
														return false;
													if (arm_entailed_in_case(sa))
														return self(self, node.left_child, depth + 1);
													if (arm_entailed_in_case(sb))
														return self(self, node.right_child, depth + 1);
													if (IsTautologicalLinearDisjunction(sa, sb))
														return self(self, node.left_child, depth + 1)
														    && self(
																   self, node.right_child,
																   depth + 1);
													for (const auto& [ja, jb]: D)
														if ((side_ok(sa, ja, sb)
														     && side_ok(sb, jb, sa))
														    || (side_ok(sa, jb, sb)
														        && side_ok(sb, ja, sa)))
															return self(
																       self, node.left_child,
																       depth + 1)
															    && self(
																	   self, node.right_child,
																	   depth + 1);
													return false;
												}
										}
										return false;
									};
									if (!walk(walk, w.farkas.root, 0))
										return false;
								}
								return true;
							};
							if (tree_refutes_all())
								break;  // All used disjunctions verified inductively over every case!
						}
						err = "Farkas witness uses disjunction #" + std::to_string(didx)
						    + " not justified by VerificationIR";
						return false;
					}
				}

				std::optional<AtomEntailmentCtx> st_entail_ctx;
				std::uint64_t                    st_entail_epoch = ~0ULL;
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
						// Also check entailment directly in full IR Atom space (derives
						// transitive chains through intermediate `SpecTerm` atoms not in
						// `w.ir_bindings`, e.g. `Val(62) <= choose_bounded(n, col, cap) <=
						// choose_bounded(n, sel, cap) <= u32.max`).
						if (has_spec_ctx)
						{
							KernelLinearConstraint ac;
							ac.rhs      = nc.rhs;
							bool mapped = !nc.terms.empty();
							for (const auto& [sv, k]: nc.terms)
							{
								std::optional<std::uint32_t> aid;
								if (auto bit = var_bind.find(sv);
								    bit != var_bind.end()
								    && bit->second.kind != KernelIrVarKind::Aux)
								{
									if (bit->second.kind == KernelIrVarKind::Value)
									{
										if (auto sit = st.val_spec_atom.find(bit->second.ir_id);
										    sit != st.val_spec_atom.end())
											aid = sit->second;
									}
									if (!aid)
										aid = FindAtom(
											AtomKey{bit->second.kind, bit->second.ir_id});
								}
								if (!aid)
								{
									mapped = false;
									break;
								}
								ac.terms.emplace_back(*aid, k);
							}
							if (mapped
							    && AtomLinearEntailedCached(
									   st, ac, st_entail_ctx, st_entail_epoch))
								continue;
						}
						// Sound existential witnessing for remaining unbound `Aux` variables
						// (e.g. intermediate `SpecCall` terms created inside lemma postconditions
						// like `choose_bounded(r + 1, k, cap)` that have no local `ValueId` in
						// the caller): exhibit ONE consistent injection `sigma: unbound_aux ->
						// active SpecTerm atom` under which EVERY `used_base` constraint is
						// independently entailed by `st`!
						bool grounded_via_spec = false;
						if (!st.spec_atoms.empty())
						{
							std::vector<std::uint32_t> rem_aux;
							for (std::uint32_t bcid: used_base)
							{
								if (bcid >= w.farkas.base_constraints.size()
								    || def_constraint_ids.count(bcid) != 0)
									continue;
								KernelLinearConstraint snc;
								if (!subst_aux_constraint(w.farkas.base_constraints[bcid], snc))
									continue;
								for (const auto& [v, k]: snc.terms)
									if (k != 0 && !is_bound_ir_var(v)
									    && std::find(rem_aux.begin(), rem_aux.end(), v)
									           == rem_aux.end())
										rem_aux.push_back(v);
							}
							std::vector<std::uint32_t> cand_specs;
							for (std::uint32_t sa: st.spec_atoms)
								if (atom_to_smt_var.count(sa) == 0 && cand_specs.size() < 24)
									cand_specs.push_back(sa);
							if (!rem_aux.empty() && rem_aux.size() <= 4 && !cand_specs.empty())
							{
								// Map each bound SMT var back to its canonical IR AtomId.
								std::unordered_map<std::uint32_t, std::uint32_t> sv_to_atom;
								for (const auto& [aid, sv]: atom_to_smt_var)
									sv_to_atom.emplace(sv, aid);
								std::vector<KernelLinearConstraint> check_cons;
								bool                                all_ok = true;
								for (std::uint32_t bcid: used_base)
								{
									if (bcid >= w.farkas.base_constraints.size()
									    || def_constraint_ids.count(bcid) != 0)
										continue;
									KernelLinearConstraint snc;
									if (!subst_aux_constraint(
											w.farkas.base_constraints[bcid], snc))
									{
										all_ok = false;
										break;
									}
									if (snc.terms.empty())
									{
										if (snc.rhs < 0 && !(prop_val && *prop_val))
										{
											all_ok = false;
											break;
										}
										continue;
									}
									if (!is_entailed_by_ir(snc))
										check_cons.push_back(std::move(snc));
								}
								if (all_ok && !check_cons.empty())
								{
									std::unordered_map<std::uint32_t, std::uint32_t> sigma;
									std::unordered_set<std::uint32_t>                used_specs;
									auto check_ready_cons = [&]() -> bool
									{
										for (const auto& cc: check_cons)
										{
											KernelLinearConstraint ac;
											ac.rhs     = cc.rhs;
											bool ready = true;
											for (const auto& [v, k]: cc.terms)
											{
												if (auto sit = sigma.find(v); sit != sigma.end())
													ac.terms.emplace_back(sit->second, k);
												else if (auto ait = sv_to_atom.find(v);
												         ait != sv_to_atom.end())
													ac.terms.emplace_back(ait->second, k);
												else
												{
													ready = false;
													break;
												}
											}
											if (ready
											    && !AtomLinearEntailedCached(
													   st, ac, st_entail_ctx, st_entail_epoch))
												return false;
										}
										return true;
									};
									auto search_sigma = [&](const auto& self,
									                        std::size_t idx) -> bool
									{
										if (idx == rem_aux.size())
											return check_ready_cons();
										const std::uint32_t va = rem_aux[idx];
										for (std::uint32_t sa: cand_specs)
										{
											if (used_specs.count(sa) != 0)
												continue;
											sigma[va] = sa;
											used_specs.insert(sa);
											if (check_ready_cons() && self(self, idx + 1))
												return true;
											used_specs.erase(sa);
											sigma.erase(va);
										}
										return false;
									};
									if (search_sigma(search_sigma, 0))
										grounded_via_spec = true;
								}
							}
						}
						if (grounded_via_spec)
							break;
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

			struct PureEvalVal
			{
				enum class Kind : std::uint8_t
				{
					Invalid,
					Int,
					Float,
				};
				Kind          kind = Kind::Invalid;
				KernelInt128  iv   = 0;
				double        fv   = 0.0;
				std::uint32_t fbw  = 64;
			};
			struct PureMemoKey
			{
				std::uint32_t              fn_id = 0;
				std::vector<std::uint64_t> words;
				bool operator==(const PureMemoKey& o) const
				{
					return fn_id == o.fn_id && words == o.words;
				}
			};
			struct PureMemoKeyHash
			{
				std::size_t operator()(const PureMemoKey& k) const
				{
					std::uint64_t h = kFnvOffset;
					HashU32(h, k.fn_id);
					for (std::uint64_t w: k.words)
					{
						h ^= w;
						h *= kFnvPrime;
					}
					return static_cast<std::size_t>(h);
				}
			};
			mutable std::unordered_map<std::uint32_t, bool> m_pure_fn_cache;
			mutable std::unordered_map<PureMemoKey, PureEvalVal, PureMemoKeyHash> m_pure_memo;
			std::unordered_set<std::uint32_t> m_mutated_places;

			struct SpecTermKey
			{
				std::uint32_t           callee_fn = 0;
				std::vector<LinearForm> args;
			};
			mutable std::vector<SpecTermKey> m_spec_terms;

			struct ElemTermKey
			{
				std::uint32_t seq_place = 0;
				std::uint64_t ver       = 0;
				LinearForm    idx_lf;
			};
			mutable std::vector<ElemTermKey> m_elem_terms;

			struct IteTermKey
			{
				KernelLinearConstraint guard_le;
				LinearForm             then_lf;
				LinearForm             else_lf;
			};
			mutable std::vector<IteTermKey> m_ite_terms;

			static constexpr std::uint32_t kElemAtomTag = 0x40000000u;
			static constexpr std::uint32_t kIteAtomTag  = 0x80000000u;

			static LinearForm NormalizeLinearForm(const LinearForm& in)
			{
				LinearForm out;
				out.valid    = in.valid;
				out.constant = in.constant;
				if (!in.valid)
					return out;
				std::unordered_map<std::uint32_t, KernelInt128> acc;
				for (const auto& [aid, c]: in.terms)
				{
					if (c == 0)
						continue;
					KernelInt128 s = 0;
					if (!CheckedAdd128(acc[aid], c, s))
					{
						out.valid = false;
						return out;
					}
					acc[aid] = s;
				}
				for (const auto& [aid, c]: acc)
					if (c != 0)
						out.terms.emplace_back(aid, c);
				std::sort(out.terms.begin(), out.terms.end());
				return out;
			}

			static bool LinearFormEqual(const LinearForm& a, const LinearForm& b)
			{
				return a.valid == b.valid && a.constant == b.constant && a.terms == b.terms;
			}

			bool IsSpecAtom(std::uint32_t aid) const
			{
				return aid < m_atoms.size() && m_atoms[aid].kind == KernelIrVarKind::Aux
				    && m_atoms[aid].id < kElemAtomTag && m_atoms[aid].id < m_spec_terms.size();
			}

			bool IsElemAtom(std::uint32_t aid) const
			{
				return aid < m_atoms.size() && m_atoms[aid].kind == KernelIrVarKind::Aux
				    && m_atoms[aid].id >= kElemAtomTag && m_atoms[aid].id < kIteAtomTag
				    && (m_atoms[aid].id - kElemAtomTag) < m_elem_terms.size();
			}

			bool IsIteAtom(std::uint32_t aid) const
			{
				return aid < m_atoms.size() && m_atoms[aid].kind == KernelIrVarKind::Aux
				    && m_atoms[aid].id >= kIteAtomTag
				    && (m_atoms[aid].id - kIteAtomTag) < m_ite_terms.size();
			}

			std::uint32_t InternElemTerm(
				std::uint32_t seq_place,
				std::uint64_t ver,
				LinearForm    idx_lf
			) const
			{
				idx_lf = NormalizeLinearForm(idx_lf);
				for (std::size_t i = 0; i < m_elem_terms.size(); ++i)
				{
					const auto& ex = m_elem_terms[i];
					if (ex.seq_place == seq_place && ex.ver == ver
					    && LinearFormEqual(ex.idx_lf, idx_lf))
						return InternAtom(AtomKey{
							KernelIrVarKind::Aux,
							kElemAtomTag | static_cast<std::uint32_t>(i)});
				}
				const std::uint32_t idx = static_cast<std::uint32_t>(m_elem_terms.size());
				m_elem_terms.push_back(ElemTermKey{seq_place, ver, std::move(idx_lf)});
				return InternAtom(AtomKey{KernelIrVarKind::Aux, kElemAtomTag | idx});
			}

			std::uint32_t InternIteTerm(
				KernelLinearConstraint guard_le,
				LinearForm             then_lf,
				LinearForm             else_lf
			) const
			{
				guard_le = NormalizeLinearConstraint(guard_le);
				then_lf  = NormalizeLinearForm(then_lf);
				else_lf  = NormalizeLinearForm(else_lf);
				for (std::size_t i = 0; i < m_ite_terms.size(); ++i)
				{
					const auto& ex = m_ite_terms[i];
					if (LinearConstraintEqual(ex.guard_le, guard_le)
					    && LinearFormEqual(ex.then_lf, then_lf)
					    && LinearFormEqual(ex.else_lf, else_lf))
						return InternAtom(AtomKey{
							KernelIrVarKind::Aux,
							kIteAtomTag | static_cast<std::uint32_t>(i)});
				}
				const std::uint32_t idx = static_cast<std::uint32_t>(m_ite_terms.size());
				m_ite_terms.push_back(
					IteTermKey{std::move(guard_le), std::move(then_lf), std::move(else_lf)});
				return InternAtom(AtomKey{KernelIrVarKind::Aux, kIteAtomTag | idx});
			}

			static bool NegateLinearCon(
				const KernelLinearConstraint& in,
				KernelLinearConstraint&       out
			)
			{
				const auto nc = NormalizeLinearConstraint(in);
				out.terms.clear();
				out.terms.reserve(nc.terms.size());
				for (const auto& [v, c]: nc.terms)
				{
					KernelInt128 neg = 0;
					if (!CheckedNeg128(c, neg))
						return false;
					out.terms.emplace_back(v, neg);
				}
				KernelInt128 nr = 0;
				if (!CheckedNeg128(nc.rhs, nr) || !CheckedSub128(nr, 1, out.rhs))
					return false;
				out = NormalizeLinearConstraint(out);
				return true;
			}

			bool AtomUsesPlace(
				std::uint32_t aid,
				std::uint32_t pid,
				unsigned      depth = 0
			) const
			{
				if (depth > 8 || aid >= m_atoms.size())
					return false;
				const AtomKey& ak = m_atoms[aid];
				if ((ak.kind == KernelIrVarKind::Place
				     || ak.kind == KernelIrVarKind::PlaceLength)
				    && ak.id == pid)
					return true;
				if (IsSpecAtom(aid))
					return SpecTermUsesPlace(aid, pid, depth + 1);
				if (IsElemAtom(aid))
				{
					const auto& ek = m_elem_terms[ak.id - kElemAtomTag];
					if (ek.seq_place == pid)
						return true;
					for (const auto& [sub, c]: ek.idx_lf.terms)
						if (c != 0 && AtomUsesPlace(sub, pid, depth + 1))
							return true;
					return false;
				}
				if (IsIteAtom(aid))
				{
					const auto& ik = m_ite_terms[ak.id - kIteAtomTag];
					for (const auto& [sub, c]: ik.guard_le.terms)
						if (c != 0 && AtomUsesPlace(sub, pid, depth + 1))
							return true;
					for (const auto& [sub, c]: ik.then_lf.terms)
						if (c != 0 && AtomUsesPlace(sub, pid, depth + 1))
							return true;
					for (const auto& [sub, c]: ik.else_lf.terms)
						if (c != 0 && AtomUsesPlace(sub, pid, depth + 1))
							return true;
					return false;
				}
				return false;
			}

			bool LinearFormUsesPlace(const LinearForm& lf, std::uint32_t pid) const
			{
				for (const auto& [aid, c]: lf.terms)
					if (c != 0 && AtomUsesPlace(aid, pid, 0))
						return true;
				return false;
			}

			// Exact bijective affine substitution `p_aid -> p_aid + shift` inside atoms,
			// LinearForms, and constraints (used when `p_new = p_old + delta` so `p_old =
			// p_new - delta`, with `shift = -delta`).
			bool ShiftAtomId(
				std::uint32_t  aid,
				std::uint32_t  p_aid,
				KernelInt128   shift,
				std::uint32_t& out_aid,
				unsigned       depth = 0
			) const
			{
				out_aid = aid;
				if (depth > 8 || aid >= m_atoms.size())
					return true;
				if (IsSpecAtom(aid))
				{
					const SpecTermKey sk = m_spec_terms[m_atoms[aid].id];
					std::vector<LinearForm> nargs;
					nargs.reserve(sk.args.size());
					bool changed = false;
					for (const LinearForm& a: sk.args)
					{
						LinearForm na = ShiftLinearForm(a, p_aid, shift, depth + 1);
						if (!na.valid)
							return false;
						if (!LinearFormEqual(na, a))
							changed = true;
						nargs.push_back(std::move(na));
					}
					if (changed)
						out_aid = InternSpecTerm(FunctionId::FromIndex(sk.callee_fn), std::move(nargs));
					return true;
				}
				if (IsElemAtom(aid))
				{
					const ElemTermKey ek = m_elem_terms[m_atoms[aid].id - kElemAtomTag];
					LinearForm        ni = ShiftLinearForm(ek.idx_lf, p_aid, shift, depth + 1);
					if (!ni.valid)
						return false;
					if (!LinearFormEqual(ni, ek.idx_lf))
						out_aid = InternElemTerm(ek.seq_place, ek.ver, std::move(ni));
					return true;
				}
				if (IsIteAtom(aid))
				{
					const IteTermKey ik = m_ite_terms[m_atoms[aid].id - kIteAtomTag];
					KernelLinearConstraint ng;
					if (!ShiftLinearCon(ik.guard_le, p_aid, shift, ng, depth + 1))
						return false;
					LinearForm nt = ShiftLinearForm(ik.then_lf, p_aid, shift, depth + 1);
					LinearForm ne = ShiftLinearForm(ik.else_lf, p_aid, shift, depth + 1);
					if (!nt.valid || !ne.valid)
						return false;
					if (!LinearConstraintEqual(ng, ik.guard_le) || !LinearFormEqual(nt, ik.then_lf)
					    || !LinearFormEqual(ne, ik.else_lf))
						out_aid = InternIteTerm(std::move(ng), std::move(nt), std::move(ne));
					return true;
				}
				return true;
			}

			LinearForm ShiftLinearForm(
				const LinearForm& lf,
				std::uint32_t     p_aid,
				KernelInt128      shift,
				unsigned          depth = 0
			) const
			{
				LinearForm out;
				if (!lf.valid || depth > 8)
					return out;
				out.valid    = true;
				out.constant = lf.constant;
				for (const auto& [aid, c]: lf.terms)
				{
					if (c == 0)
						continue;
					if (aid == p_aid)
					{
						KernelInt128 prod = 0;
						KernelInt128 nc   = 0;
						if (!CheckedMul128(c, shift, prod)
						    || !CheckedAdd128(out.constant, prod, nc))
						{
							out.valid = false;
							return out;
						}
						out.constant = nc;
						out.terms.emplace_back(aid, c);
					}
					else
					{
						std::uint32_t naid = aid;
						if (!ShiftAtomId(aid, p_aid, shift, naid, depth + 1))
						{
							out.valid = false;
							return out;
						}
						out.terms.emplace_back(naid, c);
					}
				}
				return NormalizeLinearForm(out);
			}

			bool ShiftLinearCon(
				const KernelLinearConstraint& c,
				std::uint32_t                 p_aid,
				KernelInt128                  shift,
				KernelLinearConstraint&       out,
				unsigned                      depth = 0
			) const
			{
				if (depth > 8)
					return false;
				out.terms.clear();
				out.rhs = c.rhs;
				for (const auto& [aid, coeff]: c.terms)
				{
					if (coeff == 0)
						continue;
					if (aid == p_aid)
					{
						// `coeff * (p + shift) + rest <= rhs` <=> `coeff * p + rest <= rhs - coeff * shift`
						KernelInt128 prod = 0;
						KernelInt128 nr   = 0;
						if (!CheckedMul128(coeff, shift, prod)
						    || !CheckedSub128(out.rhs, prod, nr))
							return false;
						out.rhs = nr;
						out.terms.emplace_back(aid, coeff);
					}
					else
					{
						std::uint32_t naid = aid;
						if (!ShiftAtomId(aid, p_aid, shift, naid, depth + 1))
							return false;
						out.terms.emplace_back(naid, coeff);
					}
				}
				out = NormalizeLinearConstraint(out);
				return true;
			}

			bool ForallSubBlockUsesPlace(std::uint32_t forall_inst_idx, std::uint32_t pid) const
			{
				if (forall_inst_idx >= m_fn.instructions.size())
					return true;
				const auto& fi = m_fn.instructions[forall_inst_idx];
				if (fi.operation != VerificationOperation::Forall || !fi.sub_block.IsValid()
				    || fi.sub_block.value >= m_fn.blocks.size())
					return true;
				if (fi.place.IsValid() && fi.place.value == pid)
					return false;
				std::unordered_set<std::uint32_t> vis;
				std::vector<std::uint32_t>        work{fi.sub_block.value};
				while (!work.empty() && vis.size() < 24)
				{
					const std::uint32_t b = work.back();
					work.pop_back();
					if (!vis.insert(b).second || b >= m_fn.blocks.size())
						continue;
					for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
					{
						if (iid.value >= m_fn.instructions.size())
							break;
						const auto& ins = m_fn.instructions[iid.value];
						if (ins.place.IsValid() && ins.place.value == pid)
							return true;
						iid = ins.next;
					}
					const auto& term = m_fn.blocks[b].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t ei = term.first_edge + e;
						if (ei < m_fn.edges.size() && m_fn.edges[ei].to.IsValid())
							work.push_back(m_fn.edges[ei].to.value);
					}
				}
				return false;
			}

			struct ForallBodyPred
			{
				bool                  valid     = false;
				VerificationOperation op        = VerificationOperation::Equal;
				LinearForm            lhs;
				LinearForm            rhs;
				std::uint32_t         seq_place = ~0u;
				std::vector<std::uint32_t> elem_atoms;
				std::vector<std::uint32_t> spec_atoms;
				std::vector<std::uint32_t> ite_atoms;
			};

			ForallBodyPred EvalForallBodyToAtoms(
				std::uint32_t                                        forall_inst_idx,
				const LinearForm&                                    idx_lf,
				const FlatSortedMap<std::uint32_t, std::uint64_t>&   snap_array_ver,
				const std::unordered_map<std::uint32_t, LinearForm>& place_subst,
				IrState&                                             st
			) const
			{
				ForallBodyPred res;
				if (!idx_lf.valid || forall_inst_idx >= m_fn.instructions.size())
					return res;
				const auto& fi = m_fn.instructions[forall_inst_idx];
				if (fi.operation != VerificationOperation::Forall || !fi.sub_block.IsValid()
				    || fi.sub_block.value >= m_fn.blocks.size() || !fi.place.IsValid())
					return res;
				const std::uint32_t var_place = fi.place.value;

				// Collect reachable sub-blocks in BFS order (acyclic, <= 16 blocks).
				std::vector<std::uint32_t>        blocks;
				std::unordered_set<std::uint32_t> bset;
				blocks.push_back(fi.sub_block.value);
				bset.insert(fi.sub_block.value);
				for (std::size_t bi = 0; bi < blocks.size() && blocks.size() < 16; ++bi)
				{
					const auto& term = m_fn.blocks[blocks[bi]].terminator;
					for (std::uint32_t e = 0; e < term.edge_count; ++e)
					{
						const std::uint32_t ei = term.first_edge + e;
						if (ei < m_fn.edges.size() && m_fn.edges[ei].to.IsValid()
						    && m_fn.edges[ei].to.value < m_fn.blocks.size()
						    && bset.insert(m_fn.edges[ei].to.value).second)
							blocks.push_back(m_fn.edges[ei].to.value);
					}
				}
				std::unordered_map<std::uint32_t, LinearForm> val_lf;
				auto eval_v = [&](const auto& self, ValueId v, unsigned depth) -> LinearForm
				{
					LinearForm out;
					if (depth > 16 || !v.IsValid() || v.value >= m_fn.values.size())
						return out;
					if (auto it = val_lf.find(v.value); it != val_lf.end())
						return it->second;
					const InstructionId did = m_fn.values[v.value].definition;
					if (!did.IsValid() || did.value >= m_fn.instructions.size())
						return out;
					const auto& ins = m_fn.instructions[did.value];
					auto iop = [&](std::uint32_t i) -> ValueId
					{
						return (i < ins.operand_count && ins.first_operand + i < m_fn.operands.size())
						         ? m_fn.operands[ins.first_operand + i]
						         : ValueId::Invalid();
					};
					switch (ins.operation)
					{
						case VerificationOperation::IntegerConstant:
							out.valid    = true;
							out.constant = ins.immediate_negative
							                 ? -static_cast<KernelInt128>(ins.immediate)
							                 : static_cast<KernelInt128>(ins.immediate);
							break;
						case VerificationOperation::BoolConstant:
							out.valid    = true;
							out.constant = ins.immediate != 0 ? 1 : 0;
							break;
						case VerificationOperation::Declassify:
							out = self(self, iop(0), depth + 1);
							break;
						case VerificationOperation::Convert:
							if (!ins.in_wrapping && ins.type.IsValid()
							    && ins.type.value < m_module.types.size()
							    && m_module.types[ins.type.value].kind != VerificationTypeKind::Bool)
								out = self(self, iop(0), depth + 1);
							break;
						case VerificationOperation::Load:
						case VerificationOperation::Parameter:
							if (ins.place.IsValid())
							{
								if (ins.place.value == var_place)
									out = NormalizeLinearForm(idx_lf);
								else if (auto sit = place_subst.find(ins.place.value);
								         sit != place_subst.end())
									out = NormalizeLinearForm(sit->second);
								else
								{
									const std::uint32_t cp =
										CanonicalPlace(ins.place.value, st);
									out.valid = true;
									out.terms = {{InternAtom(AtomKey{KernelIrVarKind::Place, cp}), 1}};
								}
							}
							break;
						case VerificationOperation::Index:
							{
								std::uint32_t sp = ~0u;
								if (ins.place.IsValid())
									sp = ins.place.value;
								else
								{
									const ValueId sv = iop(0);
									if (sv.IsValid() && sv.value < m_fn.values.size())
									{
										const InstructionId sd = m_fn.values[sv.value].definition;
										if (sd.IsValid() && sd.value < m_fn.instructions.size()
										    && m_fn.instructions[sd.value].place.IsValid())
											sp = m_fn.instructions[sd.value].place.value;
									}
								}
								LinearForm iv = self(self, iop(1), depth + 1);
								if (sp != ~0u && iv.valid)
								{
									const auto vit = snap_array_ver.find(sp);
									const std::uint64_t ver =
										vit != snap_array_ver.end() ? vit->second : 0ULL;
									const std::uint32_t eaid =
										InternElemTerm(sp, ver, std::move(iv));
									if (res.seq_place == ~0u)
										res.seq_place = sp;
									if (std::find(res.elem_atoms.begin(), res.elem_atoms.end(), eaid)
									    == res.elem_atoms.end())
										res.elem_atoms.push_back(eaid);
									out.valid = true;
									out.terms = {{eaid, 1}};
								}
								break;
							}
						case VerificationOperation::CheckedNegate:
							{
								LinearForm a = self(self, iop(0), depth + 1);
								KernelInt128 nc = 0;
								if (a.valid && CheckedNeg128(a.constant, nc))
								{
									a.constant = nc;
									bool ok    = true;
									for (auto& [aid, c]: a.terms)
										if (!CheckedNeg128(c, c))
											ok = false;
									if (ok)
										out = NormalizeLinearForm(a);
								}
								break;
							}
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
							{
								LinearForm a = self(self, iop(0), depth + 1);
								LinearForm b = self(self, iop(1), depth + 1);
								const bool is_sub =
									ins.operation == VerificationOperation::CheckedSubtract;
								KernelInt128 csum = 0;
								if (a.valid && b.valid
								    && (is_sub ? CheckedSub128(a.constant, b.constant, csum)
								               : CheckedAdd128(a.constant, b.constant, csum)))
								{
									a.constant = csum;
									bool ok    = true;
									for (const auto& [aid, c]: b.terms)
									{
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
										{
											ok = false;
											break;
										}
										a.terms.emplace_back(aid, sc);
									}
									if (ok)
										out = NormalizeLinearForm(a);
								}
								break;
							}
						case VerificationOperation::CheckedMultiply:
							{
								LinearForm a = self(self, iop(0), depth + 1);
								LinearForm b = self(self, iop(1), depth + 1);
								if (a.valid && b.valid)
								{
									if (a.terms.empty())
										std::swap(a, b);
									if (b.terms.empty())
									{
										KernelInt128 nc = 0;
										bool ok = CheckedMul128(a.constant, b.constant, nc);
										a.constant = nc;
										for (auto& [aid, c]: a.terms)
											if (!CheckedMul128(c, b.constant, c))
												ok = false;
										if (ok)
											out = NormalizeLinearForm(a);
									}
								}
								break;
							}
						case VerificationOperation::SpecCall:
							if (ins.callee.IsValid()
							    && ins.callee.value < m_module.functions.size())
							{
								std::vector<LinearForm> sargs;
								bool                    all_ok = true;
								for (std::uint32_t k = 0; k < ins.operand_count; ++k)
								{
									LinearForm sa = self(self, iop(k), depth + 1);
									if (!sa.valid)
									{
										all_ok = false;
										break;
									}
									sargs.push_back(std::move(sa));
								}
								if (all_ok)
								{
									const std::uint32_t sid =
										InternSpecTerm(ins.callee, std::move(sargs));
									RegisterSpecAtom(st, sid);
									if (std::find(res.spec_atoms.begin(), res.spec_atoms.end(), sid)
									    == res.spec_atoms.end())
										res.spec_atoms.push_back(sid);
									out.valid = true;
									out.terms = {{sid, 1}};
								}
							}
							break;
						case VerificationOperation::Phi:
							if (ins.phi_input_count == 2
							    && ins.first_phi_input + 1 < m_fn.phi_inputs.size())
							{
								const auto& in0 = m_fn.phi_inputs[ins.first_phi_input];
								const auto& in1 = m_fn.phi_inputs[ins.first_phi_input + 1];
								auto find_br = [&](BlockId b, BlockId& from,
								                   VerificationEdgeKind& ek) -> bool
								{
									for (const VerificationEdge& e: m_fn.edges)
										if (e.to == b
										    && (e.kind == VerificationEdgeKind::True
										        || e.kind == VerificationEdgeKind::False))
										{
											from = e.from;
											ek   = e.kind;
											return true;
										}
									return false;
								};
								BlockId              f0, f1;
								VerificationEdgeKind k0 = VerificationEdgeKind::Normal;
								VerificationEdgeKind k1 = VerificationEdgeKind::Normal;
								if (find_br(in0.predecessor, f0, k0)
								    && find_br(in1.predecessor, f1, k1) && f0 == f1 && k0 != k1
								    && f0.IsValid() && f0.value < m_fn.blocks.size())
								{
									const ValueId bcond = m_fn.blocks[f0.value].terminator.value;
									const ValueId vt =
										(k0 == VerificationEdgeKind::True) ? in0.value : in1.value;
									const ValueId vf =
										(k0 == VerificationEdgeKind::True) ? in1.value : in0.value;
									if (bcond.IsValid() && bcond.value < m_fn.values.size())
									{
										const InstructionId cd = m_fn.values[bcond.value].definition;
										if (cd.IsValid() && cd.value < m_fn.instructions.size())
										{
											const auto& ci = m_fn.instructions[cd.value];
											if (ci.operand_count == 2
											    && ci.first_operand + 1 < m_fn.operands.size())
											{
												LinearForm gl = self(
													self, m_fn.operands[ci.first_operand],
													depth + 1);
												LinearForm gr = self(
													self, m_fn.operands[ci.first_operand + 1],
													depth + 1);
												KernelLinearConstraint g_le;
												bool                   g_ok = false;
												if (gl.valid && gr.valid)
												{
													if (ci.operation == VerificationOperation::LessEqual)
														g_ok = MakeDiffLe(gl, gr, 0, g_le);
													else if (ci.operation == VerificationOperation::Less)
														g_ok = MakeDiffLe(gl, gr, -1, g_le);
													else if (ci.operation == VerificationOperation::GreaterEqual)
														g_ok = MakeDiffLe(gr, gl, 0, g_le);
													else if (ci.operation == VerificationOperation::Greater)
														g_ok = MakeDiffLe(gr, gl, -1, g_le);
												}
												if (g_ok)
												{
													g_le = NormalizeLinearConstraint(g_le);
													KernelLinearConstraint ng_le;
													const bool has_ng = NegateLinearCon(g_le, ng_le);
													if (AtomLinearEntailed(st, g_le))
														out = self(self, vt, depth + 1);
													else if (has_ng && AtomLinearEntailed(st, ng_le))
														out = self(self, vf, depth + 1);
													else
													{
														LinearForm tl = self(self, vt, depth + 1);
														LinearForm fl = self(self, vf, depth + 1);
														if (tl.valid && fl.valid)
														{
															const std::uint32_t iaid =
																InternIteTerm(g_le, tl, fl);
															if (std::find(
																	res.ite_atoms.begin(),
																	res.ite_atoms.end(), iaid)
															    == res.ite_atoms.end())
																res.ite_atoms.push_back(iaid);
															out.valid = true;
															out.terms = {{iaid, 1}};
														}
													}
												}
											}
										}
									}
								}
							}
							break;
						default: break;
					}
					val_lf[v.value] = out;
					return out;
				};

				for (std::uint32_t b: blocks)
				{
					for (InstructionId iid = m_fn.blocks[b].first_instruction; iid.IsValid();)
					{
						if (iid.value >= m_fn.instructions.size())
							break;
						const auto& ins = m_fn.instructions[iid.value];
						if (ins.operation == VerificationOperation::EnsuresClause
						    && ins.operand_count == 1 && ins.first_operand < m_fn.operands.size())
						{
							const ValueId pv = m_fn.operands[ins.first_operand];
							if (pv.IsValid() && pv.value < m_fn.values.size())
							{
								const InstructionId pd = m_fn.values[pv.value].definition;
								if (pd.IsValid() && pd.value < m_fn.instructions.size())
								{
									const auto& pi = m_fn.instructions[pd.value];
									if ((pi.operation == VerificationOperation::Equal
									     || pi.operation == VerificationOperation::LessEqual
									     || pi.operation == VerificationOperation::Less
									     || pi.operation == VerificationOperation::GreaterEqual
									     || pi.operation == VerificationOperation::Greater)
									    && pi.operand_count == 2
									    && pi.first_operand + 1 < m_fn.operands.size())
									{
										LinearForm l =
											eval_v(eval_v, m_fn.operands[pi.first_operand], 0);
										LinearForm r =
											eval_v(eval_v, m_fn.operands[pi.first_operand + 1], 0);
										if (l.valid && r.valid)
										{
											res.valid = true;
											res.op    = pi.operation;
											res.lhs   = NormalizeLinearForm(l);
											res.rhs   = NormalizeLinearForm(r);
											return res;
										}
									}
								}
							}
						}
						iid = ins.next;
					}
				}
				return res;
			}

			struct EqImpliesRule
			{
				// `(OR_i (guards[i].first == guards[i].second)) => conseq`
				std::vector<std::pair<LinearForm, LinearForm>> guards;
				std::vector<KernelLinearConstraint>            conseq;
			};

			// Extract sound guarded base cases directly from a pure callee's entry
			// conditional `if (e1 == e2 || e3 == e4) return const;` (verifying any entry
			// `Assume` holds under each guard or in `st`).
			void CollectGuardedSpecBaseCases(
				std::uint32_t               spec_aid,
				const IrState&              st,
				std::vector<EqImpliesRule>& out_rules
			) const
			{
				if (!IsSpecAtom(spec_aid))
					return;
				const SpecTermKey& sk = m_spec_terms[m_atoms[spec_aid].id];
				if (sk.callee_fn >= m_module.functions.size())
					return;
				const auto& callee = m_module.functions[sk.callee_fn];
				if ((!callee.is_spec && callee.is_imported) || callee.is_extern
				    || !callee.entry.IsValid() || callee.entry.value >= callee.blocks.size())
					return;
				// Reject functions with side effects (only pure spec functions).
				for (const auto& ef: callee.effects)
					if (ef.kind == VerificationEffectKind::WriteRegion
					    || ef.kind == VerificationEffectKind::UnknownWrite
					    || ef.kind == VerificationEffectKind::Observable)
						return;

				std::unordered_map<std::uint32_t, LinearForm> param_lf;
				std::uint32_t                                 pi = 0;
				for (const VerificationSymbol& sym: callee.symbols)
				{
					if (sym.kind == VerificationSymbolKind::Parameter && pi < sk.args.size())
					{
						if (sym.place.IsValid())
							param_lf[sym.place.value] = sk.args[pi];
						++pi;
					}
				}
				auto eval_c = [&](const auto& self, ValueId v, unsigned depth) -> LinearForm
				{
					LinearForm out;
					if (depth > 12 || !v.IsValid() || v.value >= callee.values.size())
						return out;
					const InstructionId did = callee.values[v.value].definition;
					if (!did.IsValid() || did.value >= callee.instructions.size())
						return out;
					const auto& ins = callee.instructions[did.value];
					auto cop = [&](std::uint32_t i) -> ValueId
					{
						return (i < ins.operand_count && ins.first_operand + i < callee.operands.size())
						         ? callee.operands[ins.first_operand + i]
						         : ValueId::Invalid();
					};
					switch (ins.operation)
					{
						case VerificationOperation::IntegerConstant:
							out.valid    = true;
							out.constant = ins.immediate_negative
							                 ? -static_cast<KernelInt128>(ins.immediate)
							                 : static_cast<KernelInt128>(ins.immediate);
							return out;
						case VerificationOperation::Parameter:
						case VerificationOperation::Load:
							if (ins.place.IsValid())
								if (auto it = param_lf.find(ins.place.value); it != param_lf.end())
									return it->second;
							return out;
						case VerificationOperation::Declassify:
							return self(self, cop(0), depth + 1);
						case VerificationOperation::Convert:
							if (!ins.in_wrapping && ins.type.IsValid()
							    && ins.type.value < m_module.types.size()
							    && m_module.types[ins.type.value].kind != VerificationTypeKind::Bool)
								return self(self, cop(0), depth + 1);
							return out;
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
							{
								LinearForm a = self(self, cop(0), depth + 1);
								LinearForm b = self(self, cop(1), depth + 1);
								const bool is_sub =
									ins.operation == VerificationOperation::CheckedSubtract;
								KernelInt128 cs = 0;
								if (a.valid && b.valid
								    && (is_sub ? CheckedSub128(a.constant, b.constant, cs)
								               : CheckedAdd128(a.constant, b.constant, cs)))
								{
									a.constant = cs;
									for (const auto& [aid, c]: b.terms)
									{
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
											return LinearForm{};
										a.terms.emplace_back(aid, sc);
									}
									return NormalizeLinearForm(a);
								}
								return out;
							}
						default: return out;
					}
				};
				// Walk entry block (supporting short-circuit `||` merge into `if (cond) return c;`).
				const std::uint32_t eb = callee.entry.value;
				// Soundness: reject if ANY block outside `eb` contains an `Assume` (e.g.
				// short-circuit `requires` lowered across blocks) or if any inspected block
				// mutates a place via non-Parameter `Store` or calls another function!
				for (std::size_t bi = 0; bi < callee.blocks.size(); ++bi)
				{
					if (bi == eb)
						continue;
					for (InstructionId iid = callee.blocks[bi].first_instruction;
					     iid.IsValid() && iid.value < callee.instructions.size();
					     iid = callee.instructions[iid.value].next)
						if (callee.instructions[iid.value].operation == VerificationOperation::Assume)
							return;
				}
				auto block_is_pure_no_mutation = [&](std::uint32_t b, bool allow_param_init_and_assume) -> bool
				{
					if (b >= callee.blocks.size())
						return false;
					for (InstructionId iid = callee.blocks[b].first_instruction;
					     iid.IsValid() && iid.value < callee.instructions.size();
					     iid = callee.instructions[iid.value].next)
					{
						const auto& ins = callee.instructions[iid.value];
						if (ins.operation == VerificationOperation::Assume)
						{
							if (!allow_param_init_and_assume)
								return false;
							continue;
						}
						if (ins.operation == VerificationOperation::Store)
						{
							if (ins.operand_count != 1 || !ins.place.IsValid()
							    || ins.first_operand >= callee.operands.size())
								return false;
							// Stores to non-parameter local temporaries (e.g. `decreases`
							// snapshots) cannot affect `param_lf` (eval_c only reads `param_lf`).
							if (param_lf.count(ins.place.value) == 0)
								continue;
							if (!allow_param_init_and_assume)
								return false;
							const ValueId sv = callee.operands[ins.first_operand];
							if (!sv.IsValid() || sv.value >= callee.values.size())
								return false;
							const InstructionId sd = callee.values[sv.value].definition;
							if (!sd.IsValid() || sd.value >= callee.instructions.size()
							    || callee.instructions[sd.value].operation
							           != VerificationOperation::Parameter)
								return false;
							continue;
						}
						if (ins.operation == VerificationOperation::WideStore
						    || ins.operation == VerificationOperation::VectorStore
						    || ins.operation == VerificationOperation::AllocateAutomatic
						    || ins.operation == VerificationOperation::Call
						    || ins.operation == VerificationOperation::LemmaCall)
							return false;
					}
					return true;
				};
				if (!block_is_pure_no_mutation(eb, true))
					return;
				// Verify every `Assume` in entry block holds in `st` (or under each guard below).
				std::vector<ValueId> entry_assumes;
				for (InstructionId iid = callee.blocks[eb].first_instruction; iid.IsValid();)
				{
					if (iid.value >= callee.instructions.size())
						break;
					const auto& ins = callee.instructions[iid.value];
					if (ins.operation == VerificationOperation::Assume && ins.operand_count == 1
					    && ins.first_operand < callee.operands.size())
						entry_assumes.push_back(callee.operands[ins.first_operand]);
					iid = ins.next;
				}
				const auto& eterm = callee.blocks[eb].terminator;
				if (eterm.kind != VerificationTerminatorKind::Branch || !eterm.value.IsValid())
					return;
				auto extract_eq = [&](ValueId cv, LinearForm& a, LinearForm& b) -> bool
				{
					if (!cv.IsValid() || cv.value >= callee.values.size())
						return false;
					const InstructionId cd = callee.values[cv.value].definition;
					if (!cd.IsValid() || cd.value >= callee.instructions.size())
						return false;
					const auto& ci = callee.instructions[cd.value];
					if (ci.operation != VerificationOperation::Equal || ci.operand_count != 2
					    || ci.first_operand + 1 >= callee.operands.size())
						return false;
					a = eval_c(eval_c, callee.operands[ci.first_operand], 0);
					b = eval_c(eval_c, callee.operands[ci.first_operand + 1], 0);
					return a.valid && b.valid;
				};
				auto check_block_returns_lf = [&](std::uint32_t b, LinearForm& ret_lf) -> bool
				{
					if (!block_is_pure_no_mutation(b, false))
						return false;
					const auto& t = callee.blocks[b].terminator;
					if (t.kind != VerificationTerminatorKind::Return || !t.value.IsValid())
						return false;
					ret_lf = eval_c(eval_c, t.value, 0);
					return ret_lf.valid;
				};
				auto find_edge_to = [&](std::uint32_t b, VerificationEdgeKind k) -> std::optional<std::uint32_t>
				{
					const auto& t = callee.blocks[b].terminator;
					for (std::uint32_t e = 0; e < t.edge_count; ++e)
					{
						const std::uint32_t ei = t.first_edge + e;
						if (ei < callee.edges.size() && callee.edges[ei].kind == k
						    && callee.edges[ei].to.IsValid())
							return callee.edges[ei].to.value;
					}
					return std::nullopt;
				};

				std::vector<std::pair<LinearForm, LinearForm>> eq_guards;
				std::optional<std::uint32_t>                   then_blk;
				LinearForm                                     g1a, g1b;
				if (!extract_eq(eterm.value, g1a, g1b))
					return;
				eq_guards.emplace_back(g1a, g1b);
				auto t0 = find_edge_to(eb, VerificationEdgeKind::True);
				auto f0 = find_edge_to(eb, VerificationEdgeKind::False);
				if (!t0 || !f0)
					return;
				// Case 1: direct `if (a == b) return ret;`
				LinearForm ret_lf;
				if (check_block_returns_lf(*t0, ret_lf))
				{
					then_blk = *t0;
				}
				else
				{
					// Case 2: short-circuit `if (a == b || c == d) return ret;`
					// `eb` True -> merge `m` (Phi true); `eb` False -> rhs `r` -> Normal -> `m` (Phi rhs_eq);
					// `m` Branch(Phi) True -> `then_blk`!
					const std::uint32_t m_blk = *t0;
					const std::uint32_t r_blk = *f0;
					if (!block_is_pure_no_mutation(m_blk, false)
					    || !block_is_pure_no_mutation(r_blk, false))
						return;
					const auto r_next = find_edge_to(r_blk, VerificationEdgeKind::Normal);
					const auto& mterm = callee.blocks[m_blk].terminator;
					if (!r_next || *r_next != m_blk
					    || mterm.kind != VerificationTerminatorKind::Branch
					    || !mterm.value.IsValid() || mterm.value.value >= callee.values.size())
						return;
					const InstructionId pd = callee.values[mterm.value.value].definition;
					if (!pd.IsValid() || pd.value >= callee.instructions.size())
						return;
					const auto& pi_ins = callee.instructions[pd.value];
					if (pi_ins.operation != VerificationOperation::Phi
					    || pi_ins.phi_input_count != 2
					    || pi_ins.first_phi_input + 1 >= callee.phi_inputs.size())
						return;
					const auto& p0 = callee.phi_inputs[pi_ins.first_phi_input];
					const auto& p1 = callee.phi_inputs[pi_ins.first_phi_input + 1];
					ValueId     from_eb, from_r;
					if (p0.predecessor.value == eb && p1.predecessor.value == r_blk)
					{
						from_eb = p0.value;
						from_r  = p1.value;
					}
					else if (p1.predecessor.value == eb && p0.predecessor.value == r_blk)
					{
						from_eb = p1.value;
						from_r  = p0.value;
					}
					else
						return;
					if (!from_eb.IsValid() || from_eb.value >= callee.values.size())
						return;
					const InstructionId ebd = callee.values[from_eb.value].definition;
					if (!ebd.IsValid() || ebd.value >= callee.instructions.size()
					    || callee.instructions[ebd.value].operation
					           != VerificationOperation::BoolConstant
					    || callee.instructions[ebd.value].immediate == 0)
						return;
					LinearForm g2a, g2b;
					if (!extract_eq(from_r, g2a, g2b))
						return;
					eq_guards.emplace_back(g2a, g2b);
					auto mt = find_edge_to(m_blk, VerificationEdgeKind::True);
					if (!mt || !check_block_returns_lf(*mt, ret_lf))
						return;
					then_blk = *mt;
				}
				if (!then_blk)
					return;
				// Soundness check: verify every entry `Assume` holds under EVERY guard in `eq_guards`!
				for (const auto& [ga, gb]: eq_guards)
				{
					IrState gst = st;
					KernelLinearConstraint c1, c2;
					if (MakeDiffLe(ga, gb, 0, c1))
						AddLinearFact(gst, c1);
					if (MakeDiffLe(gb, ga, 0, c2))
						AddLinearFact(gst, c2);
					for (ValueId av: entry_assumes)
					{
						if (!av.IsValid() || av.value >= callee.values.size())
							return;
						const InstructionId ad = callee.values[av.value].definition;
						if (!ad.IsValid() || ad.value >= callee.instructions.size())
							return;
						const auto& ai = callee.instructions[ad.value];
						if (ai.operand_count != 2
						    || ai.first_operand + 1 >= callee.operands.size())
							return;
						LinearForm al = eval_c(eval_c, callee.operands[ai.first_operand], 0);
						LinearForm ar = eval_c(eval_c, callee.operands[ai.first_operand + 1], 0);
						KernelLinearConstraint req_c;
						bool                   ok = false;
						if (al.valid && ar.valid)
						{
							if (ai.operation == VerificationOperation::Equal)
							{
								KernelLinearConstraint eq1, eq2;
								if (!MakeDiffLe(al, ar, 0, eq1) || !MakeDiffLe(ar, al, 0, eq2)
								    || !AtomLinearEntailed(gst, eq1)
								    || !AtomLinearEntailed(gst, eq2))
									return;
								continue;
							}
							if (ai.operation == VerificationOperation::LessEqual)
								ok = MakeDiffLe(al, ar, 0, req_c);
							else if (ai.operation == VerificationOperation::Less)
								ok = MakeDiffLe(al, ar, -1, req_c);
							else if (ai.operation == VerificationOperation::GreaterEqual)
								ok = MakeDiffLe(ar, al, 0, req_c);
							else if (ai.operation == VerificationOperation::Greater)
								ok = MakeDiffLe(ar, al, -1, req_c);
						}
						if (!ok || !AtomLinearEntailed(gst, req_c))
							return;
					}
				}
				LinearForm slf;
				slf.valid = true;
				slf.terms = {{spec_aid, 1}};
				KernelLinearConstraint e1, e2;
				if (MakeDiffLe(slf, ret_lf, 0, e1) && MakeDiffLe(ret_lf, slf, 0, e2))
				{
					EqImpliesRule rule;
					rule.guards = std::move(eq_guards);
					rule.conseq = {NormalizeLinearConstraint(e1), NormalizeLinearConstraint(e2)};
					out_rules.push_back(std::move(rule));
				}
			}

			std::uint32_t InternSpecTerm(
				FunctionId              callee,
				std::vector<LinearForm> args
			) const
			{
				for (auto& a: args)
					a = NormalizeLinearForm(a);
				for (std::size_t i = 0; i < m_spec_terms.size(); ++i)
				{
					const auto& ex = m_spec_terms[i];
					if (ex.callee_fn != callee.value || ex.args.size() != args.size())
						continue;
					bool same = true;
					for (std::size_t k = 0; k < args.size(); ++k)
						if (!LinearFormEqual(ex.args[k], args[k]))
						{
							same = false;
							break;
						}
					if (same)
						return InternAtom(
							AtomKey{KernelIrVarKind::Aux, static_cast<std::uint32_t>(i)});
				}
				const std::uint32_t idx = static_cast<std::uint32_t>(m_spec_terms.size());
				m_spec_terms.push_back(SpecTermKey{callee.value, std::move(args)});
				return InternAtom(AtomKey{KernelIrVarKind::Aux, idx});
			}

			bool SpecTermUsesPlace(
				std::uint32_t spec_aid,
				std::uint32_t pid,
				unsigned      depth = 0
			) const
			{
				if (depth > 8 || !IsSpecAtom(spec_aid))
					return false;
				const SpecTermKey& sk = m_spec_terms[m_atoms[spec_aid].id];
				for (const LinearForm& arg: sk.args)
				{
					for (const auto& [aid, c]: arg.terms)
					{
						if (c == 0 || aid >= m_atoms.size())
							continue;
						const AtomKey& ak = m_atoms[aid];
						if ((ak.kind == KernelIrVarKind::Place
						     || ak.kind == KernelIrVarKind::PlaceLength)
						    && ak.id == pid)
							return true;
						if (IsSpecAtom(aid) && SpecTermUsesPlace(aid, pid, depth + 1))
							return true;
					}
				}
				return false;
			}

			void RegisterSpecAtom(IrState& st, std::uint32_t spec_aid, unsigned depth = 0) const
			{
				if (depth > 6 || !IsSpecAtom(spec_aid) || st.spec_atoms.size() >= 64)
					return;
				if (std::find(st.spec_atoms.begin(), st.spec_atoms.end(), spec_aid)
				    == st.spec_atoms.end())
					st.spec_atoms.push_back(spec_aid);
				const SpecTermKey& sk = m_spec_terms[m_atoms[spec_aid].id];
				for (const LinearForm& arg: sk.args)
					for (const auto& [aid, c]: arg.terms)
						if (c != 0 && IsSpecAtom(aid))
							RegisterSpecAtom(st, aid, depth + 1);
			}

			bool IsPureAcyclicSpecFunction(FunctionId fid) const
			{
				if (!fid.IsValid() || fid.value >= m_module.functions.size())
					return false;
				const VerificationFunction& fn = m_module.functions[fid.value];
				if ((!fn.is_spec && fn.is_imported) || fn.is_extern || !fn.is_contract_pure
				    || !fn.entry.IsValid() || fn.entry.value >= fn.blocks.size()
				    || fn.blocks.size() > 16 || !fn.address_taken_places.empty())
					return false;
				for (const VerificationInstruction& ins: fn.instructions)
				{
					if (ins.operation == VerificationOperation::AllocateAutomatic
					    || ins.operation == VerificationOperation::Call)
						return false;
					for (std::uint32_t k = 0; k < ins.effect_count; ++k)
					{
						const std::uint32_t eidx = ins.first_effect + k;
						if (eidx < fn.effects.size())
						{
							const auto ek = fn.effects[eidx].kind;
							if (ek == VerificationEffectKind::WriteRegion
							    || ek == VerificationEffectKind::UnknownWrite
							    || ek == VerificationEffectKind::Observable)
								return false;
						}
					}
				}
				// Verify intra-procedural CFG is strictly acyclic (3-color DFS).
				std::vector<std::uint8_t> color(fn.blocks.size(), 0);
				auto dfs = [&](const auto& self, std::uint32_t b) -> bool
				{
					color[b] = 1;
					const auto& term = fn.blocks[b].terminator;
					for (std::uint32_t ei = term.first_edge;
					     ei < term.first_edge + term.edge_count && ei < fn.edges.size();
					     ++ei)
					{
						const BlockId to = fn.edges[ei].to;
						if (!to.IsValid() || to.value >= fn.blocks.size())
							continue;
						if (color[to.value] == 1)
							return false;
						if (color[to.value] == 0 && !self(self, to.value))
							return false;
					}
					color[b] = 2;
					return true;
				};
				return dfs(dfs, fn.entry.value);
			}

			OptInterval EvalAtomIv(std::uint32_t aid, const IrState& st) const
			{
				if (aid >= m_atoms.size())
					return OptInterval::Unknown();
				const AtomKey& ak = m_atoms[aid];
				if (ak.kind == KernelIrVarKind::Place)
					return EvalPlaceIv(PlaceId::FromIndex(ak.id), st);
				if (ak.kind == KernelIrVarKind::PlaceLength)
					return EvalPlaceLenIv(PlaceId::FromIndex(ak.id), st);
				if (ak.kind == KernelIrVarKind::Value)
					return EvalValIv(ValueId::FromIndex(ak.id), st);
				if (ak.kind == KernelIrVarKind::ValueLength)
					return EvalLenIv(ValueId::FromIndex(ak.id), st);
				if (IsSpecAtom(aid))
				{
					const auto& fn = m_module.functions[m_spec_terms[ak.id].callee_fn];
					OptInterval iv = KernelDeclaredInterval(m_module, fn.return_type);
					const std::size_t                    nf   = st.linear_facts.size();
					const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
					for (std::size_t fi = 0u; fi < nf; ++fi)
					{
						if (meta[fi].len == 1u && meta[fi].first_var == aid)
						{
							const auto& lc = st.linear_facts[fi];
							bool dummy = false;
							if (lc.terms[0].second == 1)
								iv = IntersectOptIv(
									iv, OptInterval::Range(kI128Min, lc.rhs), dummy);
							else if (lc.terms[0].second == -1 && lc.rhs != kI128Min)
								iv = IntersectOptIv(
									iv, OptInterval::Range(-lc.rhs, kI128Max), dummy);
						}
					}
					return iv;
				}
				if (IsElemAtom(aid))
				{
					const auto& ek = m_elem_terms[ak.id - kElemAtomTag];
					OptInterval iv = OptInterval::Unknown();
					if (ek.seq_place < m_fn.places.size())
					{
						const VerificationTypeId stid = m_fn.places[ek.seq_place].type;
						if (stid.IsValid() && stid.value < m_module.types.size()
						    && m_module.types[stid.value].element.IsValid())
							iv = KernelDeclaredInterval(
								m_module, m_module.types[stid.value].element);
					}
					const std::size_t                    nf   = st.linear_facts.size();
					const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
					for (std::size_t fi = 0u; fi < nf; ++fi)
					{
						if (meta[fi].len == 1u && meta[fi].first_var == aid)
						{
							const auto& lc = st.linear_facts[fi];
							bool dummy = false;
							if (lc.terms[0].second == 1)
								iv = IntersectOptIv(
									iv, OptInterval::Range(kI128Min, lc.rhs), dummy);
							else if (lc.terms[0].second == -1 && lc.rhs != kI128Min)
								iv = IntersectOptIv(
									iv, OptInterval::Range(-lc.rhs, kI128Max), dummy);
						}
					}
					return iv;
				}
				if (IsIteAtom(aid))
				{
					const auto& ik = m_ite_terms[ak.id - kIteAtomTag];
					auto eval_lf = [&](const LinearForm& lf) -> OptInterval
					{
						if (!lf.valid)
							return OptInterval::Unknown();
						KernelInt128 lo = lf.constant;
						KernelInt128 hi = lf.constant;
						for (const auto& [sub, c]: lf.terms)
						{
							const OptInterval siv = EvalAtomIv(sub, st);
							if (!siv.known)
								return OptInterval::Unknown();
							KernelInt128 p1 = 0, p2 = 0;
							if (!CheckedMul128(c, c > 0 ? siv.lo : siv.hi, p1)
							    || !CheckedMul128(c, c > 0 ? siv.hi : siv.lo, p2)
							    || !CheckedAdd128(lo, p1, lo) || !CheckedAdd128(hi, p2, hi))
								return OptInterval::Unknown();
						}
						return OptInterval::Range(lo, hi);
					};
					const OptInterval tiv = eval_lf(ik.then_lf);
					const OptInterval eiv = eval_lf(ik.else_lf);
					OptInterval       iv =
						(tiv.known && eiv.known) ? JoinOptIv(tiv, eiv) : OptInterval::Unknown();
					const std::size_t                    nf   = st.linear_facts.size();
					const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
					for (std::size_t fi = 0u; fi < nf; ++fi)
					{
						if (meta[fi].len == 1u && meta[fi].first_var == aid)
						{
							const auto& lc = st.linear_facts[fi];
							bool dummy = false;
							if (lc.terms[0].second == 1)
								iv = IntersectOptIv(
									iv, OptInterval::Range(kI128Min, lc.rhs), dummy);
							else if (lc.terms[0].second == -1 && lc.rhs != kI128Min)
								iv = IntersectOptIv(
									iv, OptInterval::Range(-lc.rhs, kI128Max), dummy);
						}
					}
					return iv;
				}
				return OptInterval::Unknown();
			}

			// Reusable entailment closure context for a fixed `IrState`.
			// Lazily builds UF-collapsed linear facts (Level 0), compact difference graph
			// (Level 1), and 2-round positive linear combination pool with 64-bit sign bloom
			// masks and (len, first_var) bucket indexing (Level 2) so repeated queries against
			// the same `IrState` avoid rebuilding the closure on every call.
			struct AtomEntailmentCtx
			{
				struct DiffEdge
				{
					std::uint32_t u = 0u;
					std::uint32_t v = 0u;
					KernelInt128  w = 0;
				};
				struct PoolEntry
				{
					KernelLinearConstraint con;
					std::uint64_t          pos_mask = 0u;
					std::uint64_t          neg_mask = 0u;
				};

				const IrProvenanceAnalyzer&                 analyzer;
				const IrState&                              st;
				bool                                        has_uf        = false;
				bool                                        contradictory = false;
				bool                                        diff_built    = false;
				bool                                        pool_built    = false;
				FlatSortedMap<std::uint32_t, std::uint32_t>         uf_rep;
				FlatSortedMap<std::uint32_t, OptInterval>           rep_iv_cache;
				mutable FlatSortedMap<std::uint32_t, OptInterval>   atom_iv_memo;
				std::vector<KernelLinearConstraint>                 remapped_facts;

				// Level 1: dense local difference graph (local node 0 == synthetic zero).
				FlatSortedMap<std::uint32_t, std::uint32_t> diff_atom_to_node;
				std::uint32_t                               diff_num_nodes = 1u;
				std::vector<DiffEdge>                       diff_edges;

				// Level 2: 2-round positive-combination pool (<= 256) + bucket index + 4-term cache.
				std::vector<PoolEntry>              pool;
				std::array<std::int16_t, 128>       pool_head{};
				std::array<std::int16_t, 256>       pool_next{};
				std::vector<KernelLinearConstraint> pool4;

				static inline std::uint32_t BucketIdx(
					std::size_t   len,
					std::uint32_t first_var,
					std::uint32_t last_var
				) noexcept
				{
					const std::uint32_t h =
						(static_cast<std::uint32_t>(len) * 2654435761u)
						^ (first_var * 2246822519u) ^ (last_var * 3266489917u);
					return (h ^ (h >> 16u)) & 127u;
				}

				static PoolEntry MakePoolEntry(KernelLinearConstraint c)
				{
					PoolEntry pe;
					pe.con = std::move(c);
					for (const auto& [u, cu]: pe.con.terms)
					{
						if (cu > 0 && cu <= 16)
							pe.pos_mask |= (std::uint64_t{1} << (u & 63u));
						else if (cu < 0 && cu >= -16)
							pe.neg_mask |= (std::uint64_t{1} << (u & 63u));
					}
					return pe;
				}

				static bool TryCombineSorted(
					const KernelLinearConstraint&                          a,
					const KernelLinearConstraint&                          b,
					std::array<std::pair<std::uint32_t, KernelInt128>, 4>& out_terms,
					std::size_t&                                           out_len,
					KernelInt128&                                          out_rhs
				) noexcept
				{
					const auto* const at = a.terms.data();
					const std::size_t an = a.terms.size();
					const auto* const bt = b.terms.data();
					const std::size_t bn = b.terms.size();
					KernelInt128      m1 = 0;
					KernelInt128      m2 = 0;
					std::size_t       ia = 0u;
					std::size_t       ib = 0u;
					while (ia < an && ib < bn)
					{
						const std::uint32_t u = at[ia].first;
						const std::uint32_t v = bt[ib].first;
						if (u < v)
							++ia;
						else if (v < u)
							++ib;
						else
						{
							const KernelInt128 cu = at[ia].second;
							const KernelInt128 cv = bt[ib].second;
							if (cu < -16 || cu > 16 || cv < -16 || cv > 16)
							{
								++ia;
								++ib;
								continue;
							}
							if ((cu > 0 && cv < 0) || (cu < 0 && cv > 0))
							{
								const KernelInt128 au = cu > 0 ? cu : -cu;
								const KernelInt128 av = cv > 0 ? cv : -cv;
								KernelInt128       x  = au;
								KernelInt128       y  = av;
								while (y != 0)
								{
									const KernelInt128 r = x % y;
									x                    = y;
									y                    = r;
								}
								m1 = av / x;
								m2 = au / x;
								break;
							}
							++ia;
							++ib;
						}
					}
					if (m1 <= 0 || m2 <= 0)
						return false;
					KernelInt128 r1 = 0;
					KernelInt128 r2 = 0;
					if (!CheckedMul128(a.rhs, m1, r1) || !CheckedMul128(b.rhs, m2, r2)
					    || !CheckedAdd128(r1, r2, out_rhs))
						return false;
					out_len = 0u;
					ia      = 0u;
					ib      = 0u;
					while (ia < an || ib < bn)
					{
						std::uint32_t var = 0u;
						KernelInt128  val = 0;
						if (ib == bn || (ia < an && at[ia].first < bt[ib].first))
						{
							var = at[ia].first;
							if (!CheckedMul128(at[ia].second, m1, val))
								return false;
							++ia;
						}
						else if (ia == an || bt[ib].first < at[ia].first)
						{
							var = bt[ib].first;
							if (!CheckedMul128(bt[ib].second, m2, val))
								return false;
							++ib;
						}
						else
						{
							var = at[ia].first;
							KernelInt128 s1 = 0;
							KernelInt128 s2 = 0;
							if (!CheckedMul128(at[ia].second, m1, s1)
							    || !CheckedMul128(bt[ib].second, m2, s2)
							    || !CheckedAdd128(s1, s2, val))
								return false;
							++ia;
							++ib;
						}
						if (val != 0)
						{
							if (out_len == 4u)
								return false;
							out_terms[out_len++] = {var, val};
						}
					}
					return true;
				}

				AtomEntailmentCtx(const IrProvenanceAnalyzer& a, const IrState& s)
					: analyzer(a), st(s)
				{
					pool_head.fill(-1);
					pool_next.fill(-1);

					// 0) Exact equality Union-Find (`a - b <= 0 && b - a <= 0` => `rep(a) == rep(b)`).
					std::vector<std::uint64_t> le_pairs;
					const std::size_t          nf_init = st.linear_facts.size();
					le_pairs.reserve(nf_init);
					for (std::size_t fi = 0u; fi < nf_init; ++fi)
					{
						if ((st.linear_fact_meta[fi].sign_flags & 1u) == 0u)
							continue;
						const auto& lf = st.linear_facts[fi];
						if (lf.rhs <= 0)
						{
							if (lf.terms[0].second == 1 && lf.terms[1].second == -1)
								le_pairs.push_back(
									(static_cast<std::uint64_t>(lf.terms[0].first) << 32u)
									| lf.terms[1].first
								);
							else if (lf.terms[0].second == -1 && lf.terms[1].second == 1)
								le_pairs.push_back(
									(static_cast<std::uint64_t>(lf.terms[1].first) << 32u)
									| lf.terms[0].first
								);
						}
					}
					if (le_pairs.size() >= 2u)
					{
						std::sort(le_pairs.begin(), le_pairs.end());
						le_pairs.erase(
							std::unique(le_pairs.begin(), le_pairs.end()), le_pairs.end()
						);
						auto uf_find_mut = [&](std::uint32_t x) -> std::uint32_t
						{
							std::uint32_t r = x;
							while (true)
							{
								auto it = uf_rep.find(r);
								if (it == uf_rep.end() || it->second == r)
									break;
								r = it->second;
							}
							std::uint32_t cur = x;
							while (cur != r)
							{
								auto          it  = uf_rep.find(cur);
								std::uint32_t nxt = it->second;
								it->second        = r;
								cur               = nxt;
							}
							return r;
						};
						for (std::uint64_t p: le_pairs)
						{
							const std::uint32_t a_id = static_cast<std::uint32_t>(p >> 32u);
							const std::uint32_t b_id = static_cast<std::uint32_t>(p & 0xFFFFFFFFu);
							if (a_id >= b_id)
								continue;
							const std::uint64_t rev =
								(static_cast<std::uint64_t>(b_id) << 32u) | a_id;
							if (std::binary_search(le_pairs.begin(), le_pairs.end(), rev))
							{
								const std::uint32_t ra = uf_find_mut(a_id);
								const std::uint32_t rb = uf_find_mut(b_id);
								if (ra != rb)
									uf_rep[ra] = rb;
							}
						}
						if (!uf_rep.empty())
						{
							has_uf = true;
							for (auto& [aid, parent]: uf_rep)
								parent = uf_find_mut(aid);
							for (const auto& [aid, rep]: uf_rep)
							{
								const OptInterval iv = analyzer.EvalAtomIv(aid, st);
								if (!iv.known)
									continue;
								auto it = rep_iv_cache.find(rep);
								if (it == rep_iv_cache.end())
									rep_iv_cache[rep] = iv;
								else
								{
									bool dummy = false;
									it->second = IntersectOptIv(it->second, iv, dummy);
								}
							}
							for (auto& [rep, iv]: rep_iv_cache)
							{
								const OptInterval riv = analyzer.EvalAtomIv(rep, st);
								if (riv.known)
								{
									bool dummy = false;
									iv         = IntersectOptIv(iv, riv, dummy);
								}
							}
						}
					}
					remapped_facts.reserve(st.linear_facts.size());
					for (const auto& raw_lf: st.linear_facts)
					{
						KernelLinearConstraint lf = RemapCon(raw_lf);
						if (lf.terms.empty())
						{
							if (lf.rhs < 0)
								contradictory = true;
							continue;
						}
						remapped_facts.push_back(std::move(lf));
					}
				}

				inline std::uint32_t UfFind(std::uint32_t x) const noexcept
				{
					if (!has_uf)
						return x;
					auto it = uf_rep.find(x);
					return it != uf_rep.end() ? it->second : x;
				}

				KernelLinearConstraint RemapCon(const KernelLinearConstraint& in) const
				{
					if (!has_uf)
						return IsStrictlySortedNonZero(in.terms) ? in
						                                         : NormalizeLinearConstraint(in);
					KernelLinearConstraint out;
					out.rhs = in.rhs;
					out.terms.reserve(in.terms.size());
					for (const auto& [aid, c]: in.terms)
						out.terms.emplace_back(UfFind(aid), c);
					return NormalizeLinearConstraint(out);
				}

				OptInterval EvalRepIv(std::uint32_t rep) const
				{
					if (has_uf)
					{
						if (auto it = rep_iv_cache.find(rep); it != rep_iv_cache.end())
							return it->second;
					}
					if (auto it = atom_iv_memo.find(rep); it != atom_iv_memo.end())
						return it->second;
					const OptInterval iv = analyzer.EvalAtomIv(rep, st);
					atom_iv_memo[rep]    = iv;
					return iv;
				}

				bool IvEntails(
					const std::pair<std::uint32_t, KernelInt128>* terms,
					std::size_t                                   len,
					KernelInt128                                  rhs
				) const
				{
					KernelInt128 upper = 0;
					for (std::size_t i = 0u; i < len; ++i)
					{
						const OptInterval iv = EvalRepIv(terms[i].first);
						if (!iv.known)
							return false;
						const KernelInt128 c  = terms[i].second;
						const KernelInt128 ep = c > 0 ? iv.hi : iv.lo;
						KernelInt128       p  = 0;
						if (!CheckedMul128(c, ep, p) || !CheckedAdd128(upper, p, upper))
							return false;
					}
					return upper <= rhs;
				}

				bool PoolImpliesTerms(
					const std::pair<std::uint32_t, KernelInt128>* terms,
					std::size_t                                   len,
					KernelInt128                                  rhs
				) const
				{
					if (len == 0u)
						return rhs >= 0;
					const std::uint32_t f0 = terms[0].first;
					const std::uint32_t fl = terms[len - 1u].first;
					const std::uint32_t b  = BucketIdx(len, f0, fl);
					for (std::int16_t idx = pool_head[b]; idx >= 0; idx = pool_next[idx])
					{
						const KernelLinearConstraint& ex = pool[static_cast<std::size_t>(idx)].con;
						if (ex.terms.size() != len || ex.terms[0].first != f0
						    || ex.terms[len - 1u].first != fl)
							continue;
						if (LinearConstraintImpliedBySingleRaw(
								terms, len, rhs, ex.terms.data(), len, ex.rhs
							))
							return true;
					}
					return false;
				}

				bool PoolImplies(const KernelLinearConstraint& target) const
				{
					if (target.terms.empty())
						return target.rhs >= 0;
					const std::size_t   len = target.terms.size();
					const std::uint32_t f0  = target.terms[0].first;
					const std::uint32_t fl  = target.terms[len - 1u].first;
					const std::uint32_t b   = BucketIdx(len, f0, fl);
					for (std::int16_t idx = pool_head[b]; idx >= 0; idx = pool_next[idx])
					{
						const KernelLinearConstraint& ex = pool[static_cast<std::size_t>(idx)].con;
						if (ex.terms.size() == len && ex.terms[0].first == f0
						    && ex.terms[len - 1u].first == fl
						    && LinearConstraintImpliedBySingle(target, ex))
							return true;
					}
					return false;
				}

				void PushPoolEntry(KernelLinearConstraint c)
				{
					if (c.terms.empty() || pool.size() >= 256u)
						return;
					const std::size_t   idx = pool.size();
					const std::size_t   len = c.terms.size();
					const std::uint32_t b =
						BucketIdx(len, c.terms[0].first, c.terms[len - 1u].first);
					pool_next[idx] = pool_head[b];
					pool_head[b]   = static_cast<std::int16_t>(idx);
					pool.push_back(MakePoolEntry(std::move(c)));
				}

				void EnsureDiffBuilt()
				{
					if (diff_built)
						return;
					diff_built     = true;
					diff_num_nodes = 1u;
					auto get_node  = [&](std::uint32_t atom) -> std::uint32_t
					{
						auto it = diff_atom_to_node.find(atom);
						if (it != diff_atom_to_node.end())
							return it->second;
						const std::uint32_t id   = diff_num_nodes++;
						diff_atom_to_node[atom]  = id;
						return id;
					};
					diff_edges.reserve(remapped_facts.size() * 2u);
					for (const auto& lf: remapped_facts)
					{
						if (lf.terms.size() == 1u)
						{
							if (lf.terms[0].second == 1)
								diff_edges.push_back({get_node(lf.terms[0].first), 0u, lf.rhs});
							else if (lf.terms[0].second == -1)
								diff_edges.push_back({0u, get_node(lf.terms[0].first), lf.rhs});
						}
						else if (lf.terms.size() == 2u)
						{
							if (lf.terms[0].second == 1 && lf.terms[1].second == -1)
								diff_edges.push_back(
									{get_node(lf.terms[0].first), get_node(lf.terms[1].first),
									 lf.rhs}
								);
							else if (lf.terms[0].second == -1 && lf.terms[1].second == 1)
								diff_edges.push_back(
									{get_node(lf.terms[1].first), get_node(lf.terms[0].first),
									 lf.rhs}
								);
						}
					}
					for (const auto& [atom, nd]: diff_atom_to_node)
					{
						const OptInterval iv = EvalRepIv(atom);
						if (!iv.known)
							continue;
						if (iv.hi < kI128Max)
							diff_edges.push_back({nd, 0u, iv.hi});
						if (iv.lo > kI128Min)
							diff_edges.push_back({0u, nd, -iv.lo});
					}
				}

				bool CheckDiffGraph(const KernelLinearConstraint& target)
				{
					if (target.terms.size() > 2u)
						return false;
					bool          has_src  = false;
					bool          has_dst  = false;
					std::uint32_t src_atom = 0u;
					std::uint32_t dst_atom = 0u;
					if (target.terms.size() == 1u)
					{
						if (target.terms[0].second == 1)
						{
							has_src  = true;
							src_atom = target.terms[0].first;
						}
						else if (target.terms[0].second == -1)
						{
							has_dst  = true;
							dst_atom = target.terms[0].first;
						}
						else
							return false;
					}
					else
					{
						if (target.terms[0].second == 1 && target.terms[1].second == -1)
						{
							has_src  = true;
							has_dst  = true;
							src_atom = target.terms[0].first;
							dst_atom = target.terms[1].first;
						}
						else if (target.terms[0].second == -1 && target.terms[1].second == 1)
						{
							has_src  = true;
							has_dst  = true;
							src_atom = target.terms[1].first;
							dst_atom = target.terms[0].first;
						}
						else
							return false;
					}

					EnsureDiffBuilt();
					std::uint32_t             n_nodes = diff_num_nodes;
					std::array<DiffEdge, 4>   extra_edges{};
					std::size_t               n_extra  = 0u;
					std::uint32_t             src_node = 0u;
					std::uint32_t             dst_node = 0u;
					auto resolve_endpoint = [&](bool has_a, std::uint32_t atom) -> std::uint32_t
					{
						if (!has_a)
							return 0u;
						auto it = diff_atom_to_node.find(atom);
						if (it != diff_atom_to_node.end())
							return it->second;
						const std::uint32_t id = n_nodes++;
						const OptInterval   iv = EvalRepIv(atom);
						if (iv.known)
						{
							if (iv.hi < kI128Max)
								extra_edges[n_extra++] = {id, 0u, iv.hi};
							if (iv.lo > kI128Min)
								extra_edges[n_extra++] = {0u, id, -iv.lo};
						}
						return id;
					};
					src_node = resolve_endpoint(has_src, src_atom);
					if (has_dst && has_src && dst_atom == src_atom)
						dst_node = src_node;
					else
						dst_node = resolve_endpoint(has_dst, dst_atom);

					std::vector<KernelInt128> dist(n_nodes, 0);
					std::vector<std::uint8_t> has_dist(n_nodes, 0u);
					has_dist[src_node] = 1u;
					dist[src_node]     = 0;
					const std::size_t max_it = std::min<std::size_t>(n_nodes, 32u);
					for (std::size_t it = 0u; it < max_it; ++it)
					{
						bool relaxed = false;
						auto relax_edge = [&](const DiffEdge& e)
						{
							if (!has_dist[e.u])
								return;
							KernelInt128 nw = 0;
							if (!CheckedAdd128(dist[e.u], e.w, nw))
								return;
							if (!has_dist[e.v] || nw < dist[e.v])
							{
								has_dist[e.v] = 1u;
								dist[e.v]     = nw;
								relaxed       = true;
							}
						};
						for (const DiffEdge& e: diff_edges)
							relax_edge(e);
						for (std::size_t ei = 0u; ei < n_extra; ++ei)
							relax_edge(extra_edges[ei]);
						if (!relaxed)
							break;
					}
					if (dist[src_node] < 0)
						return true;
					return has_dist[dst_node] && dist[dst_node] <= target.rhs;
				}

				void EnsurePoolBuilt()
				{
					if (pool_built)
						return;
					pool_built = true;
					pool.reserve(std::min<std::size_t>(remapped_facts.size() * 2u + 16u, 256u));
					for (const auto& c: remapped_facts)
					{
						if (c.terms.empty() || pool.size() >= 192u)
							continue;
						if (!PoolImplies(c))
							PushPoolEntry(c);
					}
					std::vector<std::uint32_t> touched;
					touched.reserve(pool.size() * 2u);
					for (const auto& pe: pool)
						for (const auto& [aid, c]: pe.con.terms)
							touched.push_back(aid);
					std::sort(touched.begin(), touched.end());
					touched.erase(std::unique(touched.begin(), touched.end()), touched.end());
					for (std::uint32_t aid: touched)
					{
						const OptInterval iv = EvalRepIv(aid);
						if (!iv.known || pool.size() >= 224u)
							continue;
						if (iv.lo > kI128Min)
						{
							KernelLinearConstraint lo_c{{{aid, -1}}, -iv.lo};
							if (!PoolImplies(lo_c))
								PushPoolEntry(std::move(lo_c));
						}
						if (iv.hi < kI128Max && pool.size() < 224u)
						{
							KernelLinearConstraint hi_c{{{aid, 1}}, iv.hi};
							if (!PoolImplies(hi_c))
								PushPoolEntry(std::move(hi_c));
						}
					}

					std::size_t prev_n = 0u;
					for (int round = 0; round < 2 && !contradictory; ++round)
					{
						const std::size_t n = pool.size();
						for (std::size_t i = 0u; i < n && pool.size() < 256u; ++i)
						{
							const std::size_t j_start =
								(round == 0) ? (i + 1u) : std::max(i + 1u, prev_n);
							const std::uint64_t ipos = pool[i].pos_mask;
							const std::uint64_t ineg = pool[i].neg_mask;
							if ((ipos | ineg) == 0u)
								continue;
							for (std::size_t j = j_start; j < n && pool.size() < 256u; ++j)
							{
								if (((ipos & pool[j].neg_mask) | (ineg & pool[j].pos_mask)) == 0u)
									continue;
								std::array<std::pair<std::uint32_t, KernelInt128>, 4> out_terms;
								std::size_t  out_len = 0u;
								KernelInt128 out_rhs = 0;
								if (!TryCombineSorted(
										pool[i].con, pool[j].con, out_terms, out_len, out_rhs
									))
									continue;
								if (out_len == 0u)
								{
									if (out_rhs < 0)
									{
										contradictory = true;
										return;
									}
									continue;
								}
								if (out_len == 1u
								    && (out_terms[0].second >= 2 || out_terms[0].second <= -2)
								    && out_terms[0].second != kI128Min)
								{
									const KernelInt128 c = out_terms[0].second;
									const KernelInt128 d = c > 0 ? c : -c;
									KernelInt128       q = 0;
									if (FloorDiv128(out_rhs, d, q))
									{
										out_terms[0].second = c / d;
										out_rhs             = q;
									}
								}
								if (out_len <= 3u)
								{
									if (!PoolImpliesTerms(out_terms.data(), out_len, out_rhs))
									{
										KernelLinearConstraint sum;
										sum.rhs = out_rhs;
										sum.terms.assign(
											out_terms.data(), out_terms.data() + out_len
										);
										PushPoolEntry(std::move(sum));
									}
								}
								else if (pool4.size() < 512u)
								{
									KernelLinearConstraint sum;
									sum.rhs = out_rhs;
									sum.terms.assign(out_terms.data(), out_terms.data() + out_len);
									pool4.push_back(std::move(sum));
								}
							}
						}
						prev_n = n;
					}
				}

				bool Entails(const KernelLinearConstraint& orig_target)
				{
					if (orig_target.terms.empty())
						return orig_target.rhs >= 0;
					if (contradictory)
						return true;
					const KernelLinearConstraint target = RemapCon(orig_target);
					if (target.terms.empty())
						return target.rhs >= 0;
					// 1) Interval upper-bound check over UF-collapsed IR atoms.
					if (IvEntails(target.terms.data(), target.terms.size(), target.rhs))
						return true;
					// 2) Direct single-premise match in remapped facts.
					if (pool_built)
					{
						if (PoolImplies(target))
							return true;
					}
					else
					{
						const std::size_t   tlen = target.terms.size();
						const std::uint32_t t0   = target.terms[0].first;
						const std::uint32_t tl   = target.terms[tlen - 1u].first;
						for (const auto& lf: remapped_facts)
							if (lf.terms.size() == tlen && lf.terms[0].first == t0
							    && lf.terms[tlen - 1u].first == tl
							    && LinearConstraintImpliedBySingle(target, lf))
								return true;
					}
					// 2b) Exact shortest-path difference-graph closure.
					if (target.terms.size() <= 2u && CheckDiffGraph(target))
						return true;
					// 3) 2-round positive-combination pool + residual check.
					EnsurePoolBuilt();
					if (contradictory)
						return true;
					if (PoolImplies(target))
						return true;
					if (target.terms.size() == 4u)
					{
						const std::uint32_t t0 = target.terms[0].first;
						for (const auto& c4: pool4)
							if (c4.terms[0].first == t0
							    && LinearConstraintImpliedBySingle(target, c4))
								return true;
					}
					// Residual-sum check: `lf` in pool and `rem = target - lf` (<= 3 terms)
					// implied by intervals or a single fact in `pool`.
					const auto* const tt = target.terms.data();
					const std::size_t tn = target.terms.size();
					for (const auto& pe: pool)
					{
						const KernelLinearConstraint& lf = pe.con;
						KernelInt128 rem_rhs             = 0;
						if (!CheckedSub128(target.rhs, lf.rhs, rem_rhs))
							continue;
						std::array<std::pair<std::uint32_t, KernelInt128>, 3> rem_terms;
						std::size_t       rn   = 0u;
						const auto* const lt   = lf.terms.data();
						const std::size_t ln   = lf.terms.size();
						std::size_t       it_t = 0u;
						std::size_t       it_l = 0u;
						bool              ok   = true;
						while (it_t < tn || it_l < ln)
						{
							std::uint32_t var = 0u;
							KernelInt128  val = 0;
							if (it_l == ln || (it_t < tn && tt[it_t].first < lt[it_l].first))
							{
								var = tt[it_t].first;
								val = tt[it_t].second;
								++it_t;
							}
							else if (it_t == tn || lt[it_l].first < tt[it_t].first)
							{
								var = lt[it_l].first;
								if (!CheckedNeg128(lt[it_l].second, val))
								{
									ok = false;
									break;
								}
								++it_l;
							}
							else
							{
								var = tt[it_t].first;
								if (!CheckedSub128(tt[it_t].second, lt[it_l].second, val))
								{
									ok = false;
									break;
								}
								++it_t;
								++it_l;
							}
							if (val != 0)
							{
								if (rn == 3u)
								{
									ok = false;
									break;
								}
								rem_terms[rn++] = {var, val};
							}
						}
						if (!ok)
							continue;
						if (rn == 0u)
						{
							if (rem_rhs >= 0)
								return true;
							continue;
						}
						if (IvEntails(rem_terms.data(), rn, rem_rhs)
						    || PoolImpliesTerms(rem_terms.data(), rn, rem_rhs))
							return true;
					}
					return false;
				}
			};

			bool AtomLinearEntailedCached(
				const IrState&                    st,
				const KernelLinearConstraint&     raw_target,
				std::optional<AtomEntailmentCtx>& opt_ctx,
				std::uint64_t&                    ctx_epoch
			) const
			{
				const KernelLinearConstraint orig_target = NormalizeLinearConstraint(raw_target);
				if (orig_target.terms.empty())
					return orig_target.rhs >= 0;
				if (opt_ctx && ctx_epoch == st.linear_facts_epoch)
					return opt_ctx->Entails(orig_target);
				// Fast path BEFORE constructing UF/pool: direct interval check + direct premise match.
				{
					KernelInt128 upper = 0;
					bool         ok    = true;
					for (const auto& [aid, c]: orig_target.terms)
					{
						const OptInterval iv = EvalAtomIv(aid, st);
						if (!iv.known)
						{
							ok = false;
							break;
						}
						const KernelInt128 ep = c > 0 ? iv.hi : iv.lo;
						KernelInt128       p  = 0;
						if (!CheckedMul128(c, ep, p) || !CheckedAdd128(upper, p, upper))
						{
							ok = false;
							break;
						}
					}
					if (ok && upper <= orig_target.rhs)
						return true;
				}
				if (st.linear_facts.empty())
					return false;
				{
					const std::size_t                    tlen  = orig_target.terms.size();
					const std::uint32_t                  t0    = orig_target.terms[0].first;
					const std::uint32_t                  tlast = orig_target.terms[tlen - 1u].first;
					std::uint64_t                        tmask = 0u;
					for (const auto& [aid, _]: orig_target.terms)
						tmask |= (std::uint64_t{1} << (aid & 63u));
					const std::size_t                    nf   = st.linear_facts.size();
					const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
					for (std::size_t fi = 0u; fi < nf; ++fi)
					{
						const IrState::LinearFactMeta& fm = meta[fi];
						if (fm.len == 0u && st.linear_facts[fi].rhs < 0)
							return true;
						if (fm.len == tlen && fm.first_var == t0 && fm.last_var == tlast
						    && fm.var_mask == tmask
						    && LinearConstraintImpliedBySingle(orig_target, st.linear_facts[fi]))
							return true;
					}
				}
				opt_ctx.emplace(*this, st);
				ctx_epoch = st.linear_facts_epoch;
				return opt_ctx->Entails(orig_target);
			}

			bool AtomLinearEntailed(
				const IrState&                st,
				const KernelLinearConstraint& raw_target
			) const
			{
				std::optional<AtomEntailmentCtx> local_ctx;
				std::uint64_t                    local_epoch = ~0ULL;
				return AtomLinearEntailedCached(st, raw_target, local_ctx, local_epoch);
			}

			void UnfoldSpecTerm(
				std::uint32_t spec_aid,
				IrState&      st,
				unsigned      depth = 0
			) const
			{
				if (depth > 1 || !IsSpecAtom(spec_aid))
					return;
				const SpecTermKey sk = m_spec_terms[m_atoms[spec_aid].id];
				if (!IsPureAcyclicSpecFunction(FunctionId::FromIndex(sk.callee_fn)))
					return;
				const VerificationFunction& callee = m_module.functions[sk.callee_fn];
				std::unordered_map<std::uint32_t, LinearForm> param_lf;
				std::size_t                                   pidx = 0;
				for (const VerificationSymbol& sym: callee.symbols)
				{
					if (sym.kind == VerificationSymbolKind::Parameter && sym.place.IsValid()
					    && pidx < sk.args.size())
						param_lf[sym.place.value] = sk.args[pidx++];
				}
				if (pidx != sk.args.size())
					return;
				LinearForm self_lf;
				self_lf.valid = true;
				self_lf.terms = {{spec_aid, 1}};

				std::unordered_map<std::uint32_t, LinearForm> cval_lf;
				auto eval_cval = [&](const auto& self, ValueId cv, unsigned cd) -> LinearForm
				{
					LinearForm out;
					if (cd > 12 || !cv.IsValid() || cv.value >= callee.values.size())
						return out;
					if (auto it = cval_lf.find(cv.value); it != cval_lf.end())
						return it->second;
					const InstructionId did = callee.values[cv.value].definition;
					if (!did.IsValid() || did.value >= callee.instructions.size())
						return out;
					const VerificationInstruction& d = callee.instructions[did.value];
					auto cop = [&](std::uint32_t i) -> ValueId
					{
						return (i < d.operand_count && d.first_operand + i < callee.operands.size())
						         ? callee.operands[d.first_operand + i]
						         : ValueId::Invalid();
					};
					switch (d.operation)
					{
						case VerificationOperation::IntegerConstant:
							out.valid    = true;
							out.constant = d.immediate_negative
							                 ? -static_cast<KernelInt128>(d.immediate)
							                 : static_cast<KernelInt128>(d.immediate);
							break;
						case VerificationOperation::BoolConstant:
							out.valid    = true;
							out.constant = d.immediate != 0 ? 1 : 0;
							break;
						case VerificationOperation::ReturnResult:
							out = self_lf;
							break;
						case VerificationOperation::Declassify:
							out = self(self, cop(0), cd + 1);
							break;
						case VerificationOperation::Convert:
							if (!d.in_wrapping && d.type.IsValid()
							    && d.type.value < m_module.types.size()
							    && m_module.types[d.type.value].kind != VerificationTypeKind::Bool)
								out = self(self, cop(0), cd + 1);
							break;
						case VerificationOperation::Parameter:
						case VerificationOperation::Load:
							if (d.place.IsValid())
							{
								if (auto pit = param_lf.find(d.place.value); pit != param_lf.end())
									out = pit->second;
							}
							break;
						case VerificationOperation::CheckedNegate:
							{
								LinearForm a = self(self, cop(0), cd + 1);
								KernelInt128 nc = 0;
								if (a.valid && CheckedNeg128(a.constant, nc))
								{
									bool ok = true;
									a.constant = nc;
									for (auto& [aid, c]: a.terms)
										if (!CheckedNeg128(c, c))
											ok = false;
									if (ok)
										out = NormalizeLinearForm(a);
								}
								break;
							}
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
							{
								LinearForm a = self(self, cop(0), cd + 1);
								LinearForm b = self(self, cop(1), cd + 1);
								const bool is_sub =
									d.operation == VerificationOperation::CheckedSubtract;
								KernelInt128 csum = 0;
								if (a.valid && b.valid
								    && (is_sub ? CheckedSub128(a.constant, b.constant, csum)
								               : CheckedAdd128(a.constant, b.constant, csum)))
								{
									bool ok    = true;
									a.constant = csum;
									for (const auto& [aid, c]: b.terms)
									{
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
											ok = false;
										a.terms.emplace_back(aid, sc);
									}
									if (ok)
										out = NormalizeLinearForm(a);
								}
								break;
							}
						case VerificationOperation::CheckedMultiply:
							{
								LinearForm a = self(self, cop(0), cd + 1);
								LinearForm b = self(self, cop(1), cd + 1);
								if (a.valid && b.valid)
								{
									if (a.terms.empty())
										std::swap(a, b);
									if (b.terms.empty())
									{
										KernelInt128 nc = 0;
										bool         ok = CheckedMul128(a.constant, b.constant, nc);
										a.constant      = nc;
										for (auto& [aid, c]: a.terms)
											if (!CheckedMul128(c, b.constant, c))
												ok = false;
										if (ok)
											out = NormalizeLinearForm(a);
									}
								}
								break;
							}
						case VerificationOperation::SpecCall:
							if (d.callee.IsValid() && d.callee.value < m_module.functions.size())
							{
								std::vector<LinearForm> sub_args;
								bool                    all_ok = true;
								sub_args.reserve(d.operand_count);
								for (std::uint32_t k = 0; k < d.operand_count; ++k)
								{
									LinearForm sa = self(self, cop(k), cd + 1);
									if (!sa.valid)
									{
										all_ok = false;
										break;
									}
									sub_args.push_back(std::move(sa));
								}
								if (all_ok)
								{
									const std::uint32_t sub_aid =
										InternSpecTerm(d.callee, std::move(sub_args));
									RegisterSpecAtom(st, sub_aid);
									out.valid = true;
									out.terms = {{sub_aid, 1}};
								}
							}
							break;
						default: break;
					}
					cval_lf[cv.value] = out;
					return out;
				};

				// 1) Symbolically evaluate callee's entry preconditions (`Assume`s):
				//    Soundness: NEVER apply `EnsuresClause` or unfold a `spec` function unless
				//    EVERY `Assume` in `callee` occurs in `callee.entry` AND is independently
				//    entailed by `st`!
				std::optional<AtomEntailmentCtx> unfold_ctx;
				std::uint64_t                    unfold_epoch = ~0ULL;
				auto eval_ccond = [&](const auto&                           self,
				                      ValueId                               cond,
				                      std::vector<KernelLinearConstraint>&  out_t,
				                      std::vector<KernelLinearConstraint>&  out_f,
				                      unsigned                              cd) -> int
				{
					out_t.clear();
					out_f.clear();
					if (cd > 8 || !cond.IsValid() || cond.value >= callee.values.size())
						return 0;
					const InstructionId did = callee.values[cond.value].definition;
					if (!did.IsValid() || did.value >= callee.instructions.size())
						return 0;
					const VerificationInstruction& d = callee.instructions[did.value];
					auto cop = [&](std::uint32_t i) -> ValueId
					{
						return (i < d.operand_count && d.first_operand + i < callee.operands.size())
						         ? callee.operands[d.first_operand + i]
						         : ValueId::Invalid();
					};
					if (d.operation == VerificationOperation::BoolConstant)
						return d.immediate != 0 ? 1 : -1;
					if (d.operation == VerificationOperation::LogicalNot)
					{
						const int sub = self(self, cop(0), out_f, out_t, cd + 1);
						return -sub;
					}
					if (d.operation == VerificationOperation::Phi && d.phi_input_count == 2)
					{
						// Short-circuit `lhs || rhs` or `lhs && rhs` in callee CFG!
						ValueId lhs_v = ValueId::Invalid();
						ValueId rhs_v = ValueId::Invalid();
						bool    bc    = false;
						if (TryMatchShortCircuitPhi(callee, d, bc, lhs_v, rhs_v))
						{
							std::vector<KernelLinearConstraint> lt, lf, rt, rf;
							const int vl = self(self, lhs_v, lt, lf, cd + 1);
							const int vr = self(self, rhs_v, rt, rf, cd + 1);
							if (bc)
							{
								// `lhs || rhs`: true if either is true; false if BOTH false!
								if (vl == 1 || vr == 1)
									return 1;
								if (vl == -1 && vr == -1)
									return -1;
								// Also check if `st.state_disjs` / `st.disj_facts` proves
								// `lt || rt` (e.g. `if (k == 0 || k == n) return;`)!
								if (!lt.empty() && !rt.empty())
								{
									auto arm_entails_all =
										[&](const std::vector<KernelLinearConstraint>&     arm_lin,
										    const FlatSortedMap<std::uint32_t, OptInterval>*
										                                                   arm_piv,
										    const std::vector<KernelLinearConstraint>&     req) -> bool
									{
										for (const auto& rc: req)
										{
											bool ok = AtomLinearEntailedCached(
												st, rc, unfold_ctx, unfold_epoch);
											if (!ok)
											{
												for (const auto& lc: arm_lin)
													if (LinearConstraintImpliedBySingle(rc, lc))
													{
														ok = true;
														break;
													}
											}
											if (!ok && arm_piv && rc.terms.size() == 1)
											{
												const std::uint32_t aid = rc.terms[0].first;
												const KernelInt128  k   = rc.terms[0].second;
												if (aid < m_atoms.size()
												    && m_atoms[aid].kind == KernelIrVarKind::Place)
												{
													auto pit = arm_piv->find(m_atoms[aid].id);
													if (pit != arm_piv->end() && pit->second.known)
													{
														const KernelInt128 ep =
															k > 0 ? pit->second.hi : pit->second.lo;
														KernelInt128 prod = 0;
														if (CheckedMul128(k, ep, prod)
														    && prod <= rc.rhs)
															ok = true;
													}
												}
											}
											if (!ok)
												return false;
										}
										return true;
									};
									for (const auto& sd: st.state_disjs)
									{
										if ((arm_entails_all(sd.lin_a, &sd.place_iv_a, lt)
										     && arm_entails_all(sd.lin_b, &sd.place_iv_b, rt))
										    || (arm_entails_all(sd.lin_a, &sd.place_iv_a, rt)
										        && arm_entails_all(sd.lin_b, &sd.place_iv_b, lt)))
											return 1;
									}
									for (const auto& [da, db]: st.disj_facts)
									{
										if ((arm_entails_all(da, nullptr, lt)
										     && arm_entails_all(db, nullptr, rt))
										    || (arm_entails_all(da, nullptr, rt)
										        && arm_entails_all(db, nullptr, lt)))
											return 1;
									}
								}
								return 0;
							}
							else
							{
								// `lhs && rhs`: false if either is false; true if BOTH true!
								if (vl == -1 || vr == -1)
									return -1;
								if (vl == 1 && vr == 1)
									return 1;
								return 0;
							}
						}
						return 0;
					}
					if (d.operand_count != 2 || d.first_operand + 1 >= callee.operands.size())
						return 0;
					const LinearForm l = eval_cval(eval_cval, cop(0), 0);
					const LinearForm r = eval_cval(eval_cval, cop(1), 0);
					if (!l.valid || !r.valid)
						return 0;
					KernelLinearConstraint c1, c2;
					switch (d.operation)
					{
						case VerificationOperation::Equal:
							{
								if (!MakeDiffLe(l, r, 0, c1) || !MakeDiffLe(r, l, 0, c2))
									return 0;
								out_t = {c1, c2};
								const bool t1 =
									AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch);
								const bool t2 =
									AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch);
								if (t1 && t2)
									return 1;
								KernelLinearConstraint lt, gt;
								if (MakeDiffLe(l, r, -1, lt)
								    && AtomLinearEntailedCached(st, lt, unfold_ctx, unfold_epoch))
									return -1;
								if (MakeDiffLe(r, l, -1, gt)
								    && AtomLinearEntailedCached(st, gt, unfold_ctx, unfold_epoch))
									return -1;
								return 0;
							}
						case VerificationOperation::NotEqual:
							{
								KernelLinearConstraint lt, gt;
								if (!MakeDiffLe(l, r, 0, c1) || !MakeDiffLe(r, l, 0, c2))
									return 0;
								out_f = {c1, c2};
								if (AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch)
								    && AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch))
									return -1;
								if (MakeDiffLe(l, r, -1, lt)
								    && AtomLinearEntailedCached(st, lt, unfold_ctx, unfold_epoch))
									return 1;
								if (MakeDiffLe(r, l, -1, gt)
								    && AtomLinearEntailedCached(st, gt, unfold_ctx, unfold_epoch))
									return 1;
								return 0;
							}
						case VerificationOperation::Less:
							if (!MakeDiffLe(l, r, -1, c1) || !MakeDiffLe(r, l, 0, c2))
								return 0;
							out_t = {c1};
							out_f = {c2};
							if (AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch))
								return 1;
							if (AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch))
								return -1;
							return 0;
						case VerificationOperation::LessEqual:
							if (!MakeDiffLe(l, r, 0, c1) || !MakeDiffLe(r, l, -1, c2))
								return 0;
							out_t = {c1};
							out_f = {c2};
							if (AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch))
								return 1;
							if (AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch))
								return -1;
							return 0;
						case VerificationOperation::Greater:
							if (!MakeDiffLe(r, l, -1, c1) || !MakeDiffLe(l, r, 0, c2))
								return 0;
							out_t = {c1};
							out_f = {c2};
							if (AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch))
								return 1;
							if (AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch))
								return -1;
							return 0;
						case VerificationOperation::GreaterEqual:
							if (!MakeDiffLe(r, l, 0, c1) || !MakeDiffLe(l, r, -1, c2))
								return 0;
							out_t = {c1};
							out_f = {c2};
							if (AtomLinearEntailedCached(st, c1, unfold_ctx, unfold_epoch))
								return 1;
							if (AtomLinearEntailedCached(st, c2, unfold_ctx, unfold_epoch))
								return -1;
							return 0;
						default: return 0;
					}
				};

				if (!callee.entry.IsValid() || callee.entry.value >= callee.blocks.size())
					return;
				// Reject if any non-entry block contains an `Assume` (e.g. short-circuit `requires`
				// that wasn't discharged at entry).
				for (std::size_t bi = 0; bi < callee.blocks.size(); ++bi)
				{
					if (bi == callee.entry.value)
						continue;
					for (InstructionId iid = callee.blocks[bi].first_instruction;
					     iid.IsValid() && iid.value < callee.instructions.size();
					     iid = callee.instructions[iid.value].next)
						if (callee.instructions[iid.value].operation == VerificationOperation::Assume)
							return;
				}
				// Verify every entry `Assume` (`requires` clause) is entailed by `st`!
				for (InstructionId iid = callee.blocks[callee.entry.value].first_instruction;
				     iid.IsValid() && iid.value < callee.instructions.size();
				     iid = callee.instructions[iid.value].next)
				{
					const auto& ins = callee.instructions[iid.value];
					if (ins.operation == VerificationOperation::Assume)
					{
						if (ins.operand_count != 1 || ins.first_operand >= callee.operands.size())
							return;
						std::vector<KernelLinearConstraint> at, af;
						if (eval_ccond(eval_ccond, callee.operands[ins.first_operand], at, af, 0)
						    != 1)
							return;
					}
				}

				// 2) Apply callee's declared unconditional `EnsuresClause` postconditions
				//    ONLY from `callee.ensures_block` (NEVER branch-local `EnsuresCheck`s!).
				if (callee.ensures_block.IsValid()
				    && callee.ensures_block.value < callee.blocks.size())
				{
					std::vector<std::uint32_t>        epending{callee.ensures_block.value};
					std::unordered_set<std::uint32_t> evisited;
					while (!epending.empty() && evisited.size() < 16)
					{
						const std::uint32_t ebid = epending.back();
						epending.pop_back();
						if (!evisited.insert(ebid).second || ebid >= callee.blocks.size())
							continue;
						const VerificationBlock& eblk = callee.blocks[ebid];
						for (InstructionId iid = eblk.first_instruction;
						     iid.IsValid() && iid.value < callee.instructions.size();
						     iid = callee.instructions[iid.value].next)
						{
							const VerificationInstruction& cins = callee.instructions[iid.value];
							if (cins.operation == VerificationOperation::EnsuresClause
							    && cins.operand_count == 1
							    && cins.first_operand < callee.operands.size())
							{
								const ValueId cv = callee.operands[cins.first_operand];
								if (!cv.IsValid() || cv.value >= callee.values.size())
									continue;
								const InstructionId cd = callee.values[cv.value].definition;
								if (!cd.IsValid() || cd.value >= callee.instructions.size())
									continue;
								const auto& ci = callee.instructions[cd.value];
								if (ci.operand_count != 2
								    || ci.first_operand + 1 >= callee.operands.size())
									continue;
								const LinearForm l =
									eval_cval(eval_cval, callee.operands[ci.first_operand], 0);
								const LinearForm r =
									eval_cval(eval_cval, callee.operands[ci.first_operand + 1], 0);
								if (!l.valid || !r.valid)
									continue;
								KernelLinearConstraint c1, c2;
								switch (ci.operation)
								{
									case VerificationOperation::Equal:
										if (MakeDiffLe(l, r, 0, c1))
											AddLinearFact(st, c1);
										if (MakeDiffLe(r, l, 0, c2))
											AddLinearFact(st, c2);
										break;
									case VerificationOperation::Less:
										if (MakeDiffLe(l, r, -1, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::LessEqual:
										if (MakeDiffLe(l, r, 0, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::Greater:
										if (MakeDiffLe(r, l, -1, c1))
											AddLinearFact(st, c1);
										break;
									case VerificationOperation::GreaterEqual:
										if (MakeDiffLe(r, l, 0, c1))
											AddLinearFact(st, c1);
										break;
									default: break;
								}
							}
						}
						for (std::uint32_t k = 0; k < eblk.terminator.edge_count; ++k)
						{
							const std::uint32_t eidx = eblk.terminator.first_edge + k;
							if (eidx < callee.edges.size() && callee.edges[eidx].to.IsValid())
								epending.push_back(callee.edges[eidx].to.value);
						}
					}
				}

				auto follow_straight_return = [&](BlockId start) -> LinearForm
				{
					// Soundness: never skip `Store` / `Assume` / `Call` instructions inside
					// straight-line return blocks; evaluate on an isolated copy of `param_lf`!
					const auto saved_param = param_lf;
					const auto saved_cval  = cval_lf;
					auto       restore     = [&]()
					{
						param_lf = saved_param;
						cval_lf  = saved_cval;
					};
					BlockId cur = start;
					for (int step = 0; step < 8 && cur.IsValid()
					                   && cur.value < callee.blocks.size();
					     ++step)
					{
						for (InstructionId iid = callee.blocks[cur.value].first_instruction;
						     iid.IsValid() && iid.value < callee.instructions.size();
						     iid = callee.instructions[iid.value].next)
						{
							const auto& ins = callee.instructions[iid.value];
							if (ins.operation == VerificationOperation::Assume
							    || ins.operation == VerificationOperation::WideStore
							    || ins.operation == VerificationOperation::VectorStore
							    || ins.operation == VerificationOperation::AllocateAutomatic
							    || ins.operation == VerificationOperation::Call
							    || ins.operation == VerificationOperation::LemmaCall)
							{
								restore();
								return LinearForm{};
							}
							if (ins.operation == VerificationOperation::Store)
							{
								if (!ins.place.IsValid() || ins.operand_count != 1
								    || ins.first_operand >= callee.operands.size())
								{
									restore();
									return LinearForm{};
								}
								const LinearForm slf =
									eval_cval(eval_cval, callee.operands[ins.first_operand], 0);
								if (slf.valid)
									param_lf[ins.place.value] = slf;
								else
									param_lf.erase(ins.place.value);
								cval_lf.clear();
							}
						}
						const auto& term = callee.blocks[cur.value].terminator;
						if (term.kind == VerificationTerminatorKind::Return && term.value.IsValid())
						{
							LinearForm out = eval_cval(eval_cval, term.value, 0);
							restore();
							return out;
						}
						if (term.kind == VerificationTerminatorKind::Jump && term.edge_count == 1
						    && term.first_edge < callee.edges.size())
							cur = callee.edges[term.first_edge].to;
						else
							break;
					}
					restore();
					return LinearForm{};
				};

				BlockId cur = callee.entry;
				for (int step = 0; step < 16 && cur.IsValid() && cur.value < callee.blocks.size();
				     ++step)
				{
					// Replay local `Store` instructions in `cur` (e.g. local temporaries) so
					// subsequent `Load`s resolve cleanly (skip entry `Parameter->Store` init).
					for (InstructionId iid = callee.blocks[cur.value].first_instruction;
					     iid.IsValid() && iid.value < callee.instructions.size();
					     iid = callee.instructions[iid.value].next)
					{
						const auto& ins = callee.instructions[iid.value];
						if (ins.operation == VerificationOperation::Store && ins.place.IsValid()
						    && ins.operand_count == 1 && ins.first_operand < callee.operands.size())
						{
							const ValueId sv = callee.operands[ins.first_operand];
							if (sv.IsValid() && sv.value < callee.values.size())
							{
								const InstructionId sd = callee.values[sv.value].definition;
								if (sd.IsValid() && sd.value < callee.instructions.size()
								    && callee.instructions[sd.value].operation
								           == VerificationOperation::Parameter)
									continue;
							}
							const LinearForm slf = eval_cval(eval_cval, sv, 0);
							if (slf.valid)
								param_lf[ins.place.value] = slf;
							else
								param_lf.erase(ins.place.value);
							cval_lf.clear();
						}
					}
					const auto& term = callee.blocks[cur.value].terminator;
					if (term.kind == VerificationTerminatorKind::Return && term.value.IsValid())
					{
						const LinearForm ret_lf = eval_cval(eval_cval, term.value, 0);
						if (ret_lf.valid)
						{
							KernelLinearConstraint e1, e2;
							if (MakeDiffLe(self_lf, ret_lf, 0, e1))
								AddLinearFact(st, e1);
							if (MakeDiffLe(ret_lf, self_lf, 0, e2))
								AddLinearFact(st, e2);
						}
						return;
					}
					if (term.kind == VerificationTerminatorKind::Jump && term.edge_count == 1
					    && term.first_edge < callee.edges.size())
					{
						cur = callee.edges[term.first_edge].to;
						continue;
					}
					if (term.kind == VerificationTerminatorKind::Branch && term.value.IsValid())
					{
						BlockId t_blk, f_blk;
						for (std::uint32_t ei = term.first_edge;
						     ei < term.first_edge + term.edge_count && ei < callee.edges.size();
						     ++ei)
						{
							if (callee.edges[ei].kind == VerificationEdgeKind::True)
								t_blk = callee.edges[ei].to;
							else if (callee.edges[ei].kind == VerificationEdgeKind::False)
								f_blk = callee.edges[ei].to;
						}
						// If this branch is the LHS of a short-circuit `||` or `&&` whose
						// merge block is `t_blk` or `f_blk`, step straight to the merge block
						// so `eval_ccond` evaluates the complete `lhs || rhs` / `lhs && rhs`!
						BlockId sc_merge;
						auto check_sc_merge = [&](BlockId cand_merge, BlockId cand_rhs) -> bool
						{
							if (!cand_merge.IsValid() || cand_merge.value >= callee.blocks.size()
							    || !cand_rhs.IsValid() || cand_rhs.value >= callee.blocks.size())
								return false;
							for (InstructionId ri = callee.blocks[cand_rhs.value].first_instruction;
							     ri.IsValid() && ri.value < callee.instructions.size();
							     ri = callee.instructions[ri.value].next)
							{
								const auto rop = callee.instructions[ri.value].operation;
								if (rop == VerificationOperation::Store
								    || rop == VerificationOperation::Assume
								    || rop == VerificationOperation::Call
								    || rop == VerificationOperation::WideStore
								    || rop == VerificationOperation::VectorStore)
									return false;
							}
							const InstructionId fi =
								callee.blocks[cand_merge.value].first_instruction;
							if (!fi.IsValid() || fi.value >= callee.instructions.size())
								return false;
							const auto& pins = callee.instructions[fi.value];
							if (pins.operation != VerificationOperation::Phi)
								return false;
							bool    bc = false;
							ValueId lv, rv;
							BlockId rb;
							return TryMatchShortCircuitPhi(callee, pins, bc, lv, rv, &rb)
							    && rb == cand_rhs;
						};
						if (check_sc_merge(t_blk, f_blk))
							sc_merge = t_blk;
						else if (check_sc_merge(f_blk, t_blk))
							sc_merge = f_blk;
						if (sc_merge.IsValid())
						{
							cur = sc_merge;
							continue;
						}
						std::vector<KernelLinearConstraint> ct, cf;
						const int v = eval_ccond(eval_ccond, term.value, ct, cf, 0);
						if (v == 1 && t_blk.IsValid())
						{
							cur = t_blk;
							continue;
						}
						if (v == -1 && f_blk.IsValid())
						{
							cur = f_blk;
							continue;
						}
						if (v == 0 && !ct.empty() && !cf.empty() && st.disj_facts.size() < 32)
						{
							const LinearForm rt = follow_straight_return(t_blk);
							const LinearForm rf = follow_straight_return(f_blk);
							if (rt.valid && rf.valid)
							{
								KernelLinearConstraint t1, t2, f1, f2;
								if (MakeDiffLe(self_lf, rt, 0, t1)
								    && MakeDiffLe(rt, self_lf, 0, t2)
								    && MakeDiffLe(self_lf, rf, 0, f1)
								    && MakeDiffLe(rf, self_lf, 0, f2))
								{
									ct.push_back(t1);
									ct.push_back(t2);
									cf.push_back(f1);
									cf.push_back(f2);
									st.disj_facts.emplace_back(std::move(ct), std::move(cf));
								}
							}
						}
						return;
					}
					return;
				}
			}

			void PropagateSpecCongruence(IrState& st) const
			{
				const std::size_t n = st.spec_atoms.size();
				if (n < 2)
					return;
				std::optional<AtomEntailmentCtx> cong_ctx;
				std::uint64_t                    cong_epoch = ~0ULL;
				auto lfs_equal = [&](const LinearForm& a, const LinearForm& b) -> bool
				{
					if (LinearFormEqual(a, b))
						return true;
					KernelLinearConstraint c1, c2;
					return MakeDiffLe(a, b, 0, c1) && MakeDiffLe(b, a, 0, c2)
					    && AtomLinearEntailedCached(st, c1, cong_ctx, cong_epoch)
					    && AtomLinearEntailedCached(st, c2, cong_ctx, cong_epoch);
				};
				for (std::size_t i = 0; i < n; ++i)
				{
					const std::uint32_t s1 = st.spec_atoms[i];
					if (!IsSpecAtom(s1))
						continue;
					const SpecTermKey& k1 = m_spec_terms[m_atoms[s1].id];
					for (std::size_t j = i + 1; j < n; ++j)
					{
						const std::uint32_t s2 = st.spec_atoms[j];
						if (!IsSpecAtom(s2))
							continue;
						const SpecTermKey& k2 = m_spec_terms[m_atoms[s2].id];
						if (k1.callee_fn != k2.callee_fn || k1.args.size() != k2.args.size())
							continue;
						bool all_eq = true;
						for (std::size_t a = 0; a < k1.args.size(); ++a)
						{
							if (!lfs_equal(k1.args[a], k2.args[a]))
							{
								all_eq = false;
								break;
							}
						}
						if (all_eq)
						{
							AddLinearFact(st, KernelLinearConstraint{{{s1, 1}, {s2, -1}}, 0});
							AddLinearFact(st, KernelLinearConstraint{{{s2, 1}, {s1, -1}}, 0});
						}
					}
				}
			}

			std::optional<std::uint32_t> ReconstructImmutableSpecTerm(
				ValueId        v,
				const IrState& st,
				bool           allow_mutated_aliased,
				unsigned       depth = 0
			) const
			{
				if (depth > 8 || !v.IsValid() || v.value >= m_fn.values.size())
					return std::nullopt;
				const InstructionId did = m_fn.values[v.value].definition;
				if (!did.IsValid() || did.value >= m_fn.instructions.size())
					return std::nullopt;
				const VerificationInstruction& d = m_fn.instructions[did.value];
				if (d.operation != VerificationOperation::SpecCall || !d.callee.IsValid()
				    || d.callee.value >= m_module.functions.size())
					return std::nullopt;
				auto eval_arg = [&](const auto& self, ValueId av, unsigned cd) -> LinearForm
				{
					LinearForm out;
					if (cd > 12 || !av.IsValid() || av.value >= m_fn.values.size())
						return out;
					const InstructionId ad = m_fn.values[av.value].definition;
					if (!ad.IsValid() || ad.value >= m_fn.instructions.size())
						return out;
					const VerificationInstruction& ai = m_fn.instructions[ad.value];
					auto aop = [&](std::uint32_t i) -> ValueId
					{
						return (i < ai.operand_count && ai.first_operand + i < m_fn.operands.size())
						         ? m_fn.operands[ai.first_operand + i]
						         : ValueId::Invalid();
					};
					switch (ai.operation)
					{
						case VerificationOperation::IntegerConstant:
							out.valid    = true;
							out.constant = ai.immediate_negative
							                 ? -static_cast<KernelInt128>(ai.immediate)
							                 : static_cast<KernelInt128>(ai.immediate);
							return out;
						case VerificationOperation::BoolConstant:
							out.valid    = true;
							out.constant = ai.immediate != 0 ? 1 : 0;
							return out;
						case VerificationOperation::Declassify:
							return self(self, aop(0), cd + 1);
						case VerificationOperation::Convert:
							if (!ai.in_wrapping && ai.type.IsValid()
							    && ai.type.value < m_module.types.size()
							    && m_module.types[ai.type.value].kind != VerificationTypeKind::Bool)
								return self(self, aop(0), cd + 1);
							return out;
						case VerificationOperation::Parameter:
						case VerificationOperation::Load:
							if (ai.place.IsValid())
							{
								if (m_mutated_places.count(ai.place.value) == 0)
								{
									const std::uint32_t cp = CanonicalPlace(ai.place.value, st);
									out.valid              = true;
									out.terms              = {
                                        {InternAtom(AtomKey{KernelIrVarKind::Place, cp}), 1}};
									return out;
								}
								if (allow_mutated_aliased)
								{
									if (auto it = st.val_place_alias.find(av.value);
									    it != st.val_place_alias.end())
									{
										const std::uint32_t cp = CanonicalPlace(it->second, st);
										out.valid              = true;
										out.terms              = {
                                            {InternAtom(AtomKey{KernelIrVarKind::Place, cp}), 1}};
										return out;
									}
								}
							}
							return out;
						case VerificationOperation::CheckedNegate:
							{
								LinearForm a = self(self, aop(0), cd + 1);
								KernelInt128 nc = 0;
								if (a.valid && CheckedNeg128(a.constant, nc))
								{
									a.constant = nc;
									for (auto& [aid, c]: a.terms)
										if (!CheckedNeg128(c, c))
											return LinearForm{};
									return NormalizeLinearForm(a);
								}
								return out;
							}
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::CheckedSubtract:
							{
								LinearForm a = self(self, aop(0), cd + 1);
								LinearForm b = self(self, aop(1), cd + 1);
								const bool is_sub =
									ai.operation == VerificationOperation::CheckedSubtract;
								KernelInt128 csum = 0;
								if (a.valid && b.valid
								    && (is_sub ? CheckedSub128(a.constant, b.constant, csum)
								               : CheckedAdd128(a.constant, b.constant, csum)))
								{
									a.constant = csum;
									for (const auto& [aid, c]: b.terms)
									{
										KernelInt128 sc = c;
										if (is_sub && !CheckedNeg128(c, sc))
											return LinearForm{};
										a.terms.emplace_back(aid, sc);
									}
									return NormalizeLinearForm(a);
								}
								return out;
							}
						case VerificationOperation::CheckedMultiply:
							{
								LinearForm a = self(self, aop(0), cd + 1);
								LinearForm b = self(self, aop(1), cd + 1);
								if (a.valid && b.valid)
								{
									if (a.terms.empty())
										std::swap(a, b);
									if (b.terms.empty())
									{
										KernelInt128 nc = 0;
										if (!CheckedMul128(a.constant, b.constant, nc))
											return out;
										a.constant = nc;
										for (auto& [aid, c]: a.terms)
											if (!CheckedMul128(c, b.constant, c))
												return LinearForm{};
										return NormalizeLinearForm(a);
									}
								}
								return out;
							}
						case VerificationOperation::SpecCall:
							if (auto sub = ReconstructImmutableSpecTerm(
									av, st, allow_mutated_aliased, depth + 1))
							{
								out.valid = true;
								out.terms = {{*sub, 1}};
								return out;
							}
							return out;
						default: return out;
					}
				};
				std::vector<LinearForm> args;
				args.reserve(d.operand_count);
				for (std::uint32_t k = 0; k < d.operand_count; ++k)
				{
					if (d.first_operand + k >= m_fn.operands.size())
						return std::nullopt;
					LinearForm a = eval_arg(eval_arg, m_fn.operands[d.first_operand + k], 0);
					if (!a.valid)
						return std::nullopt;
					args.push_back(std::move(a));
				}
				return InternSpecTerm(d.callee, std::move(args));
			}

			bool IsPureEvalFunction(FunctionId fid, unsigned depth = 0) const
			{
				if (depth > 8 || !fid.IsValid() || fid.value >= m_module.functions.size())
					return false;
				if (auto it = m_pure_fn_cache.find(fid.value); it != m_pure_fn_cache.end())
					return it->second;
				const VerificationFunction& fn = m_module.functions[fid.value];
				if ((!fn.is_spec && fn.is_imported) || fn.is_extern || !fn.entry.IsValid()
				    || !fn.address_taken_places.empty())
				{
					m_pure_fn_cache[fid.value] = false;
					return false;
				}
				// Optimistically mark true for self-recursive pure functions (e.g. choose_bounded).
				m_pure_fn_cache[fid.value] = true;
				for (const VerificationInstruction& inst: fn.instructions)
				{
					for (std::uint32_t k = 0; k < inst.effect_count; ++k)
					{
						const std::uint32_t ei = inst.first_effect + k;
						if (ei >= fn.effects.size())
						{
							m_pure_fn_cache[fid.value] = false;
							return false;
						}
						const auto ek = fn.effects[ei].kind;
						if (ek == VerificationEffectKind::WriteRegion
						    || ek == VerificationEffectKind::UnknownWrite
						    || ek == VerificationEffectKind::Observable)
						{
							m_pure_fn_cache[fid.value] = false;
							return false;
						}
					}
					switch (inst.operation)
					{
						case VerificationOperation::Parameter:
						case VerificationOperation::IntegerConstant:
						case VerificationOperation::FloatConstant:
						case VerificationOperation::BoolConstant:
						case VerificationOperation::Load:
						case VerificationOperation::Store:
						case VerificationOperation::Declassify:
						case VerificationOperation::Convert:
						case VerificationOperation::FloatingConvert:
						case VerificationOperation::FloatToInt:
						case VerificationOperation::FloatingIsFinite:
						case VerificationOperation::FloatingTrunc:
						case VerificationOperation::FloatingFloor:
						case VerificationOperation::FloatingCeil:
						case VerificationOperation::FloatingRound:
						case VerificationOperation::FloatingNegate:
						case VerificationOperation::FloatingAdd:
						case VerificationOperation::FloatingSubtract:
						case VerificationOperation::FloatingMultiply:
						case VerificationOperation::FloatingDivide:
						case VerificationOperation::FloatingEqual:
						case VerificationOperation::FloatingNotEqual:
						case VerificationOperation::FloatingLess:
						case VerificationOperation::FloatingLessEqual:
						case VerificationOperation::FloatingGreater:
						case VerificationOperation::FloatingGreaterEqual:
						case VerificationOperation::LogicalNot:
						case VerificationOperation::CheckedNegate:
						case VerificationOperation::WrappingNegate:
						case VerificationOperation::CheckedAdd:
						case VerificationOperation::WrappingAdd:
						case VerificationOperation::CheckedSubtract:
						case VerificationOperation::WrappingSubtract:
						case VerificationOperation::CheckedMultiply:
						case VerificationOperation::WrappingMultiply:
						case VerificationOperation::Divide:
						case VerificationOperation::Remainder:
						case VerificationOperation::BitAnd:
						case VerificationOperation::BitOr:
						case VerificationOperation::BitXor:
						case VerificationOperation::CheckedShiftLeft:
						case VerificationOperation::WrappingShiftLeft:
						case VerificationOperation::ShiftRight:
						case VerificationOperation::Equal:
						case VerificationOperation::NotEqual:
						case VerificationOperation::Less:
						case VerificationOperation::LessEqual:
						case VerificationOperation::Greater:
						case VerificationOperation::GreaterEqual:
						case VerificationOperation::Phi:
						case VerificationOperation::Assume:
						case VerificationOperation::Assert:
						case VerificationOperation::EnsuresCheck:
						case VerificationOperation::ReturnResult:
						case VerificationOperation::EnsuresClause:
						case VerificationOperation::TerminationCheck:
						case VerificationOperation::LoopInvariant:
						case VerificationOperation::StructInvariant:
						case VerificationOperation::RefinementCheck:
						case VerificationOperation::Discard:
							break;
						case VerificationOperation::Call:
						case VerificationOperation::SpecCall:
							if (!inst.callee.IsValid()
							    || !IsPureEvalFunction(inst.callee, depth + 1))
							{
								m_pure_fn_cache[fid.value] = false;
								return false;
							}
							break;
						default:
							m_pure_fn_cache[fid.value] = false;
							return false;
					}
					if (inst.operation == VerificationOperation::Store && !inst.place.IsValid())
					{
						m_pure_fn_cache[fid.value] = false;
						return false;
					}
				}
				return true;
			}

			PureEvalVal EvalPureIrFunction(
				FunctionId                      fid,
				const std::vector<PureEvalVal>& args,
				std::size_t&                    fuel,
				unsigned                        depth = 0
			) const
			{
				if (depth > 64 || fuel == 0 || !IsPureEvalFunction(fid))
					return {};
				const VerificationFunction& fn = m_module.functions[fid.value];
				PureMemoKey mkey;
				mkey.fn_id = fid.value;
				mkey.words.reserve(args.size() * 3u);
				for (const PureEvalVal& a: args)
				{
					mkey.words.push_back(static_cast<std::uint64_t>(a.kind)
					                     | (static_cast<std::uint64_t>(a.fbw) << 8u));
					if (a.kind == PureEvalVal::Kind::Int)
					{
						const KernelUInt128 u = static_cast<KernelUInt128>(a.iv);
						mkey.words.push_back(static_cast<std::uint64_t>(u));
						mkey.words.push_back(static_cast<std::uint64_t>(u >> 64u));
					}
					else if (a.kind == PureEvalVal::Kind::Float)
					{
						std::uint64_t bits = 0;
						std::memcpy(&bits, &a.fv, sizeof(bits));
						mkey.words.push_back(bits);
					}
					else
						return {};
				}
				if (auto mit = m_pure_memo.find(mkey); mit != m_pure_memo.end())
					return mit->second;

				std::vector<PureEvalVal> vals(fn.values.size());
				std::vector<PureEvalVal> places(fn.places.size());
				std::uint32_t            cur_blk  = fn.entry.value;
				std::uint32_t            prev_blk = ~0u;
				auto wrap_int = [](KernelUInt128 u, std::uint32_t bw,
				                   bool is_signed) -> PureEvalVal
				{
					// Only integer types whose entire value range fits in signed `KernelInt128`
					// (`i1..i128`, `u1..u127`) can be faithfully wrapped into `PureEvalVal::iv`.
					// `u128` (`bw == 128 && !is_signed`) fails closed (`Invalid`) so values
					// >= 2^127 can never alias negative `KernelInt128` numbers.
					if (!HasCompactIntBounds(bw, is_signed))
						return {};
					if (bw == 128)
					{
						KernelInt128 res = 0;
						if ((u >> 127u) == 0u)
							res = static_cast<KernelInt128>(u);
						else if (u == (KernelUInt128{1} << 127u))
							res = kI128Min;
						else
							res = -static_cast<KernelInt128>(KernelUInt128{0} - u);
						return PureEvalVal{PureEvalVal::Kind::Int, res, 0.0, 0};
					}
					u &= (KernelUInt128{1} << bw) - 1u;
					if (is_signed && (u & (KernelUInt128{1} << (bw - 1u))) != 0u)
					{
						const KernelUInt128 mag = (KernelUInt128{1} << bw) - u;
						return PureEvalVal{
							PureEvalVal::Kind::Int, -static_cast<KernelInt128>(mag), 0.0, 0};
					}
					return PureEvalVal{PureEvalVal::Kind::Int, static_cast<KernelInt128>(u), 0.0, 0};
				};
				auto eval_ieee_bin = [](VerificationOperation op, double a, double b,
				                        std::uint32_t bw) -> PureEvalVal
				{
					if (bw == 32)
					{
						const float fa = static_cast<float>(a);
						const float fb = static_cast<float>(b);
						float       fr = 0.0f;
						switch (op)
						{
							case VerificationOperation::FloatingAdd: fr = fa + fb; break;
							case VerificationOperation::FloatingSubtract: fr = fa - fb; break;
							case VerificationOperation::FloatingMultiply: fr = fa * fb; break;
							case VerificationOperation::FloatingDivide: fr = fa / fb; break;
							default: return {};
						}
						return PureEvalVal{PureEvalVal::Kind::Float, 0, static_cast<double>(fr), 32};
					}
					if (bw == 64)
					{
						double dr = 0.0;
						switch (op)
						{
							case VerificationOperation::FloatingAdd: dr = a + b; break;
							case VerificationOperation::FloatingSubtract: dr = a - b; break;
							case VerificationOperation::FloatingMultiply: dr = a * b; break;
							case VerificationOperation::FloatingDivide: dr = a / b; break;
							default: return {};
						}
						return PureEvalVal{PureEvalVal::Kind::Float, 0, dr, 64};
					}
					return {};
				};

				PureEvalVal result;
				while (cur_blk < fn.blocks.size() && fuel > 0)
				{
					const VerificationBlock& blk = fn.blocks[cur_blk];
					for (InstructionId iid = blk.first_instruction;
					     iid.IsValid() && iid.value < fn.instructions.size();)
					{
						if (fuel == 0)
							return {};
						--fuel;
						const VerificationInstruction& inst = fn.instructions[iid.value];
						auto gop = [&](std::uint32_t i) -> PureEvalVal
						{
							if (i >= inst.operand_count
							    || inst.first_operand + i >= fn.operands.size())
								return {};
							const ValueId vid = fn.operands[inst.first_operand + i];
							return (vid.IsValid() && vid.value < vals.size()) ? vals[vid.value]
							                                                  : PureEvalVal{};
						};
						const VerificationType* rty =
							(inst.type.IsValid() && inst.type.value < m_module.types.size())
								? &m_module.types[inst.type.value]
								: nullptr;
						PureEvalVal out;
						switch (inst.operation)
						{
							case VerificationOperation::Parameter:
								if (inst.immediate < args.size())
									out = args[static_cast<std::size_t>(inst.immediate)];
								else
									return {};
								break;
							case VerificationOperation::IntegerConstant:
								out = PureEvalVal{
									PureEvalVal::Kind::Int,
									inst.immediate_negative
										? -static_cast<KernelInt128>(inst.immediate)
										: static_cast<KernelInt128>(inst.immediate),
									0.0,
									0};
								break;
							case VerificationOperation::BoolConstant:
								out = PureEvalVal{
									PureEvalVal::Kind::Int, inst.immediate != 0 ? 1 : 0, 0.0, 0};
								break;
							case VerificationOperation::FloatConstant:
								{
									const std::uint32_t bw =
										(rty && rty->bit_width > 0) ? rty->bit_width : 64u;
									if (bw != 32 && bw != 64)
										return {};
									double d = 0.0;
									if (!ParseKernelFloatLiteral(
											KernelModuleString(m_module, inst.member), bw, d))
										return {};
									out = PureEvalVal{PureEvalVal::Kind::Float, 0, d, bw};
									break;
								}
							case VerificationOperation::Load:
								if (!inst.place.IsValid() || inst.place.value >= places.size())
									return {};
								out = places[inst.place.value];
								break;
							case VerificationOperation::Store:
								{
									const PureEvalVal sv = gop(0);
									if (sv.kind == PureEvalVal::Kind::Invalid
									    || !inst.place.IsValid()
									    || inst.place.value >= places.size())
										return {};
									places[inst.place.value] = sv;
									break;
								}
							case VerificationOperation::Phi:
								{
									bool matched_phi = false;
									for (std::uint32_t k = 0; k < inst.phi_input_count; ++k)
									{
										const std::uint32_t idx = inst.first_phi_input + k;
										if (idx < fn.phi_inputs.size()
										    && fn.phi_inputs[idx].predecessor.value == prev_blk)
										{
											const ValueId pv = fn.phi_inputs[idx].value;
											if (pv.IsValid() && pv.value < vals.size())
											{
												out         = vals[pv.value];
												matched_phi = true;
											}
											break;
										}
									}
									if (!matched_phi)
										return {};
									break;
								}
							case VerificationOperation::Declassify:
								out = gop(0);
								break;
							case VerificationOperation::Convert:
								{
									const PureEvalVal s = gop(0);
									if (s.kind != PureEvalVal::Kind::Int || !rty)
										return {};
									if (rty->kind == VerificationTypeKind::Bool)
										out = PureEvalVal{
											PureEvalVal::Kind::Int, s.iv != 0 ? 1 : 0, 0.0, 0};
									else if (rty->kind == VerificationTypeKind::Integer
									         || rty->kind == VerificationTypeKind::Enum)
									{
										if (inst.in_wrapping)
										{
											out = wrap_int(
												static_cast<KernelUInt128>(s.iv), rty->bit_width,
												rty->is_signed);
											if (out.kind == PureEvalVal::Kind::Invalid)
												return {};
										}
										else if (FitsIntType(s.iv, rty->bit_width, rty->is_signed))
											out = s;
										else
											return {};
									}
									else
										return {};
									break;
								}
							case VerificationOperation::FloatingConvert:
								{
									const PureEvalVal s = gop(0);
									const std::uint32_t bw =
										(rty && rty->bit_width > 0) ? rty->bit_width : 64u;
									if (bw != 32 && bw != 64)
										return {};
									double d = 0.0;
									if (s.kind == PureEvalVal::Kind::Float)
										d = (bw == 32) ? static_cast<double>(static_cast<float>(s.fv))
										               : s.fv;
									else if (s.kind == PureEvalVal::Kind::Int)
										d = (bw == 32) ? static_cast<double>(static_cast<float>(s.iv))
										               : static_cast<double>(s.iv);
									else
										return {};
									out = PureEvalVal{PureEvalVal::Kind::Float, 0, d, bw};
									break;
								}
							case VerificationOperation::FloatToInt:
								{
									const PureEvalVal s = gop(0);
									if (s.kind != PureEvalVal::Kind::Float || !std::isfinite(s.fv)
									    || !rty || rty->kind != VerificationTypeKind::Integer)
										return {};
									const double tv = std::trunc(s.fv);
									if (!FloatEndpointFitsInteger(tv, rty->bit_width, rty->is_signed))
										return {};
									out = PureEvalVal{
										PureEvalVal::Kind::Int, static_cast<KernelInt128>(tv),
										0.0, 0};
									break;
								}
							case VerificationOperation::FloatingIsFinite:
								{
									const PureEvalVal s = gop(0);
									if (s.kind != PureEvalVal::Kind::Float)
										return {};
									out = PureEvalVal{
										PureEvalVal::Kind::Int, std::isfinite(s.fv) ? 1 : 0, 0.0,
										0};
									break;
								}
							case VerificationOperation::FloatingTrunc:
							case VerificationOperation::FloatingFloor:
							case VerificationOperation::FloatingCeil:
							case VerificationOperation::FloatingRound:
							case VerificationOperation::FloatingNegate:
								{
									const PureEvalVal s = gop(0);
									if (s.kind != PureEvalVal::Kind::Float
									    || (s.fbw != 32 && s.fbw != 64))
										return {};
									double d = s.fv;
									if (s.fbw == 32)
									{
										float f = static_cast<float>(d);
										switch (inst.operation)
										{
											case VerificationOperation::FloatingTrunc:
												f = std::trunc(f);
												break;
											case VerificationOperation::FloatingFloor:
												f = std::floor(f);
												break;
											case VerificationOperation::FloatingCeil:
												f = std::ceil(f);
												break;
											case VerificationOperation::FloatingRound:
												f = std::round(f);
												break;
											case VerificationOperation::FloatingNegate:
												f = -f;
												break;
											default: break;
										}
										d = static_cast<double>(f);
									}
									else
									{
										switch (inst.operation)
										{
											case VerificationOperation::FloatingTrunc:
												d = std::trunc(d);
												break;
											case VerificationOperation::FloatingFloor:
												d = std::floor(d);
												break;
											case VerificationOperation::FloatingCeil:
												d = std::ceil(d);
												break;
											case VerificationOperation::FloatingRound:
												d = std::round(d);
												break;
											case VerificationOperation::FloatingNegate:
												d = -d;
												break;
											default: break;
										}
									}
									out = PureEvalVal{PureEvalVal::Kind::Float, 0, d, s.fbw};
									break;
								}
							case VerificationOperation::FloatingAdd:
							case VerificationOperation::FloatingSubtract:
							case VerificationOperation::FloatingMultiply:
							case VerificationOperation::FloatingDivide:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									const std::uint32_t bw =
										(rty && rty->bit_width > 0) ? rty->bit_width : 64u;
									if (a.kind != PureEvalVal::Kind::Float
									    || b.kind != PureEvalVal::Kind::Float)
										return {};
									out = eval_ieee_bin(inst.operation, a.fv, b.fv, bw);
									if (out.kind == PureEvalVal::Kind::Invalid)
										return {};
									break;
								}
							case VerificationOperation::FloatingEqual:
							case VerificationOperation::FloatingNotEqual:
							case VerificationOperation::FloatingLess:
							case VerificationOperation::FloatingLessEqual:
							case VerificationOperation::FloatingGreater:
							case VerificationOperation::FloatingGreaterEqual:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									if (a.kind != PureEvalVal::Kind::Float
									    || b.kind != PureEvalVal::Kind::Float)
										return {};
									bool r = false;
									switch (inst.operation)
									{
										case VerificationOperation::FloatingEqual:
											r = (a.fv == b.fv);
											break;
										case VerificationOperation::FloatingNotEqual:
											r = (a.fv != b.fv);
											break;
										case VerificationOperation::FloatingLess:
											r = (a.fv < b.fv);
											break;
										case VerificationOperation::FloatingLessEqual:
											r = (a.fv <= b.fv);
											break;
										case VerificationOperation::FloatingGreater:
											r = (a.fv > b.fv);
											break;
										case VerificationOperation::FloatingGreaterEqual:
											r = (a.fv >= b.fv);
											break;
										default: break;
									}
									out = PureEvalVal{PureEvalVal::Kind::Int, r ? 1 : 0, 0.0, 0};
									break;
								}
							case VerificationOperation::LogicalNot:
								{
									const PureEvalVal a = gop(0);
									if (a.kind != PureEvalVal::Kind::Int)
										return {};
									out = PureEvalVal{
										PureEvalVal::Kind::Int, a.iv == 0 ? 1 : 0, 0.0, 0};
									break;
								}
							case VerificationOperation::CheckedNegate:
							case VerificationOperation::WrappingNegate:
								{
									const PureEvalVal a = gop(0);
									if (a.kind != PureEvalVal::Kind::Int || !rty)
										return {};
									KernelInt128 r = 0;
									if (inst.operation == VerificationOperation::CheckedNegate)
									{
										if (!CheckedNeg128(a.iv, r)
										    || !FitsIntType(r, rty->bit_width, rty->is_signed))
											return {};
										out = PureEvalVal{PureEvalVal::Kind::Int, r, 0.0, 0};
									}
									else
									{
										out = wrap_int(
											KernelUInt128{0} - static_cast<KernelUInt128>(a.iv),
											rty->bit_width, rty->is_signed);
										if (out.kind == PureEvalVal::Kind::Invalid)
											return {};
									}
									break;
								}
							case VerificationOperation::CheckedAdd:
							case VerificationOperation::WrappingAdd:
							case VerificationOperation::CheckedSubtract:
							case VerificationOperation::WrappingSubtract:
							case VerificationOperation::CheckedMultiply:
							case VerificationOperation::WrappingMultiply:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									if (a.kind != PureEvalVal::Kind::Int
									    || b.kind != PureEvalVal::Kind::Int || !rty)
										return {};
									KernelInt128 r = 0;
									if (inst.operation == VerificationOperation::CheckedAdd)
									{
										if (!CheckedAdd128(a.iv, b.iv, r)
										    || !FitsIntType(r, rty->bit_width, rty->is_signed))
											return {};
										out = PureEvalVal{PureEvalVal::Kind::Int, r, 0.0, 0};
									}
									else if (inst.operation
									         == VerificationOperation::CheckedSubtract)
									{
										if (!CheckedSub128(a.iv, b.iv, r)
										    || !FitsIntType(r, rty->bit_width, rty->is_signed))
											return {};
										out = PureEvalVal{PureEvalVal::Kind::Int, r, 0.0, 0};
									}
									else if (inst.operation
									         == VerificationOperation::CheckedMultiply)
									{
										if (!CheckedMul128(a.iv, b.iv, r)
										    || !FitsIntType(r, rty->bit_width, rty->is_signed))
											return {};
										out = PureEvalVal{PureEvalVal::Kind::Int, r, 0.0, 0};
									}
									else
									{
										const KernelUInt128 ua = static_cast<KernelUInt128>(a.iv);
										const KernelUInt128 ub = static_cast<KernelUInt128>(b.iv);
										KernelUInt128       ur = 0;
										if (inst.operation == VerificationOperation::WrappingAdd)
											ur = ua + ub;
										else if (inst.operation
										         == VerificationOperation::WrappingSubtract)
											ur = ua - ub;
										else
											ur = ua * ub;
										out = wrap_int(ur, rty->bit_width, rty->is_signed);
										if (out.kind == PureEvalVal::Kind::Invalid)
											return {};
									}
									break;
								}
							case VerificationOperation::Divide:
							case VerificationOperation::Remainder:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									if (a.kind != PureEvalVal::Kind::Int
									    || b.kind != PureEvalVal::Kind::Int || b.iv == 0 || !rty
									    || !HasCompactIntBounds(rty->bit_width, rty->is_signed))
										return {};
									if (!rty->is_signed && (a.iv < 0 || b.iv < 0))
										return {};
									if (rty->is_signed
									    && a.iv == TypeMin128(rty->bit_width, true) && b.iv == -1)
										return {};
									const KernelInt128 r =
										inst.operation == VerificationOperation::Divide
											? (a.iv / b.iv)
											: (a.iv % b.iv);
									out = PureEvalVal{PureEvalVal::Kind::Int, r, 0.0, 0};
									break;
								}
							case VerificationOperation::BitAnd:
							case VerificationOperation::BitOr:
							case VerificationOperation::BitXor:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									if (a.kind != PureEvalVal::Kind::Int
									    || b.kind != PureEvalVal::Kind::Int || !rty)
										return {};
									const KernelUInt128 ua = static_cast<KernelUInt128>(a.iv);
									const KernelUInt128 ub = static_cast<KernelUInt128>(b.iv);
									KernelUInt128       ur = 0;
									if (inst.operation == VerificationOperation::BitAnd)
										ur = ua & ub;
									else if (inst.operation == VerificationOperation::BitOr)
										ur = ua | ub;
									else
										ur = ua ^ ub;
									out = wrap_int(ur, rty->bit_width, rty->is_signed);
									if (out.kind == PureEvalVal::Kind::Invalid)
										return {};
									break;
								}
							case VerificationOperation::Equal:
							case VerificationOperation::NotEqual:
							case VerificationOperation::Less:
							case VerificationOperation::LessEqual:
							case VerificationOperation::Greater:
							case VerificationOperation::GreaterEqual:
								{
									const PureEvalVal a = gop(0);
									const PureEvalVal b = gop(1);
									if (a.kind != PureEvalVal::Kind::Int
									    || b.kind != PureEvalVal::Kind::Int)
										return {};
									bool r = false;
									switch (inst.operation)
									{
										case VerificationOperation::Equal: r = (a.iv == b.iv); break;
										case VerificationOperation::NotEqual:
											r = (a.iv != b.iv);
											break;
										case VerificationOperation::Less: r = (a.iv < b.iv); break;
										case VerificationOperation::LessEqual:
											r = (a.iv <= b.iv);
											break;
										case VerificationOperation::Greater:
											r = (a.iv > b.iv);
											break;
										case VerificationOperation::GreaterEqual:
											r = (a.iv >= b.iv);
											break;
										default: break;
									}
									out = PureEvalVal{PureEvalVal::Kind::Int, r ? 1 : 0, 0.0, 0};
									break;
								}
							case VerificationOperation::Call:
							case VerificationOperation::SpecCall:
								{
									std::vector<PureEvalVal> cargs;
									cargs.reserve(inst.operand_count);
									for (std::uint32_t k = 0; k < inst.operand_count; ++k)
									{
										const PureEvalVal av = gop(k);
										if (av.kind == PureEvalVal::Kind::Invalid)
											return {};
										cargs.push_back(av);
									}
									out = EvalPureIrFunction(inst.callee, cargs, fuel, depth + 1);
									if (out.kind == PureEvalVal::Kind::Invalid)
										return {};
									break;
								}
							case VerificationOperation::Assume:
							case VerificationOperation::RefinementCheck:
								{
									const PureEvalVal cv = gop(0);
									if (cv.kind == PureEvalVal::Kind::Int && cv.iv == 0)
										return {};
									break;
								}
							case VerificationOperation::Assert:
							case VerificationOperation::EnsuresCheck:
							case VerificationOperation::TerminationCheck:
							case VerificationOperation::LoopInvariant:
							case VerificationOperation::StructInvariant:
							case VerificationOperation::Discard:
								break;
							default: return {};
						}
						if (inst.result.IsValid() && inst.result.value < vals.size()
						    && out.kind != PureEvalVal::Kind::Invalid)
							vals[inst.result.value] = out;
						iid = inst.next;
					}

					const VerificationTerminator& term = blk.terminator;
					if (term.kind == VerificationTerminatorKind::Return)
					{
						if (term.value.IsValid() && term.value.value < vals.size())
							result = vals[term.value.value];
						break;
					}
					if (term.kind == VerificationTerminatorKind::Jump)
					{
						if (term.edge_count < 1 || term.first_edge >= fn.edges.size())
							return {};
						prev_blk = cur_blk;
						cur_blk  = fn.edges[term.first_edge].to.value;
					}
					else if (term.kind == VerificationTerminatorKind::Branch)
					{
						if (!term.value.IsValid() || term.value.value >= vals.size()
						    || vals[term.value.value].kind != PureEvalVal::Kind::Int)
							return {};
						const bool                 cond = vals[term.value.value].iv != 0;
						const VerificationEdgeKind want =
							cond ? VerificationEdgeKind::True : VerificationEdgeKind::False;
						std::uint32_t next_b = ~0u;
						for (std::uint32_t k = 0; k < term.edge_count; ++k)
						{
							const std::uint32_t ei = term.first_edge + k;
							if (ei < fn.edges.size() && fn.edges[ei].kind == want)
							{
								next_b = fn.edges[ei].to.value;
								break;
							}
						}
						if (next_b == ~0u)
							return {};
						prev_blk = cur_blk;
						cur_blk  = next_b;
					}
					else
						return {};
				}
				if (result.kind != PureEvalVal::Kind::Invalid && m_pure_memo.size() < 4096)
					m_pure_memo.emplace(std::move(mkey), result);
				return result;
			}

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
				if (const VerificationTypeId vtid = m_fn.values[v.value].type;
				    vtid.IsValid() && vtid.value < m_module.types.size())
				{
					const auto vk = m_module.types[vtid.value].kind;
					if (vk == VerificationTypeKind::Float || vk == VerificationTypeKind::UntypedFloat
					    || vk == VerificationTypeKind::Error)
						return lf;
				}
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
							if (def.type.IsValid() && def.type.value < m_module.types.size()
							    && m_module.types[def.type.value].kind != VerificationTypeKind::Bool
							    && (!def.in_wrapping || WrappingInstIsExact(def, st)))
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
						case VerificationOperation::WrappingNegate:
							{
								if (def.operation == VerificationOperation::WrappingNegate
								    && !WrappingInstIsExact(def, st))
									break;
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
						case VerificationOperation::WrappingAdd:
						case VerificationOperation::WrappingSubtract:
							{
								const bool is_wrap =
									def.operation == VerificationOperation::WrappingAdd
									|| def.operation == VerificationOperation::WrappingSubtract;
								if (is_wrap && !WrappingInstIsExact(def, st))
									break;
								LinearForm a = ExtractLinearForm(op(0), st, allow_intern, depth + 1);
								LinearForm b = ExtractLinearForm(op(1), st, allow_intern, depth + 1);
								if (a.valid && b.valid)
								{
									const bool is_sub =
										def.operation == VerificationOperation::CheckedSubtract
										|| def.operation == VerificationOperation::WrappingSubtract;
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
						case VerificationOperation::WrappingMultiply:
							{
								if (def.operation == VerificationOperation::WrappingMultiply
								    && !WrappingInstIsExact(def, st))
									break;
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
						case VerificationOperation::SpecCall:
							{
								if (auto sit = st.val_spec_atom.find(v.value);
								    sit != st.val_spec_atom.end())
								{
									lf.valid = true;
									lf.terms.emplace_back(sit->second, 1);
									return lf;
								}
								if (allow_intern)
								{
									if (auto sid = ReconstructImmutableSpecTerm(v, st, true))
									{
										lf.valid = true;
										lf.terms.emplace_back(*sid, 1);
										return lf;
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
				const IrState::LinearFactMeta        cm   = MakeLinearFactMeta(c);
				const std::size_t                    nf   = st.linear_facts.size();
				const IrState::LinearFactMeta* const meta = st.linear_fact_meta.data();
				for (std::size_t i = 0u; i < nf; ++i)
				{
					const IrState::LinearFactMeta& em = meta[i];
					if (em.terms_hash == cm.terms_hash && em.len == cm.len
					    && em.first_var == cm.first_var && st.linear_facts[i].terms == c.terms)
					{
						if (c.rhs < st.linear_facts[i].rhs)
						{
							st.linear_facts[i].rhs = c.rhs;
							++st.linear_facts_epoch;
						}
						return;
					}
				}
				if (nf >= 512u)
					return;
				st.linear_facts.push_back(c);
				st.linear_fact_meta.push_back(cm);
				++st.linear_facts_epoch;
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
				auto tighten_atom_iv = [&](std::uint32_t aid, OptInterval cur, OptInterval iv) -> bool
				{
					if (aid >= m_atoms.size() || !iv.known)
						return false;
					const OptInterval next = IntersectOptIv(cur, iv, st.contradictory);
					if (st.contradictory)
						return true;
					const bool tighter = !cur.known || next.lo > cur.lo || next.hi < cur.hi;
					const AtomKey& ak  = m_atoms[aid];
					auto write_if_missing_or_wider =
						[&](FlatSortedMap<std::uint32_t, OptInterval>& m,
						    std::uint32_t                              id) -> bool
					{
						auto it = m.find(id);
						if (it == m.end() || !it->second.known)
						{
							m[id] = next;
							return true;
						}
						if (next.lo > it->second.lo || next.hi < it->second.hi)
						{
							it->second = next;
							return true;
						}
						return false;
					};
					switch (ak.kind)
					{
						case KernelIrVarKind::Value:
							{
								write_if_missing_or_wider(st.val_iv, ak.id);
								bool alias_tighter = false;
								if (auto pit = st.val_place_alias.find(ak.id);
								    pit != st.val_place_alias.end())
								{
									const OptInterval pcur =
										EvalPlaceIv(PlaceId::FromIndex(pit->second), st);
									const OptInterval pnext =
										IntersectOptIv(pcur, iv, st.contradictory);
									if (st.contradictory || !pcur.known || pnext.lo > pcur.lo
									    || pnext.hi < pcur.hi)
									{
										st.place_iv[pit->second] = pnext;
										alias_tighter            = true;
									}
								}
								return tighter || alias_tighter || st.contradictory;
							}
						case KernelIrVarKind::Place:
							write_if_missing_or_wider(st.place_iv, ak.id);
							return tighter;
						case KernelIrVarKind::ValueLength:
							write_if_missing_or_wider(st.val_len_iv, ak.id);
							return tighter;
						case KernelIrVarKind::PlaceLength:
							write_if_missing_or_wider(st.place_len_iv, ak.id);
							return tighter;
						default: return false;
					}
				};

				auto stored_missing_or_wider = [&](std::uint32_t aid, OptInterval iv) -> bool
				{
					if (aid >= m_atoms.size() || !iv.known)
						return false;
					const AtomKey& ak = m_atoms[aid];
					auto check = [&](const FlatSortedMap<std::uint32_t, OptInterval>& m,
					                 std::uint32_t                                    id) -> bool
					{
						auto it = m.find(id);
						return it == m.end() || !it->second.known || iv.lo > it->second.lo
						    || iv.hi < it->second.hi;
					};
					switch (ak.kind)
					{
						case KernelIrVarKind::Value:
							if (check(st.val_iv, ak.id))
								return true;
							if (auto pit = st.val_place_alias.find(ak.id);
							    pit != st.val_place_alias.end() && check(st.place_iv, pit->second))
								return true;
							return false;
						case KernelIrVarKind::Place: return check(st.place_iv, ak.id);
						case KernelIrVarKind::ValueLength: return check(st.val_len_iv, ak.id);
						case KernelIrVarKind::PlaceLength: return check(st.place_len_iv, ak.id);
						default: return false;
					}
				};

				auto apply_linear_bound_constraint = [&](const KernelLinearConstraint& c) -> bool
				{
					const std::size_t n = c.terms.size();
					if (n == 0u || n > 4u)
						return false;
					OptInterval  ivs[4];
					KernelInt128 term_min[4];
					bool         min_ok[4] = {};
					std::size_t  bad_cnt   = 0u;
					auto refresh_terms = [&]()
					{
						bad_cnt = 0u;
						for (std::size_t i = 0u; i < n; ++i)
						{
							ivs[i]    = get_atom_iv(c.terms[i].first);
							min_ok[i] = false;
							if (!ivs[i].known)
							{
								++bad_cnt;
								continue;
							}
							const KernelInt128 ci = c.terms[i].second;
							const KernelInt128 ep = ci > 0 ? ivs[i].lo : ivs[i].hi;
							if (CheckedMul128(ci, ep, term_min[i]))
								min_ok[i] = true;
							else
								++bad_cnt;
						}
					};
					refresh_terms();
					if (bad_cnt > 1u)
						return false;
					bool changed = false;
					for (std::size_t j = 0u; j < n && !st.contradictory; ++j)
					{
						if (bad_cnt > 1u)
							break;
						if (bad_cnt == 1u && min_ok[j])
							continue;
						if (!ivs[j].known)
							continue;
						KernelInt128 other_min = 0;
						bool         ok        = true;
						for (std::size_t i = 0u; i < n; ++i)
						{
							if (i == j)
								continue;
							if (!min_ok[i] || !CheckedAdd128(other_min, term_min[i], other_min))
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
						const KernelInt128 cj  = c.terms[j].second;
						const OptInterval  cur = ivs[j];
						if (cj > 0)
						{
							KernelInt128 hi = 0;
							if (FloorDiv128(bound, cj, hi))
							{
								const OptInterval next_iv =
									OptInterval::Range(cur.lo, std::min(cur.hi, hi));
								if (hi < cur.hi
								    || stored_missing_or_wider(c.terms[j].first, next_iv))
								{
									if (tighten_atom_iv(c.terms[j].first, cur, next_iv))
									{
										changed = true;
										if (!st.contradictory)
											refresh_terms();
									}
								}
							}
						}
						else if (cj < 0 && cj != kI128Min && bound != kI128Min)
						{
							KernelInt128 lo = 0;
							if (CeilDiv128(-bound, -cj, lo))
							{
								const OptInterval next_iv =
									OptInterval::Range(std::max(cur.lo, lo), cur.hi);
								if (lo > cur.lo
								    || stored_missing_or_wider(c.terms[j].first, next_iv))
								{
									if (tighten_atom_iv(c.terms[j].first, cur, next_iv))
									{
										changed = true;
										if (!st.contradictory)
											refresh_terms();
									}
								}
							}
						}
					}
					return changed;
				};

				for (int pass = 0; pass < 2 && !st.contradictory; ++pass)
				{
					bool any_changed = false;
					for (const KernelLinearConstraint& c: st.linear_facts)
						if (apply_linear_bound_constraint(c))
							any_changed = true;
					if (!any_changed)
						break;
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
				bool           drop_relational = false,
				std::uint32_t  merge_tag       = 0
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

				auto join_iv_map = [&](const FlatSortedMap<std::uint32_t, OptInterval>& ma,
				                       const FlatSortedMap<std::uint32_t, OptInterval>& mb,
				                       FlatSortedMap<std::uint32_t, OptInterval>&       mo)
				{
					mo.reserve(std::min(ma.size(), mb.size()));
					auto ia = ma.begin();
					auto ib = mb.begin();
					while (ia != ma.end() && ib != mb.end())
					{
						if (ia->first < ib->first)
							++ia;
						else if (ib->first < ia->first)
							++ib;
						else
						{
							if (ia->second.known && ib->second.known
							    && !(widen
							         && (ib->second.lo < ia->second.lo
							             || ib->second.hi > ia->second.hi)))
								mo.append_sorted(ia->first, JoinOptIv(ia->second, ib->second));
							++ia;
							++ib;
						}
					}
				};
				join_iv_map(a.val_iv, b.val_iv, out.val_iv);
				{
					out.place_iv.reserve(std::min(a.place_iv.size(), b.place_iv.size()));
					auto ia = a.place_iv.begin();
					auto ib = b.place_iv.begin();
					while (ia != a.place_iv.end() && ib != b.place_iv.end())
					{
						if (ia->first < ib->first)
							++ia;
						else if (ib->first < ia->first)
							++ib;
						else
						{
							const std::uint32_t k  = ia->first;
							const OptInterval&  va = ia->second;
							const OptInterval&  vb = ib->second;
							if (va.known && vb.known)
							{
								if (!widen || (vb.lo >= va.lo && vb.hi <= va.hi))
									out.place_iv.append_sorted(k, JoinOptIv(va, vb));
								else if (!drop_relational && k < m_fn.places.size())
								{
									const OptInterval decl =
										KernelDeclaredInterval(m_module, m_fn.places[k].type);
									if (decl.known)
									{
										const KernelInt128 lo = vb.lo < va.lo ? decl.lo : va.lo;
										const KernelInt128 hi = vb.hi > va.hi ? decl.hi : va.hi;
										if (lo <= hi && (lo > decl.lo || hi < decl.hi))
											out.place_iv.append_sorted(
												k, OptInterval::Range(lo, hi)
											);
									}
								}
							}
							++ia;
							++ib;
						}
					}
				}
				join_iv_map(a.val_len_iv, b.val_len_iv, out.val_len_iv);
				join_iv_map(a.place_len_iv, b.place_len_iv, out.place_len_iv);
				join_iv_map(a.region_elem_iv, b.region_elem_iv, out.region_elem_iv);

				auto join_f_map = [&](const FlatSortedMap<std::uint32_t, IrFloatBounds>& ma,
				                      const FlatSortedMap<std::uint32_t, IrFloatBounds>& mb,
				                      FlatSortedMap<std::uint32_t, IrFloatBounds>&       mo)
				{
					mo.reserve(std::min(ma.size(), mb.size()));
					auto ia = ma.begin();
					auto ib = mb.begin();
					while (ia != ma.end() && ib != mb.end())
					{
						if (ia->first < ib->first)
							++ia;
						else if (ib->first < ia->first)
							++ib;
						else
						{
							const IrFloatBounds& fa = ia->second;
							const IrFloatBounds& fb = ib->second;
							if (widen
							    && ((fa.has_lo && (!fb.has_lo || fb.lo < fa.lo))
							        || (fa.has_hi && (!fb.has_hi || fb.hi > fa.hi))))
							{
								if (fa.finite && fb.finite)
								{
									IrFloatBounds fin_only;
									fin_only.finite = true;
									mo.append_sorted(ia->first, fin_only);
								}
							}
							else
							{
								const IrFloatBounds jf = JoinFloatBounds(fa, fb);
								if (jf.finite || jf.has_lo || jf.has_hi)
									mo.append_sorted(ia->first, jf);
							}
							++ia;
							++ib;
						}
					}
				};
				join_f_map(a.val_float, b.val_float, out.val_float);
				join_f_map(a.place_float, b.place_float, out.place_float);

				auto join_u32_map = [&](const FlatSortedMap<std::uint32_t, std::uint32_t>& ma,
				                        const FlatSortedMap<std::uint32_t, std::uint32_t>& mb,
				                        FlatSortedMap<std::uint32_t, std::uint32_t>&       mo)
				{
					mo.reserve(std::min(ma.size(), mb.size()));
					auto ia = ma.begin();
					auto ib = mb.begin();
					while (ia != ma.end() && ib != mb.end())
					{
						if (ia->first < ib->first)
							++ia;
						else if (ib->first < ia->first)
							++ib;
						else
						{
							if (ia->second == ib->second)
								mo.append_sorted(ia->first, ia->second);
							++ia;
							++ib;
						}
					}
				};
				join_u32_map(a.val_place_alias, b.val_place_alias, out.val_place_alias);
				join_u32_map(a.val_len_of_val, b.val_len_of_val, out.val_len_of_val);
				join_u32_map(a.val_len_of_place, b.val_len_of_place, out.val_len_of_place);
				join_u32_map(a.place_alias, b.place_alias, out.place_alias);
				join_u32_map(a.place_len_alias, b.place_len_alias, out.place_len_alias);
				join_u32_map(a.val_saved_place, b.val_saved_place, out.val_saved_place);

				{
					out.array_ver.reserve(a.array_ver.size() + b.array_ver.size());
					auto ia = a.array_ver.begin();
					auto ib = b.array_ver.begin();
					while (ia != a.array_ver.end() || ib != b.array_ver.end())
					{
						std::uint32_t p  = 0u;
						std::uint64_t va = 0ULL;
						std::uint64_t vb = 0ULL;
						if (ib == b.array_ver.end()
						    || (ia != a.array_ver.end() && ia->first < ib->first))
						{
							p  = ia->first;
							va = ia->second;
							++ia;
						}
						else if (ia == a.array_ver.end() || ib->first < ia->first)
						{
							p  = ib->first;
							vb = ib->second;
							++ib;
						}
						else
						{
							p  = ia->first;
							va = ia->second;
							vb = ib->second;
							++ia;
							++ib;
						}
						if (va == vb)
							out.array_ver.append_sorted(p, va);
						else
							out.array_ver.append_sorted(
								p,
								0x4000000000000000ULL
									| (static_cast<std::uint64_t>(merge_tag) << 30)
									| static_cast<std::uint64_t>(p)
							);
					}
				}

				if (drop_relational)
				{
					// Even under aggressive widening (`drop_relational`), exact-equal
					// intersection of `linear_facts` (`a ∩ b`) is strictly shrinking and
					// finite-height, while preserving immutable entry `requires` equalities
					// (e.g. `num_vars == vars.len`, `trail.len == vars.len`) across big loops.
					const std::size_t                    na = a.linear_facts.size();
					const std::size_t                    nb = b.linear_facts.size();
					const IrState::LinearFactMeta* const ma = a.linear_fact_meta.data();
					const IrState::LinearFactMeta* const mb = b.linear_fact_meta.data();
					for (std::size_t i = 0u; i < na; ++i)
					{
						const auto& m_i = ma[i];
						const auto& la  = a.linear_facts[i];
						for (std::size_t j = 0u; j < nb; ++j)
							if (mb[j].terms_hash == m_i.terms_hash && mb[j].len == m_i.len
							    && mb[j].first_var == m_i.first_var
							    && LinearConstraintEqual(la, b.linear_facts[j]))
							{
								AddLinearFact(out, la);
								break;
							}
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
				FlatSortedMap<std::uint32_t, OptInterval> iv_cache_a;
				FlatSortedMap<std::uint32_t, OptInterval> iv_cache_b;
				auto match_in_facts = [&](const KernelLinearConstraint&              target,
				                          const IrState::LinearFactMeta&             tmeta,
				                          const IrState&                             other,
				                          FlatSortedMap<std::uint32_t, OptInterval>& other_iv_cache,
				                          KernelInt128&                              out_rhs) -> bool
				{
					bool                                 found = false;
					const std::size_t                    no    = other.linear_facts.size();
					const IrState::LinearFactMeta* const mo    = other.linear_fact_meta.data();
					for (std::size_t j = 0u; j < no; ++j)
						if (mo[j].terms_hash == tmeta.terms_hash && mo[j].len == tmeta.len
						    && mo[j].first_var == tmeta.first_var
						    && other.linear_facts[j].terms == target.terms)
						{
							if (!found || other.linear_facts[j].rhs < out_rhs)
								out_rhs = other.linear_facts[j].rhs;
							found = true;
						}
					if (found)
					{
						if (out_rhs > target.rhs && !widen && target.terms.size() <= 2
						    && IsLinearConEntailedByIr(target, other, &other_iv_cache))
							out_rhs = target.rhs;
						return true;
					}
					KernelLinearConstraint can;
					if (canon_constraint_in(target, other, can) && !can.terms.empty())
					{
						const IrState::LinearFactMeta cmeta = MakeLinearFactMeta(can);
						for (std::size_t j = 0u; j < no; ++j)
							if (mo[j].terms_hash == cmeta.terms_hash && mo[j].len == cmeta.len
							    && mo[j].first_var == cmeta.first_var
							    && other.linear_facts[j].terms == can.terms)
							{
								if (!found || other.linear_facts[j].rhs < out_rhs)
									out_rhs = other.linear_facts[j].rhs;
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
							OptInterval iv;
							if (auto it = other_iv_cache.find(aid); it != other_iv_cache.end())
								iv = it->second;
							else
							{
								iv                  = EvalAtomIvConst(aid, other);
								other_iv_cache[aid] = iv;
							}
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
					if (!found && !widen && IsLinearConEntailedByIr(target, other, &other_iv_cache))
					{
						out_rhs = target.rhs;
						found   = true;
					}
					return found;
				};
				for (std::size_t i = 0u; i < a.linear_facts.size(); ++i)
				{
					const auto&  la        = a.linear_facts[i];
					KernelInt128 min_b_rhs = 0;
					if (!match_in_facts(la, a.linear_fact_meta[i], b, iv_cache_b, min_b_rhs))
						continue;
					if (widen && min_b_rhs > la.rhs)
						continue;
					KernelLinearConstraint joined = la;
					joined.rhs                    = std::max(la.rhs, min_b_rhs);
					AddLinearFact(out, joined);
				}
				if (!widen)
				{
					for (std::size_t i = 0u; i < b.linear_facts.size(); ++i)
					{
						const auto&  lb        = b.linear_facts[i];
						KernelInt128 min_a_rhs = 0;
						if (!match_in_facts(lb, b.linear_fact_meta[i], a, iv_cache_a, min_a_rhs))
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
					auto join_aliased_facts = [&](const IrState&                             src_st,
					                              const IrState&                             other_st,
					                              FlatSortedMap<std::uint32_t, OptInterval>& other_cache)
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
							const std::uint64_t root_bit =
								std::uint64_t{1} << (root_aid & 63u);
							for (std::size_t fi = 0u; fi < src_st.linear_facts.size(); ++fi)
							{
								if ((src_st.linear_fact_meta[fi].var_mask & root_bit) == 0u)
									continue;
								const auto& lf        = src_st.linear_facts[fi];
								bool        has_root  = false;
								bool        has_alias = false;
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
								sub                                 = NormalizeLinearConstraint(sub);
								const IrState::LinearFactMeta smeta = MakeLinearFactMeta(sub);
								KernelInt128                  other_rhs = 0;
								if (!match_in_facts(sub, smeta, other_st, other_cache, other_rhs))
									continue;
								sub.rhs = std::max(sub.rhs, other_rhs);
								AddLinearFact(out, sub);
							}
						}
					};
					join_aliased_facts(a, b, iv_cache_b);
					join_aliased_facts(b, a, iv_cache_a);
					// Preserve `Place(p) <= Place(q)` when a branch assigns distinct exact
					// constants to `p` correlated with a branch-split interval on `q`
					// (e.g. `m = 2; if (max_len >= 10) m = 10;` => `m <= max_len`) and joining
					// their intervals independently would lose the ordering!
					{
						std::size_t                added_iv_rel = 0;
						std::vector<std::uint32_t> diff_places;
						for (const auto& [pid, aiv]: a.place_iv)
						{
							if (!aiv.known || aiv.lo != aiv.hi)
								continue;
							auto bit = b.place_iv.find(pid);
							if (bit == b.place_iv.end() || !bit->second.known
							    || bit->second.lo != bit->second.hi)
								continue;
							if (aiv.lo != bit->second.lo)
								diff_places.push_back(pid);
						}
						for (std::uint32_t p: diff_places)
						{
							if (added_iv_rel >= 8)
								break;
							const OptInterval ap = EvalPlaceIv(PlaceId::FromIndex(p), a);
							const OptInterval bp = EvalPlaceIv(PlaceId::FromIndex(p), b);
							const OptInterval op = EvalPlaceIv(PlaceId::FromIndex(p), out);
							if (!ap.known || !bp.known || !op.known)
								continue;
							for (const auto& [q, oq]: out.place_iv)
							{
								if (added_iv_rel >= 8)
									break;
								if (q == p || !oq.known)
									continue;
								const OptInterval aq = EvalPlaceIv(PlaceId::FromIndex(q), a);
								const OptInterval bq = EvalPlaceIv(PlaceId::FromIndex(q), b);
								if (!aq.known || !bq.known
								    || (aq.lo == bq.lo && aq.hi == bq.hi))
									continue;
								if (ap.hi <= aq.lo && bp.hi <= bq.lo && op.hi > oq.lo)
								{
									const std::uint32_t pa =
										InternAtom(AtomKey{KernelIrVarKind::Place, p});
									const std::uint32_t qa =
										InternAtom(AtomKey{KernelIrVarKind::Place, q});
									AddLinearFact(
										out, KernelLinearConstraint{{{pa, 1}, {qa, -1}}, 0});
									++added_iv_rel;
								}
								else if (aq.hi <= ap.lo && bq.hi <= bp.lo && oq.hi > op.lo)
								{
									const std::uint32_t pa =
										InternAtom(AtomKey{KernelIrVarKind::Place, p});
									const std::uint32_t qa =
										InternAtom(AtomKey{KernelIrVarKind::Place, q});
									AddLinearFact(
										out, KernelLinearConstraint{{{qa, 1}, {pa, -1}}, 0});
									++added_iv_rel;
								}
							}
						}
					}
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
				for (const auto& geq: a.guarded_elem_eqs)
					if (std::find(b.guarded_elem_eqs.begin(), b.guarded_elem_eqs.end(), geq)
					    != b.guarded_elem_eqs.end())
						out.guarded_elem_eqs.push_back(geq);
				for (const auto& [vk, sa]: a.val_spec_atom)
					if (auto it = b.val_spec_atom.find(vk);
					    it != b.val_spec_atom.end() && it->second == sa)
						out.val_spec_atom[vk] = sa;
				for (std::uint32_t sa: a.spec_atoms)
					if (std::find(b.spec_atoms.begin(), b.spec_atoms.end(), sa)
					    != b.spec_atoms.end())
						out.spec_atoms.push_back(sa);
				for (const auto& zk: a.zero_init_vers)
					if (b.zero_init_vers.count(zk) != 0)
						out.zero_init_vers.insert(zk);
				for (const auto& ew: a.elem_writes)
					if (std::find(b.elem_writes.begin(), b.elem_writes.end(), ew)
					    != b.elem_writes.end())
						out.elem_writes.push_back(ew);
				for (const auto& ff: a.forall_facts)
					if (std::find(b.forall_facts.begin(), b.forall_facts.end(), ff)
					    != b.forall_facts.end())
						out.forall_facts.push_back(ff);
				for (const auto& [p, mr]: a.place_mod)
				{
					auto it = b.place_mod.find(p);
					if (it == b.place_mod.end())
						continue;
					const auto [m1, r1] = mr;
					const auto [m2, r2] = it->second;
					auto gcd_pos = [](KernelInt128 x, KernelInt128 y) -> KernelInt128
					{
						if (x < 0)
							x = -x;
						if (y < 0)
							y = -y;
						while (y != 0)
						{
							const KernelInt128 t = x % y;
							x                    = y;
							y                    = t;
						}
						return x;
					};
					if (m1 == 0 && m2 == 0)
					{
						if (r1 == r2)
							out.place_mod[p] = {0, r1};
						else if (r1 >= 0 && r2 >= 0)
						{
							const KernelInt128 d = r1 > r2 ? (r1 - r2) : (r2 - r1);
							if (d > 1)
								out.place_mod[p] = {d, r1 % d};
						}
					}
					else if (m1 == 0 && m2 > 1 && r1 >= 0)
					{
						const KernelInt128 diff = r1 >= r2 ? (r1 - r2) : (r2 - r1);
						const KernelInt128 g    = gcd_pos(m2, diff);
						if (g > 1)
							out.place_mod[p] = {g, r2 % g};
					}
					else if (m2 == 0 && m1 > 1 && r2 >= 0)
					{
						const KernelInt128 diff = r2 >= r1 ? (r2 - r1) : (r1 - r2);
						const KernelInt128 g    = gcd_pos(m1, diff);
						if (g > 1)
							out.place_mod[p] = {g, r1 % g};
					}
					else if (m1 > 1 && m2 > 1)
					{
						const KernelInt128 g = gcd_pos(m1, m2);
						if (g > 1 && (r1 % g) == (r2 % g))
							out.place_mod[p] = {g, r1 % g};
					}
				}
				for (const auto& [aid, mr]: a.atom_mod)
				{
					auto it = b.atom_mod.find(aid);
					if (it == b.atom_mod.end())
						continue;
					if (mr.first == it->second.first && mr.second == it->second.second)
						out.atom_mod[aid] = mr;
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
				if (auto paid = FindAtom(AtomKey{KernelIrVarKind::Place, pid.value}))
					st.atom_mod.erase(*paid);
				if (auto plaid = FindAtom(AtomKey{KernelIrVarKind::PlaceLength, pid.value}))
					st.atom_mod.erase(*plaid);
				for (auto it = st.val_spec_atom.begin(); it != st.val_spec_atom.end();)
					it = SpecTermUsesPlace(it->second, pid.value) ? st.val_spec_atom.erase(it)
					                                              : std::next(it);
				st.spec_atoms.erase(
					std::remove_if(
						st.spec_atoms.begin(),
						st.spec_atoms.end(),
						[&](std::uint32_t sa) { return SpecTermUsesPlace(sa, pid.value); }),
					st.spec_atoms.end());
				st.elem_writes.erase(
					std::remove_if(
						st.elem_writes.begin(),
						st.elem_writes.end(),
						[&](const IrState::ElemWrite& ew)
						{
							return ew.seq_place == pid.value
							    || LinearFormUsesPlace(ew.idx_lf, pid.value)
							    || LinearFormUsesPlace(ew.val_lf, pid.value);
						}),
					st.elem_writes.end());
				st.forall_facts.erase(
					std::remove_if(
						st.forall_facts.begin(),
						st.forall_facts.end(),
						[&](const IrState::IrForallFact& ff)
						{
							if (LinearFormUsesPlace(ff.lo_lf, pid.value)
							    || LinearFormUsesPlace(ff.hi_lf, pid.value))
								return true;
							for (const auto& [kp, slf]: ff.place_subst)
								if (LinearFormUsesPlace(slf, pid.value))
									return true;
							if (ff.place_subst.count(pid.value) == 0
							    && ForallSubBlockUsesPlace(ff.forall_inst, pid.value))
								return true;
							return false;
						}),
					st.forall_facts.end());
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
				st.guarded_elem_eqs.erase(
					std::remove_if(
						st.guarded_elem_eqs.begin(),
						st.guarded_elem_eqs.end(),
						[&](const IrState::GuardedElemEq& g)
						{ return g.seq_place == pid.value || g.guard_place == pid.value; }),
					st.guarded_elem_eqs.end());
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
				const bool          has_alias_rep = !alias_children.empty();
				const std::uint32_t alias_rep_val = has_alias_rep ? alias_children[0] : 0u;

				std::vector<std::uint32_t> len_children;
				for (const auto& [q, r]: st.place_len_alias)
					if (r == pid.value && q != pid.value)
						len_children.push_back(q);
				std::sort(len_children.begin(), len_children.end());
				const bool          has_len_rep = !len_children.empty();
				const std::uint32_t len_rep_val = has_len_rep ? len_children[0] : 0u;

				// Collect immutable SSA values aliased to `pid`'s pre-mutation value (e.g.,
				// loop-header `decreases` snapshots `v_old = Load(scan)` before `scan = ...`):
				// if no surviving Place alias exists, re-root linear facts onto the earliest
				// surviving SSA value so `v_old < d_start <= scan_new` survives overwriting `scan`!
				std::vector<std::uint32_t> val_children;
				for (const auto& [v, r]: st.val_place_alias)
					if (r == pid.value)
						val_children.push_back(v);
				std::sort(val_children.begin(), val_children.end());
				const bool          has_val_rep = !has_alias_rep && !val_children.empty();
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
						else if (has_alias_rep)
						{
							it->second = alias_rep_val;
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
				if (has_alias_rep)
				{
					for (std::size_t ci = 1; ci < alias_children.size(); ++ci)
						st.place_alias[alias_children[ci]] = alias_rep_val;
				}
				st.place_len_alias.erase(pid.value);
				for (auto it = st.place_len_alias.begin(); it != st.place_len_alias.end();)
					it = (it->second == pid.value) ? st.place_len_alias.erase(it) : std::next(it);
				if (has_len_rep)
				{
					for (std::size_t ci = 1; ci < len_children.size(); ++ci)
						st.place_len_alias[len_children[ci]] = len_rep_val;
				}
				const auto p_aid  = FindAtom(AtomKey{KernelIrVarKind::Place, pid.value});
				const auto pl_aid = FindAtom(AtomKey{KernelIrVarKind::PlaceLength, pid.value});
				const std::optional<std::uint32_t> rep_aid =
					has_alias_rep
						? std::optional<std::uint32_t>(
							  InternAtom(AtomKey{KernelIrVarKind::Place, alias_rep_val}))
						: std::nullopt;
				const std::optional<std::uint32_t> len_rep_aid =
					has_len_rep
						? std::optional<std::uint32_t>(
							  InternAtom(AtomKey{KernelIrVarKind::PlaceLength, len_rep_val}))
						: std::nullopt;

				// Substitute `p_aid -> rep_aid` and `pl_aid -> len_rep_aid` when surviving
				// alias representatives exist, AND perform bounded 1-step Fourier-Motzkin
				// elimination on `p_aid` (`(+p + R1 <= c1) + (-p + R2 <= c2) => R1 + R2 <= c1 + c2`)
				// so transitive inequalities like `parent < idx < heap.len => parent < heap.len`
				// survive overwriting `idx`!
				std::vector<KernelLinearConstraint> derived_facts;
				if (p_aid || pl_aid)
				{
					std::optional<std::uint32_t> eff_rep_aid = rep_aid;
					if (!eff_rep_aid && p_aid)
					{
						// Also detect exact linear equalities `p_aid == eq_aid` (both
						// `p_aid - eq_aid <= 0` and `eq_aid - p_aid <= 0`) to a surviving
						// `Place` atom (e.g. loop `decreases` snapshot `scan_old == scan`),
						// so exact equality substitution preserves all facts in O(N) before
						// pairwise Fourier-Motzkin elimination runs!
						std::unordered_set<std::uint32_t> le_p;
						std::unordered_set<std::uint32_t> ge_p;
						for (const auto& lf: st.linear_facts)
						{
							if (lf.terms.size() != 2 || lf.rhs != 0)
								continue;
							if (lf.terms[0].first == *p_aid && lf.terms[0].second == 1
							    && lf.terms[1].second == -1)
								ge_p.insert(lf.terms[1].first);
							else if (lf.terms[1].first == *p_aid && lf.terms[1].second == 1
							         && lf.terms[0].second == -1)
								ge_p.insert(lf.terms[0].first);
							else if (lf.terms[0].first == *p_aid && lf.terms[0].second == -1
							         && lf.terms[1].second == 1)
								le_p.insert(lf.terms[1].first);
							else if (lf.terms[1].first == *p_aid && lf.terms[1].second == -1
							         && lf.terms[0].second == 1)
								le_p.insert(lf.terms[0].first);
						}
						std::uint32_t best_eq = ~0u;
						for (std::uint32_t cand: le_p)
						{
							if (cand == *p_aid || ge_p.count(cand) == 0 || cand >= m_atoms.size()
							    || m_atoms[cand].kind != KernelIrVarKind::Place)
								continue;
							if (cand < best_eq)
								best_eq = cand;
						}
						if (best_eq != ~0u)
							eff_rep_aid = best_eq;
					}
					auto push_derived_unique = [&](KernelLinearConstraint&& cand, std::size_t cap)
					{
						if (cand.terms.empty() || derived_facts.size() >= cap)
							return;
						for (const auto& ex: st.linear_facts)
							if (ex.terms == cand.terms && ex.rhs <= cand.rhs)
								return;
						for (auto& df: derived_facts)
							if (df.terms == cand.terms)
							{
								if (cand.rhs < df.rhs)
									df.rhs = cand.rhs;
								return;
							}
						derived_facts.push_back(std::move(cand));
					};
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
								if (!eff_rep_aid)
									return false;
								out.terms.emplace_back(*eff_rep_aid, k);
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
					if (eff_rep_aid || len_rep_aid)
					{
						for (const auto& lf: st.linear_facts)
						{
							KernelLinearConstraint sc;
							if (subst_atom(lf, sc))
								push_derived_unique(std::move(sc), 64);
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
							if (lf.terms.size() != 2 || derived_facts.size() >= 64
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
								push_derived_unique(std::move(sc), 64);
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
									if (k == 1 && pos_p.size() < 20)
										pos_p.push_back(&lf);
									else if (k == -1 && neg_p.size() < 20)
										neg_p.push_back(&lf);
									break;
								}
							}
						}
						for (const KernelLinearConstraint* cp: pos_p)
						{
							for (const KernelLinearConstraint* cn: neg_p)
							{
								if (derived_facts.size() >= 96)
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
									push_derived_unique(std::move(elim), 96);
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
									if (derived_facts.size() >= 96 || iv_derived >= 8)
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
										push_derived_unique(std::move(elim), 96);
										++iv_derived;
									}
								}
							}
							KernelInt128 neg_lo = 0;
							if (tight_lo && CheckedNeg128(old_p_iv.lo, neg_lo))
							{
								for (const KernelLinearConstraint* cp: pos_p)
								{
									if (derived_facts.size() >= 96 || iv_derived >= 8)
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
										push_derived_unique(std::move(elim), 96);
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
				const std::uint64_t kill_mask =
					(p_aid ? (std::uint64_t{1} << (*p_aid & 63u)) : 0u)
					| (pl_aid ? (std::uint64_t{1} << (*pl_aid & 63u)) : 0u);
				if (kill_mask != 0u)
				{
					const std::size_t nf = st.linear_facts.size();
					std::size_t       w  = 0u;
					for (std::size_t r = 0u; r < nf; ++r)
					{
						if ((st.linear_fact_meta[r].var_mask & kill_mask) != 0u
						    && mentions(st.linear_facts[r]))
							continue;
						if (w != r)
						{
							st.linear_facts[w]     = std::move(st.linear_facts[r]);
							st.linear_fact_meta[w] = st.linear_fact_meta[r];
						}
						++w;
					}
					if (w != nf)
					{
						st.linear_facts.resize(w);
						st.linear_fact_meta.resize(w);
						++st.linear_facts_epoch;
					}
				}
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
				if (has_alias_rep && rep_aid)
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
				if (has_len_rep && len_rep_aid)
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

			void InvalidateRegion(
				RegionId      rid,
				IrState&      st,
				std::uint64_t ver_tag
			) const
			{
				if (!rid.IsValid())
					return;
				st.mem_written_in_block = true;
				auto is_unknown_alias_reg = [&](std::uint32_t r) -> bool
				{
					for (RegionId ur: m_fn.unknown_alias_regions)
						if (ur.IsValid() && ur.value == r)
							return true;
					return false;
				};
				auto param_disjoint = [&](std::uint32_t r) -> bool
				{
					if (r >= m_fn.regions.size())
						return false;
					const VerificationRegion& reg = m_fn.regions[r];
					if (reg.kind != VerificationRegionKind::Parameter)
						return true;
					if (!reg.root.IsValid() || reg.root.value >= m_fn.symbols.size())
						return false;
					const VerificationSymbol& sym = m_fn.symbols[reg.root.value];
					return sym.noalias || sym.out;
				};
				// If `unknown_alias_regions` is non-empty and we write to any non-global
				// region, the unknown-origin region may alias it (and any other non-global
				// region), matching `MayAliasRegions`.
				if (!m_fn.unknown_alias_regions.empty() && rid.value < m_fn.regions.size()
				    && m_fn.regions[rid.value].kind != VerificationRegionKind::Global)
				{
					InvalidateUnknownWrite(st, ver_tag);
					return;
				}
				std::unordered_set<std::uint32_t> affected;
				std::vector<std::uint32_t>        work;
				affected.insert(rid.value);
				work.push_back(rid.value);
				bool touches_unknown = false;
				while (!work.empty())
				{
					const std::uint32_t cur = work.back();
					work.pop_back();
					if ((cur < m_fn.regions.size()
					     && m_fn.regions[cur].kind == VerificationRegionKind::Unknown)
					    || is_unknown_alias_reg(cur))
						touches_unknown = true;
					if (cur < m_fn.regions.size()
					    && m_fn.regions[cur].kind == VerificationRegionKind::Parameter
					    && !param_disjoint(cur))
					{
						for (std::uint32_t ri = 0; ri < m_fn.regions.size(); ++ri)
							if (ri != cur
							    && m_fn.regions[ri].kind == VerificationRegionKind::Parameter
							    && !param_disjoint(ri) && affected.insert(ri).second)
								work.push_back(ri);
					}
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
					InvalidateUnknownWrite(st, ver_tag);
					return;
				}
				for (std::uint32_t r: affected)
					st.region_elem_iv.erase(r);
				st.const_elem_iv.clear();
				st.val_elem_key.clear();
				st.guarded_elem_eqs.clear();
				// Bump collision-free 64-bit version and drop stale McCarthy/zero-init entries
				// for every place whose region is in `affected`.
				const std::uint64_t opaque_ver =
					0x8000000000000000ULL | (ver_tag & 0x3FFFFFFFFFFFFFFFULL);
				std::unordered_set<std::uint32_t> affected_places;
				for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
				{
					if (m_fn.places[pi].region.IsValid()
					    && affected.count(m_fn.places[pi].region.value) != 0)
					{
						st.array_ver[pi] = opaque_ver;
						affected_places.insert(pi);
					}
				}
				if (!affected_places.empty())
				{
					st.elem_writes.erase(
						std::remove_if(
							st.elem_writes.begin(),
							st.elem_writes.end(),
							[&](const IrState::ElemWrite& ew)
							{ return affected_places.count(ew.seq_place) != 0; }),
						st.elem_writes.end());
					for (auto zit = st.zero_init_vers.begin(); zit != st.zero_init_vers.end();)
						zit = (affected_places.count(zit->first) != 0)
						        ? st.zero_init_vers.erase(zit)
						        : std::next(zit);
				}
				// Element writes to a region (`WriteRegion`) can only mutate address-taken
				// places in the region, NOT the fat-pointer `.len` of a slice parameter/local.
				for (PlaceId ap: m_fn.address_taken_places)
					if (ap.IsValid() && ap.value < m_fn.places.size()
					    && m_fn.places[ap.value].region.IsValid()
					    && affected.count(m_fn.places[ap.value].region.value) != 0)
						InvalidatePlace(ap, st);
			}

			void InvalidateUnknownWrite(IrState& st, std::uint64_t ver_tag) const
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
				const std::uint64_t opaque_ver =
					0x8000000000000000ULL | (ver_tag & 0x3FFFFFFFFFFFFFFFULL);
				// Bump version for EVERY place in the function (including places still at
				// default version 0 not yet in `st.array_ver`!) except immutable const globals.
				for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
				{
					const RegionId pr = m_fn.places[pi].region;
					if (pr.IsValid() && pr.value < m_fn.regions.size()
					    && m_fn.regions[pr.value].kind == VerificationRegionKind::Global
					    && m_fn.regions[pr.value].has_const_element_range)
						continue;
					st.array_ver[pi] = opaque_ver;
				}
				st.elem_writes.clear();
				st.zero_init_vers.clear();
				st.const_elem_iv.clear();
				st.val_elem_key.clear();
				st.guarded_elem_eqs.clear();
			}

			void EliminateStateDisjs(
				IrState&                                                     st,
				std::optional<std::pair<std::uint32_t, KernelInt128>> excl_pc = std::nullopt
			) const
			{
				if ((st.state_disjs.empty() && st.disj_facts.empty()) || st.contradictory)
					return;
				auto arm_consistent =
					[&](const FlatSortedMap<std::uint32_t, OptInterval>&           arm,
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
				auto apply_arm = [&](const FlatSortedMap<std::uint32_t, OptInterval>& arm,
				                     const std::vector<KernelLinearConstraint>&       arm_lin)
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
				if (!st.state_disjs.empty())
				{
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
				// Sound disjunctive syllogism on `st.disj_facts` (survives merges even when
				// `state_disjs` was discharged on one branch of an earlier short-circuit `if`):
				// if all states in `st` refute arm A, then arm B holds unconditionally!
				if (!st.disj_facts.empty() && !st.contradictory)
				{
					auto lin_arm_refuted = [&](const std::vector<KernelLinearConstraint>& arm) -> bool
					{
						for (const auto& c: arm)
						{
							if (c.terms.empty())
							{
								if (c.rhs < 0)
									return true;
								continue;
							}
							KernelInt128 lo = 0;
							bool         ok = true;
							for (const auto& [aid, k]: c.terms)
							{
								if (k == 0)
									continue;
								const OptInterval iv = EvalAtomIvConst(aid, st);
								if (!iv.known)
								{
									ok = false;
									break;
								}
								const KernelInt128 ep = k > 0 ? iv.lo : iv.hi;
								KernelInt128       p  = 0;
								if (!CheckedMul128(k, ep, p) || !CheckedAdd128(lo, p, lo))
								{
									ok = false;
									break;
								}
							}
							if (ok && lo > c.rhs)
								return true;
						}
						return false;
					};
					for (int pass = 0; pass < 2 && !st.contradictory; ++pass)
					{
						bool added_any = false;
						const auto snap = st.disj_facts;
						for (const auto& [da, db]: snap)
						{
							const bool ref_a = lin_arm_refuted(da);
							const bool ref_b = lin_arm_refuted(db);
							if (ref_a && ref_b)
							{
								st.contradictory = true;
								break;
							}
							if (ref_a)
							{
								for (const auto& c: db)
								{
									const std::size_t before = st.linear_facts.size();
									AddLinearFact(st, c);
									if (st.linear_facts.size() != before)
										added_any = true;
								}
							}
							else if (ref_b)
							{
								for (const auto& c: da)
								{
									const std::size_t before = st.linear_facts.size();
									AddLinearFact(st, c);
									if (st.linear_facts.size() != before)
										added_any = true;
								}
							}
						}
						if (!added_any)
							break;
						PropagateLinearBounds(st);
					}
				}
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
							else if (eff == VerificationOperation::Equal)
							{
								if (ri.known)
									TightenValAndAlias(lv, ri, st);
								if (li.known)
									TightenValAndAlias(rv, li, st);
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
										// Record exact congruence `x % d == r` (`x >= 0`, `d > 1`, `0 <= r < d`)
										// into `st.atom_mod`, and when `r == 0`, soundly sharpen
										// tracked pure `ret == (x / d) * m` relations to `d*ret == m*x`!
										{
											auto check_rem_eq = [&](ValueId            rv_expr,
											                        const OptInterval& r_iv)
											{
												if (!r_iv.known || r_iv.lo != r_iv.hi
												    || r_iv.lo < 0 || !rv_expr.IsValid()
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
												const ValueId arg_v =
													m_fn.operands[ri_i.first_operand];
												const OptInterval arg_iv = EvalValIv(arg_v, st);
												const OptInterval d_iv   = EvalValIv(
                                                    m_fn.operands[ri_i.first_operand + 1], st);
												const LinearForm alf =
													ExtractLinearForm(arg_v, st, false);
												if (!arg_iv.known || arg_iv.lo < 0 || !d_iv.known
												    || d_iv.lo != d_iv.hi || d_iv.lo <= 1
												    || r_iv.lo >= d_iv.lo || !alf.valid
												    || alf.constant != 0 || alf.terms.size() != 1
												    || alf.terms[0].second != 1)
													return;
												const std::uint32_t arg_aid = alf.terms[0].first;
												st.atom_mod[arg_aid]        = {d_iv.lo, r_iv.lo};
												if (r_iv.lo == 0)
												{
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
												}
											};
											check_rem_eq(lv, ri);
											check_rem_eq(rv, li);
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
											// Soundly discharge any `state_disjs` or `disj_facts`
											// arm whose linear constraints imply `lf == rf`
											// (contradicted by `lf != rf`): the surviving arm holds!
											if (MakeDiffLe(lf, rf, 0, le_ab)
											    && MakeDiffLe(rf, lf, 0, le_ba))
											{
												auto arm_implies_eq =
													[&](const std::vector<KernelLinearConstraint>&
													        lin) -> bool
												{
													bool hab = false, hba = false;
													for (const auto& lc: lin)
													{
														if (LinearConstraintImpliedBySingle(
																le_ab, lc))
															hab = true;
														if (LinearConstraintImpliedBySingle(
																le_ba, lc))
															hba = true;
													}
													return hab && hba;
												};
												for (const auto& sd: st.state_disjs)
												{
													const bool ca = arm_implies_eq(sd.lin_a);
													const bool cb = arm_implies_eq(sd.lin_b);
													if (ca && cb)
													{
														st.contradictory = true;
														break;
													}
													if (ca)
														for (const auto& lc: sd.lin_b)
															AddLinearFact(st, lc);
													if (cb)
														for (const auto& lc: sd.lin_a)
															AddLinearFact(st, lc);
												}
												const auto saved_df = st.disj_facts;
												for (const auto& [da, db]: saved_df)
												{
													const bool ca = arm_implies_eq(da);
													const bool cb = arm_implies_eq(db);
													if (ca && cb)
													{
														st.contradictory = true;
														break;
													}
													if (ca)
														for (const auto& lc: db)
															AddLinearFact(st, lc);
													if (cb)
														for (const auto& lc: da)
															AddLinearFact(st, lc);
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
				for (const auto& [aid, mr]: src.atom_mod)
					if (dst.atom_mod.count(aid) == 0)
						dst.atom_mod[aid] = mr;
				for (const auto& [vk, sa]: src.val_spec_atom)
					if (dst.val_spec_atom.count(vk) == 0)
						dst.val_spec_atom[vk] = sa;
				for (std::uint32_t sa: src.spec_atoms)
					RegisterSpecAtom(dst, sa);
			}

			void StepInstruction(
				const VerificationInstruction&                                 inst,
				std::uint32_t                                                  inst_idx,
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
							// Modulus `0` represents exact constant `c >= 0` (`x ≡ c (mod m)` for all `m`).
							std::optional<std::pair<KernelInt128, KernelInt128>> next_mod;
							if (sv_i.known && sv_i.lo == sv_i.hi && sv_i.lo >= 0)
							{
								next_mod = {0, sv_i.lo};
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
										    && k1.lo == k1.hi && k1.lo > 1)
										{
											if (auto mit = st.place_mod.find(inst.place.value);
											    mit != st.place_mod.end())
											{
												KernelInt128 cand_m = 0;
												KernelInt128 cand_r = 0;
												if (mit->second.first == 0 && mit->second.second >= 0)
												{
													cand_m = k1.lo;
													cand_r = mit->second.second % k1.lo;
												}
												else if (mit->second.first > 1)
												{
													KernelInt128 a = mit->second.first;
													KernelInt128 b = k1.lo;
													while (b != 0)
													{
														const KernelInt128 t = a % b;
														a                    = b;
														b                    = t;
													}
													if (a > 1)
													{
														cand_m = a;
														cand_r = mit->second.second % a;
													}
												}
												if (cand_m > 1)
												{
													bool mod_safe =
														(si.operation
														 == VerificationOperation::CheckedAdd);
													if (!mod_safe
													    && inst.place.value < m_fn.places.size())
													{
														const VerificationTypeId ptid =
															m_fn.places[inst.place.value].type;
														if (ptid.IsValid()
														    && ptid.value < m_module.types.size())
														{
															const auto& pty =
																m_module.types[ptid.value];
															const auto um =
																static_cast<KernelUInt128>(cand_m);
															const bool is_pow2 =
																(um & (um - 1u)) == 0u;
															if (pty.kind
															        == VerificationTypeKind::Integer
															    && !pty.is_signed
															    && pty.bit_width >= 1
															    && pty.bit_width <= 64 && is_pow2
															    && (pty.bit_width == 64
															        || um
															               <= (KernelUInt128{1}
															                   << pty.bit_width)))
																mod_safe = true;
														}
													}
													if (mod_safe)
														next_mod = {cand_m, cand_r};
												}
											}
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
							std::vector<KernelLinearConstraint>           preserved_facts;
							std::vector<std::uint32_t>                    preserved_spec_atoms;
							std::vector<IrState::ElemWrite>               preserved_elem_writes;
							std::vector<IrState::IrForallFact>            preserved_forall_facts;
							std::unordered_map<std::uint32_t, std::uint32_t> preserved_val_spec;
							bool has_const_affine_shift = false;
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
									KernelInt128 neg_const_delta = 0;
									if (delta_lf.terms.empty() && delta_lf.constant != 0
									    && CheckedNeg128(delta_lf.constant, neg_const_delta))
									{
										has_const_affine_shift = true;
										for (const KernelLinearConstraint& old_c: st.linear_facts)
										{
											bool touches_p = false;
											for (const auto& [vid, coeff]: old_c.terms)
												if (coeff != 0
												    && (vid == paid_pre
												        || AtomUsesPlace(vid, inst.place.value)))
													touches_p = true;
											if (!touches_p)
												continue;
											KernelLinearConstraint nc;
											if (ShiftLinearCon(
													old_c, paid_pre, neg_const_delta, nc)
											    && nc.terms.size() <= 4
											    && preserved_facts.size() < 48)
												preserved_facts.push_back(std::move(nc));
										}
										for (std::uint32_t sa: st.spec_atoms)
										{
											if (!SpecTermUsesPlace(sa, inst.place.value))
												continue;
											std::uint32_t nsa = sa;
											if (ShiftAtomId(sa, paid_pre, neg_const_delta, nsa))
												preserved_spec_atoms.push_back(nsa);
										}
										for (const auto& [vk, sa]: st.val_spec_atom)
										{
											if (!SpecTermUsesPlace(sa, inst.place.value))
												continue;
											std::uint32_t nsa = sa;
											if (ShiftAtomId(sa, paid_pre, neg_const_delta, nsa))
												preserved_val_spec[vk] = nsa;
										}
										for (const auto& ew: st.elem_writes)
										{
											if (ew.seq_place == inst.place.value)
												continue;
											if (!LinearFormUsesPlace(ew.idx_lf, inst.place.value)
											    && !LinearFormUsesPlace(ew.val_lf, inst.place.value))
												continue;
											IrState::ElemWrite new_ew = ew;
											new_ew.idx_lf = ShiftLinearForm(
												ew.idx_lf, paid_pre, neg_const_delta);
											new_ew.val_lf = ShiftLinearForm(
												ew.val_lf, paid_pre, neg_const_delta);
											if (new_ew.idx_lf.valid && new_ew.val_lf.valid)
												preserved_elem_writes.push_back(std::move(new_ew));
										}
										for (const auto& ff: st.forall_facts)
										{
											bool touches =
												LinearFormUsesPlace(ff.lo_lf, inst.place.value)
												|| LinearFormUsesPlace(ff.hi_lf, inst.place.value)
												|| ForallSubBlockUsesPlace(
													ff.forall_inst, inst.place.value);
											for (const auto& [kp, slf]: ff.place_subst)
												if (LinearFormUsesPlace(slf, inst.place.value))
													touches = true;
											if (!touches)
												continue;
											IrState::IrForallFact nff = ff;
											nff.lo_lf = ShiftLinearForm(
												ff.lo_lf, paid_pre, neg_const_delta);
											nff.hi_lf = ShiftLinearForm(
												ff.hi_lf, paid_pre, neg_const_delta);
											bool ok_ff = nff.lo_lf.valid && nff.hi_lf.valid;
											for (auto& [kp, slf]: nff.place_subst)
											{
												slf = ShiftLinearForm(
													slf, paid_pre, neg_const_delta);
												if (!slf.valid)
													ok_ff = false;
											}
											if (ok_ff
											    && nff.place_subst.count(inst.place.value) == 0
											    && ForallSubBlockUsesPlace(
													ff.forall_inst, inst.place.value))
											{
												LinearForm ps;
												ps.valid    = true;
												ps.terms    = {{paid_pre, 1}};
												ps.constant = neg_const_delta;
												nff.place_subst[inst.place.value] = ps;
											}
											if (ok_ff)
												preserved_forall_facts.push_back(std::move(nff));
										}
									}
									else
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
											nc.terms  = old_c.terms;
											nc.rhs    = nrhs;
											bool ok_c = true;
											for (const auto& [did, dc]: delta_lf.terms)
											{
												KernelInt128 p    = 0;
												KernelInt128 negp = 0;
												if (!CheckedMul128(a, dc, p)
												    || !CheckedNeg128(p, negp))
												{
													ok_c = false;
													break;
												}
												nc.terms.emplace_back(did, negp);
											}
											if (ok_c)
											{
												nc = NormalizeLinearConstraint(nc);
												if (nc.terms.size() <= 4
												    && preserved_facts.size() < 24)
													preserved_facts.push_back(std::move(nc));
											}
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
										    && preserved_facts.size() < 56)
											preserved_facts.push_back(std::move(eq1));
										if (MakeDiffLe(rhs_s, lhs_p, 0, eq2)
										    && preserved_facts.size() < 56)
											preserved_facts.push_back(std::move(eq2));
									}
								}
							}
							std::vector<std::uint32_t> pre_store_snaps;
							for (const auto& [vid, pid]: st.val_place_alias)
								if (pid == inst.place.value && vid != sv.value)
									pre_store_snaps.push_back(vid);
							std::sort(pre_store_snaps.begin(), pre_store_snaps.end());
							if (pre_store_snaps.size() > 4)
								pre_store_snaps.resize(4);
							InvalidatePlace(inst.place, st);
							if (has_const_affine_shift)
							{
								for (std::uint32_t nsa: preserved_spec_atoms)
									RegisterSpecAtom(st, nsa);
								for (const auto& [vk, nsa]: preserved_val_spec)
									st.val_spec_atom[vk] = nsa;
								for (auto& ew: preserved_elem_writes)
									if (st.elem_writes.size() < 16
									    && std::find(st.elem_writes.begin(), st.elem_writes.end(), ew)
									           == st.elem_writes.end())
										st.elem_writes.push_back(std::move(ew));
								for (auto& ff: preserved_forall_facts)
									if (st.forall_facts.size() < 8
									    && std::find(
											   st.forall_facts.begin(), st.forall_facts.end(), ff)
									           == st.forall_facts.end())
										st.forall_facts.push_back(std::move(ff));
							}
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
								const std::uint32_t src_cp = CanonicalPlace(src_pi, st);
								if (src_cp != dst_pi && src_cp != inst.place.value)
									st.place_alias[dst_pi] = src_cp;
								if (dst_pi < m_fn.places.size())
								{
									const VerificationTypeId cptid = m_fn.places[dst_pi].type;
									if (cptid.IsValid() && cptid.value < m_module.types.size()
									    && (m_module.types[cptid.value].kind
									            == VerificationTypeKind::Slice
									        || m_module.types[cptid.value].kind
									               == VerificationTypeKind::Array
									        || m_module.types[cptid.value].kind
									               == VerificationTypeKind::DynamicArray))
									{
										const std::uint32_t src_clp = CanonicalPlaceLen(src_pi, st);
										if (src_clp != dst_pi && src_clp != inst.place.value)
											st.place_len_alias[dst_pi] = src_clp;
									}
								}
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
							// Transfer 2-term linear facts on `Value(sv)` (e.g. midpoint bounds
							// `lo <= mid < hi`) directly onto `Place(inst.place)` so subsequent
							// FM eliminations and joins see `Place`-level inequalities directly.
							if (sv.IsValid())
							{
								if (auto sv_aid = FindAtom(AtomKey{KernelIrVarKind::Value, sv.value}))
								{
									const std::uint32_t paid =
										InternAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
									std::vector<KernelLinearConstraint> copied;
									for (const auto& lf: st.linear_facts)
									{
										if (lf.terms.size() != 2 || copied.size() >= 8)
											continue;
										int pos = -1;
										if (lf.terms[0].first == *sv_aid)
											pos = 0;
										else if (lf.terms[1].first == *sv_aid)
											pos = 1;
										if (pos < 0 || lf.terms[1 - pos].first == paid)
											continue;
										KernelLinearConstraint c = lf;
										c.terms[pos].first       = paid;
										c                        = NormalizeLinearConstraint(c);
										if (!c.terms.empty())
											copied.push_back(std::move(c));
									}
									for (const auto& c: copied)
										AddLinearFact(st, c);
								}
								for (auto& geq: st.guarded_elem_eqs)
									if (geq.guard_val == sv.value && geq.guard_place == ~0u)
										geq.guard_place = inst.place.value;
							}
							// Materialize already-entailed strict progress relations
							// (`v_old < p_new` or `p_new < v_old`) against pre-store snapshots
							// so multi-branch loop back-edge joins preserve strict monotonicity
							// for `decreases` proofs!
							if (!pre_store_snaps.empty())
							{
								const std::uint32_t paid =
									InternAtom(AtomKey{KernelIrVarKind::Place, inst.place.value});
								for (std::uint32_t snap_v: pre_store_snaps)
								{
									const auto vs_aid =
										FindAtom(AtomKey{KernelIrVarKind::Value, snap_v});
									if (!vs_aid || *vs_aid == paid)
										continue;
									const KernelLinearConstraint inc = NormalizeLinearConstraint(
										KernelLinearConstraint{{{*vs_aid, 1}, {paid, -1}}, -1});
									if (AtomLinearEntailed(st, inc))
										AddLinearFact(st, inc);
									const KernelLinearConstraint dec = NormalizeLinearConstraint(
										KernelLinearConstraint{{{paid, 1}, {*vs_aid, -1}}, -1});
									if (AtomLinearEntailed(st, dec))
										AddLinearFact(st, dec);
								}
							}
						}
						else if (inst.region.IsValid())
						{
							// Extract McCarthy element-store metadata BEFORE `InvalidateRegion`!
							// Push BOTH canonical `vlf` AND every provably-equal active `SpecTerm`
							// atom so `elem_writes` is intersection-monotone across fixpoint passes!
							std::vector<IrState::ElemWrite> pending_ews;
							if (inst.operand_count == 2)
							{
								const ValueId target_v = op(0);
								const ValueId rhs_v    = op(1);
								if (target_v.IsValid() && target_v.value < m_fn.values.size())
								{
									const InstructionId td = m_fn.values[target_v.value].definition;
									if (td.IsValid() && td.value < m_fn.instructions.size())
									{
										const auto& ti = m_fn.instructions[td.value];
										if (ti.operation == VerificationOperation::Index
										    && ti.operand_count == 2
										    && ti.first_operand + 1 < m_fn.operands.size())
										{
											std::uint32_t sp = ~0u;
											if (ti.place.IsValid())
												sp = ti.place.value;
											else
											{
												const ValueId sqv = m_fn.operands[ti.first_operand];
												if (auto ait = st.val_place_alias.find(sqv.value);
												    ait != st.val_place_alias.end())
													sp = ait->second;
											}
											if (sp != ~0u)
											{
												LinearForm ilf = NormalizeLinearForm(
													ExtractLinearForm(
														m_fn.operands[ti.first_operand + 1], st,
														true));
												LinearForm vlf = NormalizeLinearForm(
													ExtractLinearForm(rhs_v, st, true));
												if (ilf.valid && vlf.valid)
												{
													const auto vit = st.array_ver.find(sp);
													const std::uint64_t old_ver =
														vit != st.array_ver.end() ? vit->second : 0ULL;
													const std::uint64_t new_ver =
														static_cast<std::uint64_t>(inst_idx) + 1ULL;
													pending_ews.push_back(IrState::ElemWrite{
														sp, old_ver, new_ver, ilf, vlf});
													for (std::uint32_t sa: st.spec_atoms)
													{
														LinearForm slf;
														slf.valid = true;
														slf.terms = {{sa, 1}};
														if (LinearFormEqual(slf, vlf))
															continue;
														KernelLinearConstraint e1, e2;
														if (MakeDiffLe(vlf, slf, 0, e1)
														    && MakeDiffLe(slf, vlf, 0, e2)
														    && AtomLinearEntailed(st, e1)
														    && AtomLinearEntailed(st, e2))
														{
															pending_ews.push_back(
																IrState::ElemWrite{
																	sp, old_ver, new_ver, ilf,
																	std::move(slf)});
															if (pending_ews.size() >= 6)
																break;
														}
													}
												}
											}
										}
									}
								}
							}
							const bool old_was_zero_init =
								!pending_ews.empty()
								&& st.zero_init_vers.count(
									   {pending_ews.front().seq_place,
										pending_ews.front().old_ver})
								       != 0;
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
									InvalidateRegion(
										inst.region, st,
										(static_cast<std::uint64_t>(inst_idx) << 16) | 1ULL);
									st.region_elem_iv[inst.region.value] = joined;
									preserved_region                     = true;
								}
							}
							if (!preserved_region)
								InvalidateRegion(
									inst.region, st,
									(static_cast<std::uint64_t>(inst_idx) << 16) | 1ULL);
							if (!pending_ews.empty())
							{
								st.array_ver[pending_ews.front().seq_place] =
									pending_ews.front().new_ver;
								if (old_was_zero_init)
									st.zero_init_vers.insert(
										{pending_ews.front().seq_place,
										 pending_ews.front().old_ver});
								for (auto& pew: pending_ews)
									if (st.elem_writes.size() < 16
									    && std::find(
											   st.elem_writes.begin(), st.elem_writes.end(), pew)
									           == st.elem_writes.end())
										st.elem_writes.push_back(std::move(pew));
							}
						}
						else
						{
							InvalidateUnknownWrite(
								st, (static_cast<std::uint64_t>(inst_idx) << 16) | 1ULL);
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
										// Array read-over-read congruence: if an earlier load from the
										// exact same unmodified `(base_place, index_place_or_const)` is
										// still live in `st.val_elem_key`, both loads yield equal values.
										for (const auto& [prev_v, prev_k]: st.val_elem_key)
										{
											if (prev_v != inst.result.value && prev_k == *ekey)
											{
												const std::uint32_t a_cur = InternAtom(
													AtomKey{KernelIrVarKind::Value, inst.result.value});
												const std::uint32_t a_prv = InternAtom(
													AtomKey{KernelIrVarKind::Value, prev_v});
												AddLinearFact(
													st,
													NormalizeLinearConstraint(KernelLinearConstraint{
														{{a_cur, 1}, {a_prv, -1}}, 0}));
												AddLinearFact(
													st,
													NormalizeLinearConstraint(KernelLinearConstraint{
														{{a_prv, 1}, {a_cur, -1}}, 0}));
												break;
											}
										}
										st.val_elem_key[inst.result.value] = *ekey;
										if (auto eit = st.const_elem_iv.find(*ekey);
										    eit != st.const_elem_iv.end() && eit->second.known)
										{
											bool dummy = false;
											iv         = IntersectOptIv(iv, eit->second, dummy);
										}
									}
									// Instantiate any active `IrForallFact` at `(seq_place, idx_lf)`
									// when `snap_array_ver` matches current version and `idx_lf` is
									// provably in `[lo_lf, hi_lf]`!
									if (!st.forall_facts.empty())
									{
										const std::uint32_t seq_p =
											inst.place.IsValid() ? inst.place.value : ait->second;
										const LinearForm idx_lf = NormalizeLinearForm(
											ExtractLinearForm(idx_v, st, true));
										if (idx_lf.valid)
										{
											const auto vit = st.array_ver.find(seq_p);
											const std::uint64_t cur_ver =
												vit != st.array_ver.end() ? vit->second : 0ULL;
											const std::uint32_t eaid =
												InternElemTerm(seq_p, cur_ver, idx_lf);
											const std::uint32_t vaid = InternAtom(
												AtomKey{KernelIrVarKind::Value, inst.result.value});
											AddLinearFact(
												st,
												KernelLinearConstraint{{{vaid, 1}, {eaid, -1}}, 0});
											AddLinearFact(
												st,
												KernelLinearConstraint{{{eaid, 1}, {vaid, -1}}, 0});
											const auto ff_snap = st.forall_facts;
											for (const auto& ff: ff_snap)
											{
												const auto fvit = ff.snap_array_ver.find(seq_p);
												const std::uint64_t ff_ver =
													fvit != ff.snap_array_ver.end() ? fvit->second
													                                : 0ULL;
												if (ff_ver != cur_ver)
													continue;
												KernelLinearConstraint c_lo, c_hi;
												if (!MakeDiffLe(ff.lo_lf, idx_lf, 0, c_lo)
												    || !MakeDiffLe(
														idx_lf, ff.hi_lf, ff.inclusive ? 0 : -1,
														c_hi))
													continue;
												if (!AtomLinearEntailed(st, c_lo)
												    || !AtomLinearEntailed(st, c_hi))
													continue;
												const ForallBodyPred bp = EvalForallBodyToAtoms(
													ff.forall_inst, idx_lf, ff.snap_array_ver,
													ff.place_subst, st);
												if (!bp.valid)
													continue;
												bool all_vers_match = true;
												for (std::uint32_t beid: bp.elem_atoms)
												{
													if (!IsElemAtom(beid))
													{
														all_vers_match = false;
														break;
													}
													const ElemTermKey& bek =
														m_elem_terms[m_atoms[beid].id - kElemAtomTag];
													const auto bv_cur =
														st.array_ver.find(bek.seq_place);
													const std::uint64_t bcv =
														bv_cur != st.array_ver.end() ? bv_cur->second
														                             : 0ULL;
													if (bek.ver != bcv)
													{
														all_vers_match = false;
														break;
													}
												}
												if (!all_vers_match)
													continue;
												KernelLinearConstraint b1, b2;
												if (bp.op == VerificationOperation::Equal)
												{
													if (MakeDiffLe(bp.lhs, bp.rhs, 0, b1))
														AddLinearFact(st, b1);
													if (MakeDiffLe(bp.rhs, bp.lhs, 0, b2))
														AddLinearFact(st, b2);
												}
												else if (bp.op == VerificationOperation::LessEqual
												         && MakeDiffLe(bp.lhs, bp.rhs, 0, b1))
													AddLinearFact(st, b1);
												else if (bp.op == VerificationOperation::Less
												         && MakeDiffLe(bp.lhs, bp.rhs, -1, b1))
													AddLinearFact(st, b1);
												else if (bp.op == VerificationOperation::GreaterEqual
												         && MakeDiffLe(bp.rhs, bp.lhs, 0, b1))
													AddLinearFact(st, b1);
												else if (bp.op == VerificationOperation::Greater
												         && MakeDiffLe(bp.rhs, bp.lhs, -1, b1))
													AddLinearFact(st, b1);
												PropagateSpecCongruence(st);
											}
										}
									}
									// Apply guarded callee element postconditions (e.g.
									// `result < 0 || seq[usize(result)] == needle`) once `st`
									// independently refutes the guard (`result >= 0`).
									if (!st.guarded_elem_eqs.empty())
									{
										std::optional<std::uint32_t> idx_place;
										if (sym_key)
											idx_place = static_cast<std::uint32_t>(*sym_key & 0x7FFFFFFFULL);
										const std::uint32_t seq_canon =
											CanonicalPlace(ait->second, st);
										for (const auto& geq: st.guarded_elem_eqs)
										{
											if (!geq.rhs_iv.known)
												continue;
											if (CanonicalPlace(geq.seq_place, st) != seq_canon)
												continue;
											bool idx_matches = false;
											OptInterval giv;
											if (idx_place && geq.guard_place != ~0u
											    && CanonicalPlace(*idx_place, st)
											           == CanonicalPlace(geq.guard_place, st))
											{
												idx_matches = true;
												giv         = EvalPlaceIv(
                                                    PlaceId::FromIndex(geq.guard_place), st);
											}
											else if (geq.guard_val != ~0u && idx_v.IsValid())
											{
												ValueId cv = idx_v;
												for (int d = 0; d < 4; ++d)
												{
													if (cv.value == geq.guard_val)
													{
														idx_matches = true;
														giv         = EvalValIv(cv, st);
														break;
													}
													if (cv.value >= m_fn.values.size())
														break;
													const InstructionId did =
														m_fn.values[cv.value].definition;
													if (!did.IsValid()
													    || did.value >= m_fn.instructions.size())
														break;
													const auto& di = m_fn.instructions[did.value];
													if ((di.operation == VerificationOperation::Convert
													     && !di.in_wrapping && di.type.IsValid()
													     && di.type.value < m_module.types.size()
													     && m_module.types[di.type.value].kind
													            != VerificationTypeKind::Bool)
													    || di.operation
													           == VerificationOperation::Declassify)
													{
														if (di.operand_count >= 1
														    && di.first_operand < m_fn.operands.size())
															cv = m_fn.operands[di.first_operand];
														else
															break;
													}
													else
														break;
												}
											}
											if (!idx_matches || !giv.known)
												continue;
											bool guard_false = false;
											switch (geq.guard_op)
											{
												case VerificationOperation::Less:
													guard_false = (giv.lo >= geq.guard_rhs);
													break;
												case VerificationOperation::LessEqual:
													guard_false = (giv.lo > geq.guard_rhs);
													break;
												case VerificationOperation::Greater:
													guard_false = (giv.hi <= geq.guard_rhs);
													break;
												case VerificationOperation::GreaterEqual:
													guard_false = (giv.hi < geq.guard_rhs);
													break;
												case VerificationOperation::Equal:
													guard_false = (giv.hi < geq.guard_rhs
													               || giv.lo > geq.guard_rhs);
													break;
												case VerificationOperation::NotEqual:
													guard_false = (giv.lo == geq.guard_rhs
													               && giv.hi == geq.guard_rhs);
													break;
												default: break;
											}
											if (guard_false)
											{
												bool dummy = false;
												iv         = IntersectOptIv(iv, geq.rhs_iv, dummy);
											}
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
							// Sound sub-slice upper bound: `SubSliceInBounds` (`0 <= start <= end <= base.len`)
							// is verified before transferring `SubSlice`, so `subslice.len <= base.len`.
							{
								const std::uint32_t vlen_aid = InternAtom(
									AtomKey{KernelIrVarKind::ValueLength, inst.result.value});
								const ValueId base_v = op(0);
								if (base_v.IsValid())
								{
									if (auto ait = st.val_place_alias.find(base_v.value);
									    ait != st.val_place_alias.end())
									{
										const std::uint32_t bp = ait->second;
										const std::uint32_t bcp = CanonicalPlaceLen(bp, st);
										const std::uint32_t bp_aid = InternAtom(
											AtomKey{KernelIrVarKind::PlaceLength, bp});
										AddLinearFact(
											st,
											KernelLinearConstraint{{{vlen_aid, 1}, {bp_aid, -1}}, 0});
										if (bcp != bp)
										{
											const std::uint32_t bcp_aid = InternAtom(
												AtomKey{KernelIrVarKind::PlaceLength, bcp});
											AddLinearFact(
												st,
												KernelLinearConstraint{
													{{vlen_aid, 1}, {bcp_aid, -1}}, 0});
										}
									}
									if (auto base_vl_aid = FindAtom(
											AtomKey{KernelIrVarKind::ValueLength, base_v.value}))
										AddLinearFact(
											st,
											KernelLinearConstraint{
												{{vlen_aid, 1}, {*base_vl_aid, -1}}, 0});
								}
							}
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
										const bool             ok_c1 =
											MakeDiffLe(vlen_lf, diff_lf, 0, c1);
										if (ok_c1)
											AddLinearFact(st, c1);
										const bool ok_c2 = MakeDiffLe(diff_lf, vlen_lf, 0, c2);
										if (ok_c2)
											AddLinearFact(st, c2);
										// Derive <=2-term linear consequences of `vlen == end - start`
										// against existing 2/3-term bounded-coefficient linear facts
										// (e.g. `(vlen - data_end + data_pos <= 0) +
										// (data_end - data_pos - clen <= 0)` => `vlen - clen <= 0`).
										std::vector<KernelLinearConstraint> sub_derived;
										auto bounded_coeffs = [](const KernelLinearConstraint& c)
										{
											for (const auto& [_v, k]: c.terms)
												if (k < -64 || k > 64)
													return false;
											return true;
										};
										auto combine_sub = [&](const KernelLinearConstraint& base_c)
										{
											if (base_c.terms.empty() || base_c.terms.size() > 3
											    || !bounded_coeffs(base_c))
												return;
											for (const auto& lf: st.linear_facts)
											{
												if (lf.terms.size() < 2 || lf.terms.size() > 3
												    || !bounded_coeffs(lf))
													continue;
												KernelInt128 srhs = 0;
												if (!CheckedAdd128(base_c.rhs, lf.rhs, srhs))
													continue;
												KernelLinearConstraint sum;
												sum.rhs   = srhs;
												sum.terms = base_c.terms;
												sum.terms.insert(
													sum.terms.end(), lf.terms.begin(), lf.terms.end());
												sum = NormalizeLinearConstraint(sum);
												if (!sum.terms.empty() && sum.terms.size() <= 2
												    && IsStrictlySortedNonZero(sum.terms)
												    && sub_derived.size() < 16)
													sub_derived.push_back(std::move(sum));
											}
										};
										if (ok_c1 && !c1.terms.empty())
											combine_sub(c1);
										if (ok_c2 && !c2.terms.empty())
											combine_sub(c2);
										for (const auto& sd: sub_derived)
											AddLinearFact(st, sd);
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
								InvalidateRegion(
									inst.region, st,
									(static_cast<std::uint64_t>(inst_idx) << 16) | 1ULL);
							if (inst.place.IsValid())
							{
								const std::uint64_t new_ver =
									static_cast<std::uint64_t>(inst_idx) + 1ULL;
								st.array_ver[inst.place.value] = new_ver;
								if (inst.type.IsValid() && inst.type.value < m_module.types.size())
								{
									const VerificationTypeId etid =
										m_module.types[inst.type.value].element;
									if (etid.IsValid() && etid.value < m_module.types.size())
									{
										const auto ek = m_module.types[etid.value].kind;
										if (ek == VerificationTypeKind::Integer
										    || ek == VerificationTypeKind::Bool
										    || ek == VerificationTypeKind::Enum)
											st.zero_init_vers.insert({inst.place.value, new_ver});
									}
								}
							}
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
							{
								const std::uint32_t alias_p = ait->second;
								st.val_place_alias[inst.result.value] = alias_p;
							}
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
														    && lfa.constant == lfl.constant)
														{
															if (hi_iv.known && a.lo >= 0)
															{
																bool dummy = false;
																out = IntersectOptIv(
																	out,
																	OptInterval::Range(a.lo, hi_iv.hi),
																	dummy);
															}
															// Emit exact integer midpoint linear facts:
															// when `low <= high` and `div_k >= 2`:
															//   `low <= mid <= high`,
															// and when `low < high`:
															//   `mid <= high - 1`.
															const LinearForm lfa_i =
																ExtractLinearForm(op(0), st, true);
															const LinearForm lfhi_i =
																ExtractLinearForm(hi_v, st, true);
															KernelLinearConstraint le_chk;
															if (lfa_i.valid && lfhi_i.valid
															    && MakeDiffLe(lfa_i, lfhi_i, 0, le_chk)
															    && IsLinearConEntailedByIr(le_chk, st))
															{
																LinearForm mid_lf;
																mid_lf.valid = true;
																mid_lf.terms = {
																	{InternAtom(AtomKey{
																		 KernelIrVarKind::Value,
																		 inst.result.value}),
																	 1}};
																KernelLinearConstraint c_lo;
																KernelLinearConstraint c_hi;
																if (MakeDiffLe(lfa_i, mid_lf, 0, c_lo))
																	AddLinearFact(st, c_lo);
																KernelLinearConstraint lt_chk;
																const KernelInt128     ub_off =
																	(MakeDiffLe(lfa_i, lfhi_i, -1, lt_chk)
																	 && IsLinearConEntailedByIr(lt_chk, st))
																		? -1
																		: 0;
																if (MakeDiffLe(
																		mid_lf, lfhi_i, ub_off, c_hi))
																	AddLinearFact(st, c_hi);
															}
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
							    && b.lo <= (KernelInt128{1} << 62))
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
											    mit != st.place_mod.end())
											{
												if (mit->second.first == 0 && mit->second.second >= 0)
													out = OptInterval::Exact(mit->second.second % b.lo);
												else if (mit->second.first > 0
												         && (mit->second.first % b.lo) == 0)
													out = OptInterval::Exact(mit->second.second % b.lo);
											}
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
							std::uint32_t bw = 64u;
							const ValueId v0 = op(0);
							if (v0.IsValid() && v0.value < m_fn.values.size())
							{
								const VerificationTypeId t0 = m_fn.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size()
								    && m_module.types[t0.value].bit_width > 0)
									bw = m_module.types[t0.value].bit_width;
							}
							const OptInterval out =
								EvalBitCountIv(inst.operation, EvalValIv(v0, st), bw);
							set_res_iv(out.known ? out : decl_res);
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
					case VerificationOperation::SimdMismatch32:
						set_res_iv(OptInterval::Range(0, 32));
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
								const bool exact_pair =
									(a.lo == a.hi && b.lo == b.hi && (bw == 32 || bw == 64));
								if (exact_pair)
								{
									double ev = 0.0;
									if (bw == 32)
									{
										const float fa = static_cast<float>(a.lo);
										const float fb = static_cast<float>(b.lo);
										if (inst.operation == VerificationOperation::FloatingAdd)
											ev = static_cast<double>(fa + fb);
										else if (inst.operation
										         == VerificationOperation::FloatingSubtract)
											ev = static_cast<double>(fa - fb);
										else if (inst.operation
										         == VerificationOperation::FloatingMultiply)
											ev = static_cast<double>(fa * fb);
										else if (inst.operation
										             == VerificationOperation::FloatingDivide
										         && fb != 0.0f)
											ev = static_cast<double>(fa / fb);
										else
											ev = std::numeric_limits<double>::quiet_NaN();
									}
									else
									{
										if (inst.operation == VerificationOperation::FloatingAdd)
											ev = a.lo + b.lo;
										else if (inst.operation
										         == VerificationOperation::FloatingSubtract)
											ev = a.lo - b.lo;
										else if (inst.operation
										         == VerificationOperation::FloatingMultiply)
											ev = a.lo * b.lo;
										else if (inst.operation
										             == VerificationOperation::FloatingDivide
										         && b.lo != 0.0)
											ev = a.lo / b.lo;
										else
											ev = std::numeric_limits<double>::quiet_NaN();
									}
									if (std::isfinite(ev))
									{
										lo = hi = ev;
										ok      = true;
									}
								}
								else if (inst.operation == VerificationOperation::FloatingAdd)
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
					case VerificationOperation::WideStore:
					case VerificationOperation::VectorStore:
						{
							bool invalidated_any = false;
							for (std::uint32_t k = 0; k < inst.effect_count; ++k)
							{
								const std::uint32_t eidx = inst.first_effect + k;
								if (eidx >= m_fn.effects.size())
									continue;
								const VerificationEffect& ef = m_fn.effects[eidx];
								const std::uint64_t       tag =
									(static_cast<std::uint64_t>(inst_idx) << 16)
									| (static_cast<std::uint64_t>(k) + 1ULL);
								if (ef.kind == VerificationEffectKind::WritePlace)
									InvalidatePlace(ef.place, st);
								else if (ef.kind == VerificationEffectKind::WriteRegion)
								{
									InvalidateRegion(ef.region, st, tag);
									invalidated_any = true;
								}
								else if (ef.kind == VerificationEffectKind::UnknownWrite)
								{
									InvalidateUnknownWrite(st, tag);
									invalidated_any = true;
								}
							}
							if (!invalidated_any)
							{
								const std::uint64_t tag =
									(static_cast<std::uint64_t>(inst_idx) << 16) | 1ULL;
								if (inst.region.IsValid())
									InvalidateRegion(inst.region, st, tag);
								else
									InvalidateUnknownWrite(st, tag);
							}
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
								const std::uint64_t       tag =
									(static_cast<std::uint64_t>(inst_idx) << 16)
									| (static_cast<std::uint64_t>(k) + 1ULL);
								if (ef.kind == VerificationEffectKind::WritePlace)
									InvalidatePlace(ef.place, st);
								else if (ef.kind == VerificationEffectKind::WriteRegion)
									InvalidateRegion(ef.region, st, tag);
								else if (ef.kind == VerificationEffectKind::UnknownWrite)
									InvalidateUnknownWrite(st, tag);
							}
							if (inst.result.IsValid())
								set_res_iv(decl_res);
							if (inst.callee.IsValid()
							    && inst.callee.value < m_module.functions.size())
							{
								ApplyCalleeEnsures(
									m_module.functions[inst.callee.value], inst, st);
								// Symbolic `SpecCall` canonicalization, 1-step unfolding, and
								// UF congruence directly on VerificationIR:
								if (inst.operation == VerificationOperation::SpecCall
								    && inst.result.IsValid())
								{
									if (auto sid = ReconstructImmutableSpecTerm(
											inst.result, st, true))
									{
										st.val_spec_atom[inst.result.value] = *sid;
										RegisterSpecAtom(st, *sid);
										const std::uint32_t vaid = InternAtom(
											AtomKey{KernelIrVarKind::Value, inst.result.value});
										AddLinearFact(
											st, KernelLinearConstraint{{{vaid, 1}, {*sid, -1}}, 0});
										AddLinearFact(
											st, KernelLinearConstraint{{{*sid, 1}, {vaid, -1}}, 0});
										UnfoldSpecTerm(*sid, st, 0);
										PropagateSpecCongruence(st);
									}
								}
								// Sound pure constant evaluation directly on VerificationIR:
								// when callee is strictly side-effect-free and all arguments are
								// exact constants, evaluate `callee(args)` within bounded fuel!
								if (inst.result.IsValid()
								    && (inst.operation == VerificationOperation::Call
								        || inst.operation == VerificationOperation::SpecCall)
								    && IsPureEvalFunction(inst.callee))
								{
									std::vector<PureEvalVal> cargs;
									bool                     all_const = true;
									cargs.reserve(inst.operand_count);
									for (std::uint32_t k = 0; k < inst.operand_count; ++k)
									{
										const ValueId av = op(k);
										const VerificationType* aty =
											(av.IsValid() && av.value < m_fn.values.size()
											 && m_fn.values[av.value].type.IsValid()
											 && m_fn.values[av.value].type.value
											        < m_module.types.size())
												? &m_module.types[m_fn.values[av.value].type.value]
												: nullptr;
										if (aty && aty->kind == VerificationTypeKind::Float
										    && (aty->bit_width == 32 || aty->bit_width == 64))
										{
											const IrFloatBounds fb = EvalFloat(av, st);
											if (fb.finite && fb.has_lo && fb.has_hi
											    && fb.lo == fb.hi)
												cargs.push_back(PureEvalVal{
													PureEvalVal::Kind::Float, 0, fb.lo,
													aty->bit_width});
											else
											{
												all_const = false;
												break;
											}
										}
										else
										{
											const OptInterval iv = EvalValIv(av, st);
											if (iv.known && iv.lo == iv.hi)
												cargs.push_back(PureEvalVal{
													PureEvalVal::Kind::Int, iv.lo, 0.0, 0});
											else
											{
												all_const = false;
												break;
											}
										}
									}
									if (all_const)
									{
										std::size_t       fuel = 65536u;
										const PureEvalVal pev =
											EvalPureIrFunction(inst.callee, cargs, fuel);
										if (pev.kind == PureEvalVal::Kind::Int)
											TightenValAndAlias(
												inst.result, OptInterval::Exact(pev.iv), st);
										else if (pev.kind == PureEvalVal::Kind::Float
										         && std::isfinite(pev.fv))
											TightenFloatAndAlias(
												inst.result,
												IrFloatBounds{true, true, true, pev.fv, pev.fv},
												st);
									}
								}
							}
							break;
						}
					case VerificationOperation::Assume:
					case VerificationOperation::Assert:
					case VerificationOperation::LoopInvariant:
					case VerificationOperation::StructInvariant:
					case VerificationOperation::RefinementCheck:
						RefineCond(op(0), true, st, pred_states);
						if ((inst.operation == VerificationOperation::Assume
						     || inst.operation == VerificationOperation::Assert
						     || (inst.operation == VerificationOperation::LoopInvariant
						         && inst.invariant_role == VerificationInvariantRole::Assume))
						    && st.forall_facts.size() < 8 && op(0).IsValid()
						    && op(0).value < m_fn.values.size())
						{
							const InstructionId fd = m_fn.values[op(0).value].definition;
							if (fd.IsValid() && fd.value < m_fn.instructions.size())
							{
								const auto& fi = m_fn.instructions[fd.value];
								if (fi.operation == VerificationOperation::Forall
								    && fi.operand_count == 2
								    && fi.first_operand + 1 < m_fn.operands.size()
								    && fi.place.IsValid() && fi.sub_block.IsValid())
								{
									LinearForm lo_lf = NormalizeLinearForm(
										ExtractLinearForm(m_fn.operands[fi.first_operand], st, true));
									LinearForm hi_lf = NormalizeLinearForm(ExtractLinearForm(
										m_fn.operands[fi.first_operand + 1], st, true));
									if (lo_lf.valid && hi_lf.valid)
									{
										IrState::IrForallFact ff;
										ff.forall_inst    = fd.value;
										ff.var_place      = fi.place.value;
										ff.lo_lf          = std::move(lo_lf);
										ff.hi_lf          = std::move(hi_lf);
										ff.inclusive      = (fi.immediate != 0);
										ff.snap_array_ver = st.array_ver;
										if (std::find(
												st.forall_facts.begin(), st.forall_facts.end(), ff)
										    == st.forall_facts.end())
											st.forall_facts.push_back(std::move(ff));
									}
								}
							}
						}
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

			ValueId ResolveCalleePlaceValueInCaller(
				const VerificationFunction&                       callee,
				PlaceId                                           callee_place,
				const std::unordered_map<std::uint32_t, ValueId>& param_map,
				unsigned                                          depth = 0
			) const
			{
				if (depth > 8 || !callee_place.IsValid()
				    || callee_place.value >= callee.places.size())
					return ValueId::Invalid();
				if (auto it = param_map.find(callee_place.value); it != param_map.end())
					return it->second;
				const VerificationPlace& fp = callee.places[callee_place.value];
				if (fp.parent.IsValid())
				{
					const ValueId parent_val =
						ResolveCalleePlaceValueInCaller(callee, fp.parent, param_map, depth + 1);
					if (parent_val.IsValid() && parent_val.value < m_fn.values.size())
					{
						const InstructionId pd = m_fn.values[parent_val.value].definition;
						if (pd.IsValid() && pd.value < m_fn.instructions.size())
						{
							const VerificationInstruction& pi = m_fn.instructions[pd.value];
							if (pi.operation == VerificationOperation::ConstructAggregate
							    && fp.field_index < pi.operand_count
							    && pi.first_operand + fp.field_index < m_fn.operands.size())
								return m_fn.operands[pi.first_operand + fp.field_index];
						}
					}
				}
				return ValueId::Invalid();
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
				if (const VerificationTypeId xtid = callee.values[x.value].type;
				    xtid.IsValid() && xtid.value < m_module.types.size())
				{
					const auto xk = m_module.types[xtid.value].kind;
					if (xk == VerificationTypeKind::Float || xk == VerificationTypeKind::UntypedFloat
					    || xk == VerificationTypeKind::Error)
						return out;
				}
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
							if (const ValueId cv =
							        ResolveCalleePlaceValueInCaller(callee, xi.place, param_map);
							    cv.IsValid())
								return const_cast<IrProvenanceAnalyzer*>(this)->ExtractLinearForm(
									cv, caller_st, allow_intern);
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
					case VerificationOperation::SpecCall:
						if (xi.callee.IsValid() && xi.callee.value < m_module.functions.size())
						{
							std::vector<LinearForm> sargs;
							bool                    all_ok = true;
							sargs.reserve(xi.operand_count);
							for (std::uint32_t k = 0; k < xi.operand_count; ++k)
							{
								LinearForm a = ExtractCalleeLinearForm(
									callee, cop(k), param_map, caller_st, allow_intern,
									call_result, depth + 1, post_call);
								if (!a.valid)
								{
									all_ok = false;
									break;
								}
								sargs.push_back(std::move(a));
							}
							if (all_ok)
							{
								const std::uint32_t sid =
									InternSpecTerm(xi.callee, std::move(sargs));
								out.valid = true;
								out.terms = {{sid, 1}};
								return out;
							}
						}
						return out;
					case VerificationOperation::Phi:
						if (allow_intern && xi.phi_input_count == 2
						    && xi.first_phi_input + 1 < callee.phi_inputs.size())
						{
							const auto& in0 = callee.phi_inputs[xi.first_phi_input];
							const auto& in1 = callee.phi_inputs[xi.first_phi_input + 1];
							auto find_br = [&](BlockId b, BlockId& from,
							                   VerificationEdgeKind& ek) -> bool
							{
								for (const VerificationEdge& e: callee.edges)
									if (e.to == b
									    && (e.kind == VerificationEdgeKind::True
									        || e.kind == VerificationEdgeKind::False))
									{
										from = e.from;
										ek   = e.kind;
										return true;
									}
								return false;
							};
							BlockId              f0, f1;
							VerificationEdgeKind k0 = VerificationEdgeKind::Normal;
							VerificationEdgeKind k1 = VerificationEdgeKind::Normal;
							if (find_br(in0.predecessor, f0, k0)
							    && find_br(in1.predecessor, f1, k1) && f0 == f1 && k0 != k1
							    && f0.IsValid() && f0.value < callee.blocks.size())
							{
								const ValueId bcond = callee.blocks[f0.value].terminator.value;
								const ValueId vt =
									(k0 == VerificationEdgeKind::True) ? in0.value : in1.value;
								const ValueId vf =
									(k0 == VerificationEdgeKind::True) ? in1.value : in0.value;
								if (bcond.IsValid() && bcond.value < callee.values.size())
								{
									const InstructionId cd = callee.values[bcond.value].definition;
									if (cd.IsValid() && cd.value < callee.instructions.size())
									{
										const auto& ci = callee.instructions[cd.value];
										if (ci.operand_count == 2
										    && ci.first_operand + 1 < callee.operands.size())
										{
											LinearForm gl = ExtractCalleeLinearForm(
												callee, callee.operands[ci.first_operand],
												param_map, caller_st, true, call_result, depth + 1,
												post_call);
											LinearForm gr = ExtractCalleeLinearForm(
												callee, callee.operands[ci.first_operand + 1],
												param_map, caller_st, true, call_result, depth + 1,
												post_call);
											KernelLinearConstraint g_le;
											bool                   g_ok = false;
											if (gl.valid && gr.valid)
											{
												if (ci.operation == VerificationOperation::LessEqual)
													g_ok = MakeDiffLe(gl, gr, 0, g_le);
												else if (ci.operation == VerificationOperation::Less)
													g_ok = MakeDiffLe(gl, gr, -1, g_le);
												else if (ci.operation
												         == VerificationOperation::GreaterEqual)
													g_ok = MakeDiffLe(gr, gl, 0, g_le);
												else if (ci.operation
												         == VerificationOperation::Greater)
													g_ok = MakeDiffLe(gr, gl, -1, g_le);
											}
											if (g_ok)
											{
												g_le = NormalizeLinearConstraint(g_le);
												KernelLinearConstraint ng_le;
												const bool has_ng = NegateLinearCon(g_le, ng_le);
												if (AtomLinearEntailed(caller_st, g_le))
													return ExtractCalleeLinearForm(
														callee, vt, param_map, caller_st, true,
														call_result, depth + 1, post_call);
												if (has_ng && AtomLinearEntailed(caller_st, ng_le))
													return ExtractCalleeLinearForm(
														callee, vf, param_map, caller_st, true,
														call_result, depth + 1, post_call);
												LinearForm tl = ExtractCalleeLinearForm(
													callee, vt, param_map, caller_st, true,
													call_result, depth + 1, post_call);
												LinearForm fl = ExtractCalleeLinearForm(
													callee, vf, param_map, caller_st, true,
													call_result, depth + 1, post_call);
												if (tl.valid && fl.valid)
												{
													const std::uint32_t iaid =
														InternIteTerm(g_le, tl, fl);
													out.valid = true;
													out.terms = {{iaid, 1}};
													return out;
												}
											}
										}
									}
								}
							}
						}
						return out;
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
							if (const ValueId cv =
							        ResolveCalleePlaceValueInCaller(callee, def.place, param_map);
							    cv.IsValid())
								return EvalValIv(cv, caller_st);
						}
						return KernelDeclaredInterval(m_module, def.type);
					case VerificationOperation::Member:
						{
							const ValueId bv = cop(0);
							if (bv.IsValid() && bv.value < callee.values.size())
							{
								const InstructionId bdef = callee.values[bv.value].definition;
								if (bdef.IsValid() && bdef.value < callee.instructions.size())
								{
									const VerificationInstruction& bi =
										callee.instructions[bdef.value];
									if (bi.operation == VerificationOperation::ConstructAggregate
									    && def.immediate < bi.operand_count
									    && bi.first_operand + def.immediate < callee.operands.size())
										return EvalCalleeExprIv(
											callee,
											callee.operands[bi.first_operand + def.immediate],
											param_map,
											caller_st,
											depth + 1,
											call_result);
									if ((bi.operation == VerificationOperation::Load
									     || bi.operation == VerificationOperation::Parameter)
									    && bi.place.IsValid())
									{
										if (const ValueId bcv = ResolveCalleePlaceValueInCaller(
												callee, bi.place, param_map);
										    bcv.IsValid() && bcv.value < m_fn.values.size())
										{
											const InstructionId cd =
												m_fn.values[bcv.value].definition;
											if (cd.IsValid() && cd.value < m_fn.instructions.size())
											{
												const VerificationInstruction& ci =
													m_fn.instructions[cd.value];
												if (ci.operation
												        == VerificationOperation::ConstructAggregate
												    && def.immediate < ci.operand_count
												    && ci.first_operand + def.immediate
												           < m_fn.operands.size())
													return EvalValIv(
														m_fn.operands[ci.first_operand
														              + def.immediate],
														caller_st);
											}
										}
									}
								}
							}
							return KernelDeclaredInterval(m_module, def.type);
						}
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
										if (const ValueId cv = ResolveCalleePlaceValueInCaller(
												callee, si.place, param_map);
										    cv.IsValid())
											return EvalLenIv(cv, caller_st);
									}
								}
							}
							return OptInterval::Range(0, static_cast<KernelInt128>(kU64Max));
						}
					case VerificationOperation::Declassify:
						return EvalCalleeExprIv(
							callee, cop(0), param_map, caller_st, depth + 1, call_result);
					case VerificationOperation::Convert:
						{
							const OptInterval src = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval decl = KernelDeclaredInterval(m_module, def.type);
							if (def.type.IsValid() && def.type.value < m_module.types.size()
							    && m_module.types[def.type.value].kind
							           == VerificationTypeKind::Bool)
							{
								if (src.known)
								{
									if (src.lo == 0 && src.hi == 0)
										return OptInterval::Exact(0);
									if (src.lo > 0 || src.hi < 0)
										return OptInterval::Exact(1);
								}
								return OptInterval::Range(0, 1);
							}
							if (!def.in_wrapping)
								return src;
							if (src.known && decl.known && src.lo >= decl.lo && src.hi <= decl.hi)
								return src;
							return decl;
						}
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
					case VerificationOperation::Remainder:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							if (a.known && b.known && a.lo == a.hi && b.lo == b.hi && b.lo != 0
							    && !(a.lo == kI128Min && b.lo == -1))
								return OptInterval::Exact(a.lo % b.lo);
							return KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::CheckedShiftLeft:
					case VerificationOperation::WrappingShiftLeft:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							const OptInterval decl_res = KernelDeclaredInterval(m_module, def.type);
							const std::uint32_t bw =
								(def.type.IsValid() && def.type.value < m_module.types.size())
									? m_module.types[def.type.value].bit_width
									: 0u;
							if (a.known && b.known && b.lo >= 0 && b.hi < 127
							    && (bw == 0 || b.hi < static_cast<KernelInt128>(bw)))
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
								    && (!decl_res.known
								        || (lo >= decl_res.lo && hi <= decl_res.hi)))
									return OptInterval::Range(lo, hi);
							}
							return decl_res;
						}
					case VerificationOperation::ShiftRight:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							const std::uint32_t bw =
								(def.type.IsValid() && def.type.value < m_module.types.size())
									? m_module.types[def.type.value].bit_width
									: 0u;
							if (a.known && b.known && a.lo >= 0 && b.lo >= 0 && b.hi < 127
							    && (bw == 0 || b.hi < static_cast<KernelInt128>(bw)))
							{
								const KernelInt128 lo = static_cast<KernelInt128>(
									static_cast<KernelUInt128>(a.lo)
									>> static_cast<unsigned>(b.hi));
								const KernelInt128 hi = static_cast<KernelInt128>(
									static_cast<KernelUInt128>(a.hi)
									>> static_cast<unsigned>(b.lo));
								return OptInterval::Range(lo, hi);
							}
							return KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::BitAnd:
					case VerificationOperation::BitOr:
					case VerificationOperation::BitXor:
						{
							const OptInterval a = EvalCalleeExprIv(
								callee, cop(0), param_map, caller_st, depth + 1, call_result);
							const OptInterval b = EvalCalleeExprIv(
								callee, cop(1), param_map, caller_st, depth + 1, call_result);
							if (a.known && b.known && a.lo == a.hi && b.lo == b.hi && a.lo >= 0
							    && b.lo >= 0
							    && static_cast<KernelUInt128>(a.lo) <= kU64Max
							    && static_cast<KernelUInt128>(b.lo) <= kU64Max)
							{
								const std::uint64_t ua = static_cast<std::uint64_t>(a.lo);
								const std::uint64_t ub = static_cast<std::uint64_t>(b.lo);
								const std::uint64_t ur =
									(def.operation == VerificationOperation::BitAnd)  ? (ua & ub)
									: (def.operation == VerificationOperation::BitOr) ? (ua | ub)
									                                                  : (ua ^ ub);
								return OptInterval::Exact(static_cast<KernelInt128>(ur));
							}
							return KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::CountTrailingZeros:
					case VerificationOperation::CountLeadingZeros:
					case VerificationOperation::PopCount:
						{
							std::uint32_t bw = 64u;
							const ValueId v0 = cop(0);
							if (v0.IsValid() && v0.value < callee.values.size())
							{
								const VerificationTypeId t0 = callee.values[v0.value].type;
								if (t0.IsValid() && t0.value < m_module.types.size()
								    && m_module.types[t0.value].bit_width > 0)
									bw = m_module.types[t0.value].bit_width;
							}
							const OptInterval a = EvalCalleeExprIv(
								callee, v0, param_map, caller_st, depth + 1, call_result);
							const OptInterval out = EvalBitCountIv(def.operation, a, bw);
							return out.known ? out : KernelDeclaredInterval(m_module, def.type);
						}
					case VerificationOperation::Call:
					case VerificationOperation::SpecCall:
						if (def.callee.IsValid() && IsPureEvalFunction(def.callee))
						{
							std::vector<PureEvalVal> cargs;
							bool                     all_const = true;
							cargs.reserve(def.operand_count);
							for (std::uint32_t k = 0; k < def.operand_count; ++k)
							{
								const ValueId av = cop(k);
								const VerificationType* aty =
									(av.IsValid() && av.value < callee.values.size()
									 && callee.values[av.value].type.IsValid()
									 && callee.values[av.value].type.value < m_module.types.size())
										? &m_module.types[callee.values[av.value].type.value]
										: nullptr;
								if (aty && aty->kind == VerificationTypeKind::Float
								    && (aty->bit_width == 32 || aty->bit_width == 64))
								{
									const IrFloatBounds fb =
										EvalCalleeFloat(callee, av, param_map, caller_st);
									if (fb.finite && fb.has_lo && fb.has_hi && fb.lo == fb.hi)
										cargs.push_back(PureEvalVal{
											PureEvalVal::Kind::Float, 0, fb.lo, aty->bit_width});
									else
									{
										all_const = false;
										break;
									}
								}
								else
								{
									const OptInterval iv = EvalCalleeExprIv(
										callee, av, param_map, caller_st, depth + 1, call_result);
									if (iv.known && iv.lo == iv.hi)
										cargs.push_back(
											PureEvalVal{PureEvalVal::Kind::Int, iv.lo, 0.0, 0});
									else
									{
										all_const = false;
										break;
									}
								}
							}
							if (all_const)
							{
								std::size_t       fuel = 65536u;
								const PureEvalVal pev =
									EvalPureIrFunction(def.callee, cargs, fuel);
								if (pev.kind == PureEvalVal::Kind::Int)
									return OptInterval::Exact(pev.iv);
							}
						}
						return KernelDeclaredInterval(m_module, def.type);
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
				// For same-module non-opaque pure helper functions and imported `pub spec`
				// functions, evaluate single-block or 2-branch pure return summaries directly —
				// ONLY when `callee` has no memory/observable side effects and no
				// parameter/place mutations or conditional `Assume`s in the summarized blocks!
				auto callee_is_pure_summary_eligible = [&]() -> bool
				{
					for (const auto& ef: callee.effects)
						if (ef.kind == VerificationEffectKind::WriteRegion
						    || ef.kind == VerificationEffectKind::UnknownWrite
						    || ef.kind == VerificationEffectKind::Observable)
							return false;
					return true;
				};
				auto block_has_no_place_mut = [&](const VerificationBlock& blk,
				                                  bool allow_param_init_and_assume) -> bool
				{
					for (InstructionId iid = blk.first_instruction;
					     iid.IsValid() && iid.value < callee.instructions.size();
					     iid = callee.instructions[iid.value].next)
					{
						const auto& ins = callee.instructions[iid.value];
						if (ins.operation == VerificationOperation::Assume)
						{
							if (!allow_param_init_and_assume)
								return false;
							continue;
						}
						if (ins.operation == VerificationOperation::Store)
						{
							if (ins.operand_count != 1 || !ins.place.IsValid()
							    || ins.first_operand >= callee.operands.size())
								return false;
							if (param_map.count(ins.place.value) == 0)
								continue;
							if (!allow_param_init_and_assume)
								return false;
							const ValueId sv = callee.operands[ins.first_operand];
							if (!sv.IsValid() || sv.value >= callee.values.size())
								return false;
							const InstructionId sd = callee.values[sv.value].definition;
							if (!sd.IsValid() || sd.value >= callee.instructions.size()
							    || callee.instructions[sd.value].operation
							           != VerificationOperation::Parameter)
								return false;
							continue;
						}
						if (ins.operation == VerificationOperation::WideStore
						    || ins.operation == VerificationOperation::VectorStore
						    || ins.operation == VerificationOperation::AllocateAutomatic
						    || ins.operation == VerificationOperation::Call
						    || ins.operation == VerificationOperation::LemmaCall)
							return false;
					}
					return true;
				};
				if ((!callee.has_explicit_ensures || callee.is_spec)
				    && (!callee.is_imported || callee.is_spec)
				    && !callee.is_extern && callee.entry.IsValid()
				    && callee.entry.value < callee.blocks.size() && call_inst.result.IsValid()
				    && callee_is_pure_summary_eligible()
				    && block_has_no_place_mut(callee.blocks[callee.entry.value], true))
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
						    && fbb_ptr->terminator.value.IsValid()
						    && block_has_no_place_mut(*tbb_ptr, false)
						    && block_has_no_place_mut(*fbb_ptr, false))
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
					for (int d = 0; d < 4; ++d)
					{
						if (!x.IsValid() || x.value >= callee.values.size())
							return false;
						const InstructionId xd = callee.values[x.value].definition;
						if (!xd.IsValid() || xd.value >= callee.instructions.size())
							return false;
						const auto& xi = callee.instructions[xd.value];
						if (xi.operation == VerificationOperation::ReturnResult)
							return true;
						if (((xi.operation == VerificationOperation::Convert && !xi.in_wrapping
						      && xi.type.IsValid() && xi.type.value < m_module.types.size()
						      && m_module.types[xi.type.value].kind != VerificationTypeKind::Bool)
						     || xi.operation == VerificationOperation::Declassify)
						    && xi.operand_count >= 1 && xi.first_operand < callee.operands.size())
						{
							x = callee.operands[xi.first_operand];
							continue;
						}
						return false;
					}
					return false;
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
									else
									{
										// Record general 2-arm linear disjunction `ensures P || Q`
										// (e.g. `min`: `ensures result == a || result == b`) into
										// `caller_st.disj_facts`!
										auto extract_callee_cmp =
											[&](ValueId                             cv,
											    std::vector<KernelLinearConstraint>& dst) -> bool
										{
											dst.clear();
											if (!cv.IsValid() || cv.value >= callee.values.size())
												return false;
											const InstructionId cd =
												callee.values[cv.value].definition;
											if (!cd.IsValid()
											    || cd.value >= callee.instructions.size())
												return false;
											const auto& ci = callee.instructions[cd.value];
											if (ci.operand_count != 2
											    || ci.first_operand + 1 >= callee.operands.size())
												return false;
											const LinearForm l = ExtractCalleeLinearForm(
												callee,
												callee.operands[ci.first_operand],
												param_map,
												caller_st,
												true,
												call_inst.result,
												0,
												true);
											const LinearForm r = ExtractCalleeLinearForm(
												callee,
												callee.operands[ci.first_operand + 1],
												param_map,
												caller_st,
												true,
												call_inst.result,
												0,
												true);
											if (!l.valid || !r.valid)
												return false;
											KernelLinearConstraint c1, c2;
											switch (ci.operation)
											{
												case VerificationOperation::Equal:
													if (MakeDiffLe(l, r, 0, c1)
													    && MakeDiffLe(r, l, 0, c2))
													{
														dst = {c1, c2};
														return true;
													}
													break;
												case VerificationOperation::Less:
													if (MakeDiffLe(l, r, -1, c1))
													{
														dst = {c1};
														return true;
													}
													break;
												case VerificationOperation::LessEqual:
													if (MakeDiffLe(l, r, 0, c1))
													{
														dst = {c1};
														return true;
													}
													break;
												case VerificationOperation::Greater:
													if (MakeDiffLe(r, l, -1, c1))
													{
														dst = {c1};
														return true;
													}
													break;
												case VerificationOperation::GreaterEqual:
													if (MakeDiffLe(r, l, 0, c1))
													{
														dst = {c1};
														return true;
													}
													break;
												default: break;
											}
											return false;
										};
										if (caller_st.disj_facts.size() < 32)
										{
											std::vector<KernelLinearConstraint> arm_a;
											std::vector<KernelLinearConstraint> arm_b;
											if (extract_callee_cmp(bc, arm_a)
											    && extract_callee_cmp(or_rhs_val, arm_b))
												caller_st.disj_facts.emplace_back(
													std::move(arm_a), std::move(arm_b));
										}
										if (call_inst.result.IsValid()
										    && caller_st.guarded_elem_eqs.size() < 8
										    && bcd.IsValid()
										    && bcd.value < callee.instructions.size()
										    && or_rhs_val.value < callee.values.size())
										{
											// Record deferred guarded element equality:
											// `ensures (result < c) || (param_seq[usize(result)] == rhs)`
										const auto& bi = callee.instructions[bcd.value];
										const InstructionId rhd =
											callee.values[or_rhs_val.value].definition;
										if ((bi.operation == VerificationOperation::Less
										     || bi.operation == VerificationOperation::LessEqual
										     || bi.operation == VerificationOperation::Greater
										     || bi.operation == VerificationOperation::GreaterEqual
										     || bi.operation == VerificationOperation::Equal
										     || bi.operation == VerificationOperation::NotEqual)
										    && bi.operand_count == 2
										    && bi.first_operand + 1 < callee.operands.size()
										    && is_ret(callee.operands[bi.first_operand])
										    && rhd.IsValid()
										    && rhd.value < callee.instructions.size())
										{
											const OptInterval grhs_iv = EvalCalleeExprIv(
												callee,
												callee.operands[bi.first_operand + 1],
												param_map,
												caller_st,
												0,
												call_inst.result);
											const auto& rhi = callee.instructions[rhd.value];
											if (grhs_iv.known && grhs_iv.lo == grhs_iv.hi
											    && rhi.operation == VerificationOperation::Equal
											    && rhi.operand_count == 2
											    && rhi.first_operand + 1 < callee.operands.size())
											{
												auto match_idx_ret = [&](ValueId idx_cand,
												                         ValueId val_cand) -> bool
												{
													if (!idx_cand.IsValid()
													    || idx_cand.value >= callee.values.size())
														return false;
													const InstructionId idd =
														callee.values[idx_cand.value].definition;
													if (!idd.IsValid()
													    || idd.value >= callee.instructions.size())
														return false;
													const auto& ii = callee.instructions[idd.value];
													if (ii.operation != VerificationOperation::Index
													    || ii.operand_count < 2
													    || ii.first_operand + 1
													           >= callee.operands.size())
														return false;
													const ValueId seq_op =
														callee.operands[ii.first_operand];
													ValueId idx_op =
														callee.operands[ii.first_operand + 1];
													for (int d = 0; d < 4; ++d)
													{
														if (is_ret(idx_op))
															break;
														if (!idx_op.IsValid()
														    || idx_op.value >= callee.values.size())
															return false;
														const InstructionId xd =
															callee.values[idx_op.value].definition;
														if (!xd.IsValid()
														    || xd.value
														           >= callee.instructions.size())
															return false;
														const auto& xi =
															callee.instructions[xd.value];
														if ((xi.operation
														         == VerificationOperation::Convert
														     && !xi.in_wrapping && xi.type.IsValid()
														     && xi.type.value < m_module.types.size()
														     && m_module.types[xi.type.value].kind
														            != VerificationTypeKind::Bool)
														    || xi.operation
														           == VerificationOperation::
														               Declassify)
														{
															if (xi.operand_count >= 1
															    && xi.first_operand
															           < callee.operands.size())
																idx_op =
																	callee.operands[xi.first_operand];
															else
																return false;
														}
														else
															return false;
													}
													if (!is_ret(idx_op))
														return false;
													if (!seq_op.IsValid()
													    || seq_op.value >= callee.values.size())
														return false;
													const InstructionId sd =
														callee.values[seq_op.value].definition;
													if (!sd.IsValid()
													    || sd.value >= callee.instructions.size())
														return false;
													const auto& si = callee.instructions[sd.value];
													if ((si.operation != VerificationOperation::Load
													     && si.operation
													            != VerificationOperation::Parameter)
													    || !si.place.IsValid())
														return false;
													const PlaceId caller_seq =
														ResolveCalleePlaceInCaller(
															callee, si.place, param_map);
													if (!caller_seq.IsValid())
														return false;
													const OptInterval rhs_iv = EvalCalleeExprIv(
														callee,
														val_cand,
														param_map,
														caller_st,
														0,
														call_inst.result);
													if (!rhs_iv.known)
														return false;
													IrState::GuardedElemEq geq;
													geq.guard_val   = call_inst.result.value;
													geq.guard_place = ~0u;
													geq.guard_op    = bi.operation;
													geq.guard_rhs   = grhs_iv.lo;
													geq.seq_place   = caller_seq.value;
													geq.rhs_iv      = rhs_iv;
													caller_st.guarded_elem_eqs.push_back(geq);
													return true;
												};
												if (!match_idx_ret(
														callee.operands[rhi.first_operand],
														callee.operands[rhi.first_operand + 1]))
													(void)match_idx_ret(
														callee.operands[rhi.first_operand + 1],
														callee.operands[rhi.first_operand]);
											}
										}
										}
									}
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
				auto emit_callee_cmp = [&](const LinearForm& l, const LinearForm& r,
				                           std::vector<KernelLinearConstraint>* dst_vec) -> bool
				{
					KernelLinearConstraint c1;
					KernelLinearConstraint c2;
					bool                   added = false;
					auto                   push  = [&](const KernelLinearConstraint& c)
					{
						for (const auto& [aid, k]: c.terms)
							if (k != 0 && IsSpecAtom(aid))
								RegisterSpecAtom(caller_st, aid);
						if (dst_vec)
							dst_vec->push_back(c);
						else
							AddLinearFact(caller_st, c);
						added = true;
					};
					switch (def.operation)
					{
						case VerificationOperation::Equal:
							if (MakeDiffLe(l, r, 0, c1))
								push(c1);
							if (MakeDiffLe(r, l, 0, c2))
								push(c2);
							break;
						case VerificationOperation::Less:
							if (MakeDiffLe(l, r, -1, c1))
								push(c1);
							break;
						case VerificationOperation::LessEqual:
							if (MakeDiffLe(l, r, 0, c1))
								push(c1);
							break;
						case VerificationOperation::Greater:
							if (MakeDiffLe(r, l, -1, c1))
								push(c1);
							break;
						case VerificationOperation::GreaterEqual:
							if (MakeDiffLe(r, l, 0, c1))
								push(c1);
							break;
						default: break;
					}
					return added;
				};
				if (clf.valid && crf.valid)
				{
					if (emit_callee_cmp(clf, crf, nullptr))
					{
						PropagateSpecCongruence(caller_st);
						PropagateLinearBounds(caller_st);
					}
				}
				else
				{
					// Handle value-selecting 2-arm ITE `Phi` inside callee `ensures`
					// (e.g. `ensures (column <= row ? choose_bounded(row, column, cap) : 0)
					//  + choose_bounded(row, column - 1, cap) == choose_bounded(row + 1, column, cap)`):
					// find the 2-input `Phi` controlling one side, evaluate its branch guard
					// in `caller_st`, and emit the decided branch or exact 2-arm disjunction!
					auto try_split_ite = [&](ValueId expr, ValueId& out_cond, LinearForm& out_t,
					                         LinearForm& out_f) -> bool
					{
						// Locate first 2-input value-selecting `Phi` inside `expr` (depth <= 4).
						ValueId phi_val = ValueId::Invalid();
						auto find_phi = [&](const auto& self, ValueId x, unsigned d) -> void
						{
							if (phi_val.IsValid() || d > 4 || !x.IsValid()
							    || x.value >= callee.values.size())
								return;
							const InstructionId xd = callee.values[x.value].definition;
							if (!xd.IsValid() || xd.value >= callee.instructions.size())
								return;
							const auto& xi = callee.instructions[xd.value];
							if (xi.operation == VerificationOperation::Phi
							    && xi.phi_input_count == 2)
							{
								phi_val = x;
								return;
							}
							if (xi.operation == VerificationOperation::CheckedAdd
							    || xi.operation == VerificationOperation::CheckedSubtract
							    || (xi.operation == VerificationOperation::Convert
							        && !xi.in_wrapping && xi.type.IsValid()
							        && xi.type.value < m_module.types.size()
							        && m_module.types[xi.type.value].kind
							               != VerificationTypeKind::Bool)
							    || xi.operation == VerificationOperation::Declassify)
							{
								for (std::uint32_t k = 0;
								     k < xi.operand_count
								     && xi.first_operand + k < callee.operands.size();
								     ++k)
									self(self, callee.operands[xi.first_operand + k], d + 1);
							}
						};
						find_phi(find_phi, expr, 0);
						if (!phi_val.IsValid())
							return false;
						const auto& pi =
							callee.instructions[callee.values[phi_val.value].definition.value];
						if (pi.first_phi_input + 1 >= callee.phi_inputs.size())
							return false;
						const auto& in0 = callee.phi_inputs[pi.first_phi_input];
						const auto& in1 = callee.phi_inputs[pi.first_phi_input + 1];
						// Find the shared branching block whose True/False edges lead to in0/in1!
						ValueId bcond = ValueId::Invalid();
						ValueId vt    = ValueId::Invalid();
						ValueId vf    = ValueId::Invalid();
						auto    find_branch_pred = [&](BlockId b, BlockId& out_from,
                                                    VerificationEdgeKind& out_kind) -> bool
						{
							for (const VerificationEdge& e: callee.edges)
								if (e.to == b
								    && (e.kind == VerificationEdgeKind::True
								        || e.kind == VerificationEdgeKind::False))
								{
									out_from = e.from;
									out_kind = e.kind;
									return true;
								}
							return false;
						};
						BlockId              f0, f1;
						VerificationEdgeKind k0 = VerificationEdgeKind::Normal;
						VerificationEdgeKind k1 = VerificationEdgeKind::Normal;
						if (!find_branch_pred(in0.predecessor, f0, k0)
						    || !find_branch_pred(in1.predecessor, f1, k1) || f0 != f1
						    || k0 == k1 || !f0.IsValid() || f0.value >= callee.blocks.size())
							return false;
						bcond = callee.blocks[f0.value].terminator.value;
						if (!bcond.IsValid())
							return false;
						vt = (k0 == VerificationEdgeKind::True) ? in0.value : in1.value;
						vf = (k0 == VerificationEdgeKind::True) ? in1.value : in0.value;
						auto extract_with_sub = [&](const auto& self, ValueId x, ValueId repl,
						                            unsigned d) -> LinearForm
						{
							if (x == phi_val)
								return ExtractCalleeLinearForm(
									callee, repl, param_map, caller_st, true, call_inst.result, 0,
									true);
							if (d > 6 || !x.IsValid() || x.value >= callee.values.size())
								return LinearForm{};
							const InstructionId xd = callee.values[x.value].definition;
							if (!xd.IsValid() || xd.value >= callee.instructions.size())
								return LinearForm{};
							const auto& xi = callee.instructions[xd.value];
							if (xi.operation == VerificationOperation::CheckedAdd
							    || xi.operation == VerificationOperation::CheckedSubtract)
							{
								LinearForm a = self(self, callee.operands[xi.first_operand], repl,
								                    d + 1);
								LinearForm b = self(self, callee.operands[xi.first_operand + 1],
								                    repl, d + 1);
								const bool is_sub =
									xi.operation == VerificationOperation::CheckedSubtract;
								KernelInt128 csum = 0;
								if (!a.valid || !b.valid
								    || !(is_sub ? CheckedSub128(a.constant, b.constant, csum)
								                : CheckedAdd128(a.constant, b.constant, csum)))
									return LinearForm{};
								a.constant = csum;
								for (const auto& [aid, c]: b.terms)
								{
									KernelInt128 sc = c;
									if (is_sub && !CheckedNeg128(c, sc))
										return LinearForm{};
									a.terms.emplace_back(aid, sc);
								}
								return NormalizeLinearForm(a);
							}
							if ((xi.operation == VerificationOperation::Convert && !xi.in_wrapping
							     && xi.type.IsValid() && xi.type.value < m_module.types.size()
							     && m_module.types[xi.type.value].kind
							            != VerificationTypeKind::Bool)
							    || xi.operation == VerificationOperation::Declassify)
								return self(self, callee.operands[xi.first_operand], repl, d + 1);
							return ExtractCalleeLinearForm(
								callee, x, param_map, caller_st, true, call_inst.result, 0, true);
						};
						out_t    = extract_with_sub(extract_with_sub, expr, vt, 0);
						out_f    = extract_with_sub(extract_with_sub, expr, vf, 0);
						out_cond = bcond;
						return out_t.valid && out_f.valid;
					};
					ValueId    bcond = ValueId::Invalid();
					LinearForm lt, lf, rt, rf;
					bool       split_ok = false;
					if (!clf.valid && crf.valid && try_split_ite(lv, bcond, lt, lf))
					{
						rt       = crf;
						rf       = crf;
						split_ok = true;
					}
					else if (clf.valid && !crf.valid && try_split_ite(rv, bcond, rt, rf))
					{
						lt       = clf;
						lf       = clf;
						split_ok = true;
					}
					if (split_ok && bcond.IsValid() && bcond.value < callee.values.size())
					{
						const InstructionId cd = callee.values[bcond.value].definition;
						if (cd.IsValid() && cd.value < callee.instructions.size())
						{
							const auto& ci = callee.instructions[cd.value];
							if (ci.operand_count == 2
							    && ci.first_operand + 1 < callee.operands.size())
							{
								const LinearForm gl = ExtractCalleeLinearForm(
									callee, callee.operands[ci.first_operand], param_map,
									caller_st, true, call_inst.result, 0, true);
								const LinearForm gr = ExtractCalleeLinearForm(
									callee, callee.operands[ci.first_operand + 1], param_map,
									caller_st, true, call_inst.result, 0, true);
								if (gl.valid && gr.valid)
								{
									KernelLinearConstraint gt, gf;
									bool                   have_g = false;
									switch (ci.operation)
									{
										case VerificationOperation::Less:
											have_g = MakeDiffLe(gl, gr, -1, gt)
											      && MakeDiffLe(gr, gl, 0, gf);
											break;
										case VerificationOperation::LessEqual:
											have_g = MakeDiffLe(gl, gr, 0, gt)
											      && MakeDiffLe(gr, gl, -1, gf);
											break;
										case VerificationOperation::Greater:
											have_g = MakeDiffLe(gr, gl, -1, gt)
											      && MakeDiffLe(gl, gr, 0, gf);
											break;
										case VerificationOperation::GreaterEqual:
											have_g = MakeDiffLe(gr, gl, 0, gt)
											      && MakeDiffLe(gl, gr, -1, gf);
											break;
										default: break;
									}
									if (have_g)
									{
										if (AtomLinearEntailed(caller_st, gt))
										{
											emit_callee_cmp(lt, rt, nullptr);
											PropagateSpecCongruence(caller_st);
											PropagateLinearBounds(caller_st);
										}
										else if (AtomLinearEntailed(caller_st, gf))
										{
											emit_callee_cmp(lf, rf, nullptr);
											PropagateSpecCongruence(caller_st);
											PropagateLinearBounds(caller_st);
										}
										else if (caller_st.disj_facts.size() < 32)
										{
											std::vector<KernelLinearConstraint> da{gt};
											std::vector<KernelLinearConstraint> db{gf};
											if (emit_callee_cmp(lt, rt, &da)
											    && emit_callee_cmp(lf, rf, &db))
												caller_st.disj_facts.emplace_back(
													std::move(da), std::move(db));
										}
									}
								}
							}
						}
					}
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
						[&](const FlatSortedMap<std::uint32_t, IrFloatBounds>& m_sub,
						    const FlatSortedMap<std::uint32_t, IrFloatBounds>& m_sup) -> bool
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
					for (const auto& [p, sup_mr]: sup.place_mod)
					{
						auto it = sub.place_mod.find(p);
						if (it == sub.place_mod.end())
							return false;
						const auto [ms, rs] = it->second;
						const auto [m0, r0] = sup_mr;
						if (m0 == 0)
						{
							if (ms != 0 || rs != r0)
								return false;
						}
						else if (m0 > 1)
						{
							const bool ok_exact = (ms == 0 && rs >= 0 && (rs % m0) == r0);
							const bool ok_mod   = (ms > 0 && (ms % m0) == 0 && (rs % m0) == r0);
							if (!ok_exact && !ok_mod)
								return false;
						}
					}
					if (!check_eq_map(sub.atom_mod, sup.atom_mod))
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
					FlatSortedMap<std::uint32_t, OptInterval> iv_cache_sub;
					const std::size_t                         n_sub    = sub.linear_facts.size();
					const IrState::LinearFactMeta* const      sub_meta = sub.linear_fact_meta.data();
					for (std::size_t ci = 0u; ci < sup.linear_facts.size(); ++ci)
					{
						const auto&                    c  = sup.linear_facts[ci];
						const IrState::LinearFactMeta& cm = sup.linear_fact_meta[ci];
						bool                           found = false;
						for (std::size_t si = 0u; si < n_sub; ++si)
							if (sub_meta[si].terms_hash == cm.terms_hash && sub_meta[si].len == cm.len
							    && sub_meta[si].first_var == cm.first_var
							    && LinearConstraintEqual(c, sub.linear_facts[si]))
							{
								found = true;
								break;
							}
						if (!found)
						{
							const KernelLinearConstraint  can  = canon_in_sub(c);
							const IrState::LinearFactMeta canm = MakeLinearFactMeta(can);
							for (std::size_t si = 0u; si < n_sub; ++si)
								if (sub_meta[si].terms_hash == canm.terms_hash
								    && sub_meta[si].len == canm.len
								    && sub_meta[si].first_var == canm.first_var
								    && LinearConstraintEqual(can, sub.linear_facts[si]))
								{
									found = true;
									break;
								}
							if (!found && !IsLinearConEntailedByIr(c, sub, &iv_cache_sub)
							    && !IsLinearConEntailedByIr(can, sub, &iv_cache_sub))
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
						{
							auto arm_entailed =
								[&](const std::vector<KernelLinearConstraint>& arm) -> bool
							{
								if (arm.empty())
									return false;
								for (const auto& c: arm)
									if (!IsLinearConEntailedByIr(c, sub, &iv_cache_sub)
									    && !IsLinearConEntailedByIr(
											   canon_in_sub(c), sub, &iv_cache_sub))
										return false;
								return true;
							};
							if (arm_entailed(d.first) || arm_entailed(d.second))
								found = true;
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
					for (const auto& geq: sup.guarded_elem_eqs)
						if (std::find(
								sub.guarded_elem_eqs.begin(),
								sub.guarded_elem_eqs.end(),
								geq)
						    == sub.guarded_elem_eqs.end())
							return false;
					if (!check_eq_map(sub.val_spec_atom, sup.val_spec_atom))
						return false;
					for (std::uint32_t sa: sup.spec_atoms)
						if (std::find(sub.spec_atoms.begin(), sub.spec_atoms.end(), sa)
						    == sub.spec_atoms.end())
							return false;
					for (const auto& [p, sup_v]: sup.array_ver)
					{
						if ((sup_v & 0xC000000000000000ULL) == 0x4000000000000000ULL)
							continue;
						const auto          sit   = sub.array_ver.find(p);
						const std::uint64_t sub_v = sit != sub.array_ver.end() ? sit->second : 0ULL;
						if (sub_v != sup_v)
							return false;
					}
					for (const auto& [p, sub_v]: sub.array_ver)
						if (sub_v != 0ULL && sup.array_ver.count(p) == 0)
							return false;
					for (const auto& zk: sup.zero_init_vers)
						if (sub.zero_init_vers.count(zk) == 0)
							return false;
					for (const auto& ew: sup.elem_writes)
						if (std::find(sub.elem_writes.begin(), sub.elem_writes.end(), ew)
						    == sub.elem_writes.end())
							return false;
					for (const auto& ff: sup.forall_facts)
						if (std::find(sub.forall_facts.begin(), sub.forall_facts.end(), ff)
						    == sub.forall_facts.end())
							return false;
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

				// Precompute array places whose region is written inside each loop header's
				// dominated region so loop headers start immediately at their canonical
				// merge version on pass 0 (preventing Pass-0 -> Pass-2 version churn from
				// wiping downstream `forall_facts`!).
				std::unordered_map<std::uint32_t, std::vector<std::uint32_t>>
					loop_mutated_array_places;
				for (std::uint32_t hdr: loop_headers)
				{
					std::unordered_set<std::uint32_t> written_regs;
					bool                              has_unknown_w = false;
					for (std::uint32_t u: rpo)
					{
						if (!dominates(hdr, u))
							continue;
						for (InstructionId iid = m_fn.blocks[u].first_instruction; iid.IsValid();)
						{
							if (iid.value >= m_fn.instructions.size())
								break;
							const auto& ins = m_fn.instructions[iid.value];
							if ((ins.operation == VerificationOperation::Store
							     && ins.operand_count == 2)
							    || ins.operation == VerificationOperation::WideStore
							    || ins.operation == VerificationOperation::VectorStore)
							{
								if (ins.region.IsValid())
									written_regs.insert(ins.region.value);
								else
									has_unknown_w = true;
							}
							for (std::uint32_t k = 0; k < ins.effect_count; ++k)
							{
								const std::uint32_t eidx = ins.first_effect + k;
								if (eidx >= m_fn.effects.size())
									continue;
								if (m_fn.effects[eidx].kind == VerificationEffectKind::WriteRegion
								    && m_fn.effects[eidx].region.IsValid())
									written_regs.insert(m_fn.effects[eidx].region.value);
								else if (m_fn.effects[eidx].kind
								         == VerificationEffectKind::UnknownWrite)
									has_unknown_w = true;
							}
							iid = ins.next;
						}
					}
					std::vector<std::uint32_t> rwork(written_regs.begin(), written_regs.end());
					while (!rwork.empty())
					{
						const std::uint32_t r = rwork.back();
						rwork.pop_back();
						for (RegionId ur: m_fn.unknown_alias_regions)
							if (ur.IsValid() && ur.value == r)
								has_unknown_w = true;
						for (const auto& [a, b]: m_fn.region_alias_edges)
						{
							if (a.value == r && written_regs.insert(b.value).second)
								rwork.push_back(b.value);
							if (b.value == r && written_regs.insert(a.value).second)
								rwork.push_back(a.value);
						}
					}
					std::vector<std::uint32_t> places;
					for (std::uint32_t pi = 0; pi < m_fn.places.size(); ++pi)
					{
						const VerificationTypeId pt = m_fn.places[pi].type;
						if (!pt.IsValid() || pt.value >= m_module.types.size())
							continue;
						const auto tk = m_module.types[pt.value].kind;
						if (tk != VerificationTypeKind::Array && tk != VerificationTypeKind::Slice
						    && tk != VerificationTypeKind::DynamicArray)
							continue;
						if (has_unknown_w
						    || (m_fn.places[pi].region.IsValid()
						        && written_regs.count(m_fn.places[pi].region.value) != 0))
							places.push_back(pi);
					}
					if (!places.empty())
						loop_mutated_array_places[hdr] = std::move(places);
				}
				auto widen_hdr_arrays = [&](std::uint32_t dst, IrState& es)
				{
					auto it = loop_mutated_array_places.find(dst);
					if (it == loop_mutated_array_places.end())
						return;
					for (std::uint32_t p: it->second)
					{
						es.array_ver[p] = 0x4000000000000000ULL
						                | (static_cast<std::uint64_t>(dst) << 30)
						                | static_cast<std::uint64_t>(p);
						es.elem_writes.erase(
							std::remove_if(
								es.elem_writes.begin(),
								es.elem_writes.end(),
								[&](const IrState::ElemWrite& ew) { return ew.seq_place == p; }),
							es.elem_writes.end());
						for (auto zit = es.zero_init_vers.begin();
						     zit != es.zero_init_vers.end();)
							zit = (zit->first == p) ? es.zero_init_vers.erase(zit) : std::next(zit);
					}
				};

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
								else if (ef.kind == VerificationEffectKind::UnknownWrite
								         || (ef.kind == VerificationEffectKind::WriteRegion
								             && ef.region.IsValid()
								             && ef.region.value < m_fn.regions.size()
								             && m_fn.regions[ef.region.value].kind
								                    == VerificationRegionKind::Unknown))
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
								StepInstruction(inst, iid.value, st, &src_preds);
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
							widen_hdr_arrays(dst, edge_st);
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
								dst_in[dst] = JoinStates(dst_in[dst], edge_st, false, false, dst);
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
								StepInstruction(inst, iid.value, st, &pred_states);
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
							const std::uint32_t dst = edge.to.value;
							widen_hdr_arrays(dst, edge_st);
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
											p_st = JoinStates(
												p_st, edge_st, widen_now, drop_rel, dst);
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
								block_in[dst] = JoinStates(
									block_in[dst], edge_st, widen_now, drop_rel, dst);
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
			static bool BlockHasNoWrites(const VerificationFunction& fn, BlockId bid)
			{
				if (!bid.IsValid() || bid.value >= fn.blocks.size())
					return false;
				for (InstructionId iid = fn.blocks[bid.value].first_instruction; iid.IsValid();)
				{
					if (iid.value >= fn.instructions.size())
						return false;
					const VerificationInstruction& inst = fn.instructions[iid.value];
					switch (inst.operation)
					{
						case VerificationOperation::Store:
						case VerificationOperation::AllocateAutomatic:
						case VerificationOperation::WideStore:
						case VerificationOperation::VectorStore:
						case VerificationOperation::Call:
						case VerificationOperation::LemmaCall:
							return false;
						default: break;
					}
					for (std::uint32_t k = 0; k < inst.effect_count; ++k)
					{
						const std::uint32_t ei = inst.first_effect + k;
						if (ei >= fn.effects.size())
							return false;
						const auto ek = fn.effects[ei].kind;
						if (ek == VerificationEffectKind::WritePlace
						    || ek == VerificationEffectKind::WriteRegion
						    || ek == VerificationEffectKind::UnknownWrite)
							return false;
					}
					iid = inst.next;
				}
				return true;
			}

			static bool TryMatchShortCircuitPhi(
				const VerificationFunction&    fn,
				const VerificationInstruction& def,
				bool&                          out_bc,
				ValueId&                       out_lhs,
				ValueId&                       out_rhs,
				BlockId*                       out_rhs_block = nullptr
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
				if (m_in_total != 2u || !m_from_c || !m_from_r)
					return false;

				const VerificationEdgeKind want_rhs_kind =
					bc ? VerificationEdgeKind::False : VerificationEdgeKind::True;
				const VerificationEdgeKind want_const_kind =
					bc ? VerificationEdgeKind::True : VerificationEdgeKind::False;

				// Verify `b_rhs` has EXACTLY 1 outgoing edge going directly to `M`.
				const VerificationTerminator& rhs_term = fn.blocks[b_rhs.value].terminator;
				if (rhs_term.edge_count != 1u || rhs_term.first_edge >= fn.edges.size()
				    || fn.edges[rhs_term.first_edge].to != M)
					return false;

				if (rhs_in_total != 1u || !e_rhs)
				{
					// Nested short-circuit RHS (e.g. `A && (B || C)`): permitted ONLY when
					// the caller does not request a single `out_rhs_block`, and ONLY when
					// the subgraph `R` from `b_split --want_rhs_kind--> b_rhs_entry` to
					// `b_rhs --> M` is strictly single-entry, single-exit (SESE), acyclic,
					// side-effect-free, and free of `Assume` instructions.
					if (out_rhs_block != nullptr)
						return false;
					BlockId b_split     = BlockId::Invalid();
					BlockId b_rhs_entry = BlockId::Invalid();
					// Case A: `b_const` is itself the split block branching directly to `M`.
					const VerificationTerminator& bc_term = fn.blocks[b_const.value].terminator;
					if (bc_term.value.IsValid() && bc_term.edge_count == 2u
					    && bc_term.first_edge + 1u < fn.edges.size())
					{
						const VerificationEdge& se0 = fn.edges[bc_term.first_edge];
						const VerificationEdge& se1 = fn.edges[bc_term.first_edge + 1u];
						if (se0.kind == want_const_kind && se0.to == M
						    && se1.kind == want_rhs_kind)
						{
							b_split     = b_const;
							b_rhs_entry = se1.to;
						}
						else if (se1.kind == want_const_kind && se1.to == M
						         && se0.kind == want_rhs_kind)
						{
							b_split     = b_const;
							b_rhs_entry = se0.to;
						}
					}
					// Case B: dedicated 1-in, 1-out constant block `b_const`.
					if (!b_split.IsValid())
					{
						if (b_const == fn.entry || bc_term.edge_count != 1u
						    || bc_term.first_edge >= fn.edges.size()
						    || fn.edges[bc_term.first_edge].to != M)
							return false;
						std::size_t             c_in  = 0;
						const VerificationEdge* e_cin = nullptr;
						for (const VerificationEdge& edge: fn.edges)
							if (edge.to == b_const)
							{
								++c_in;
								e_cin = &edge;
							}
						if (c_in != 1u || !e_cin || e_cin->kind != want_const_kind
						    || !e_cin->from.IsValid() || e_cin->from.value >= fn.blocks.size())
							return false;
						b_split = e_cin->from;
						const VerificationTerminator& sterm = fn.blocks[b_split.value].terminator;
						if (!sterm.value.IsValid() || sterm.edge_count != 2u
						    || sterm.first_edge + 1u >= fn.edges.size())
							return false;
						const VerificationEdge& se0 = fn.edges[sterm.first_edge];
						const VerificationEdge& se1 = fn.edges[sterm.first_edge + 1u];
						if (&se0 == e_cin && se1.kind == want_rhs_kind)
							b_rhs_entry = se1.to;
						else if (&se1 == e_cin && se0.kind == want_rhs_kind)
							b_rhs_entry = se0.to;
						else
							return false;
					}
					if (!b_split.IsValid() || !b_rhs_entry.IsValid()
					    || b_rhs_entry.value >= fn.blocks.size() || b_rhs_entry == fn.entry
					    || b_rhs_entry == b_split || b_rhs_entry == b_const || b_rhs_entry == M)
						return false;

					// Collect forward-reachable RHS subgraph `R` stopping at `b_rhs -> M`.
					std::unordered_set<std::uint32_t> region;
					std::vector<std::uint32_t>        work{b_rhs_entry.value};
					region.insert(b_rhs_entry.value);
					while (!work.empty())
					{
						if (region.size() > 32u)
							return false;
						const std::uint32_t u = work.back();
						work.pop_back();
						const BlockId ub = BlockId::FromIndex(u);
						if (ub == fn.entry || ub == b_split || ub == b_const || ub == M)
							return false;
						if (!BlockHasNoWrites(fn, ub))
							return false;
						for (InstructionId iid = fn.blocks[u].first_instruction;
						     iid.IsValid() && iid.value < fn.instructions.size();
						     iid = fn.instructions[iid.value].next)
							if (fn.instructions[iid.value].operation
							    == VerificationOperation::Assume)
								return false;
						if (ub == b_rhs)
							continue;  // Verified single outgoing edge `b_rhs -> M`.
						const VerificationTerminator& ut = fn.blocks[u].terminator;
						if (ut.edge_count == 0u)
							return false;  // No side exits (Return/Unreachable) inside RHS.
						for (std::uint32_t ei = 0; ei < ut.edge_count; ++ei)
						{
							if (ut.first_edge + ei >= fn.edges.size())
								return false;
							const BlockId to = fn.edges[ut.first_edge + ei].to;
							if (!to.IsValid() || to.value >= fn.blocks.size() || to == M
							    || to == b_split || to == b_const || to == fn.entry)
								return false;
							if (region.insert(to.value).second)
								work.push_back(to.value);
						}
					}
					if (region.count(b_rhs.value) == 0u)
						return false;
					// Verify Single-Entry: no edge from outside `R` enters `R` except
					// the single `b_split --want_rhs_kind--> b_rhs_entry` edge.
					std::size_t entry_edges = 0;
					for (const VerificationEdge& edge: fn.edges)
					{
						if (!edge.to.IsValid() || region.count(edge.to.value) == 0u)
							continue;
						if (edge.to == b_rhs_entry)
						{
							if (edge.from != b_split || edge.kind != want_rhs_kind)
								return false;
							++entry_edges;
						}
						else if (!edge.from.IsValid() || region.count(edge.from.value) == 0u)
							return false;
					}
					if (entry_edges != 1u)
						return false;
					// Verify `R` is strictly acyclic (3-color DFS).
					std::unordered_map<std::uint32_t, std::uint8_t> color;
					auto dfs_acyclic = [&](const auto& self, std::uint32_t u) -> bool
					{
						color[u] = 1u;
						if (u != b_rhs.value)
						{
							const VerificationTerminator& ut = fn.blocks[u].terminator;
							for (std::uint32_t ei = 0; ei < ut.edge_count; ++ei)
							{
								const std::uint32_t to = fn.edges[ut.first_edge + ei].to.value;
								const std::uint8_t  c  = color[to];
								if (c == 1u)
									return false;
								if (c == 0u && !self(self, to))
									return false;
							}
						}
						color[u] = 2u;
						return true;
					};
					if (!dfs_acyclic(dfs_acyclic, b_rhs_entry.value))
						return false;

					out_bc  = bc;
					out_lhs = fn.blocks[b_split.value].terminator.value;
					out_rhs = rhs_v;
					return true;
				}

				if (e_rhs->kind != want_rhs_kind || !e_rhs->from.IsValid()
				    || e_rhs->from.value >= fn.blocks.size())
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
				if (out_rhs_block)
					*out_rhs_block = b_rhs;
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
					bool    bc       = false;
					ValueId lhs_v    = ValueId::Invalid();
					ValueId rhs_v    = ValueId::Invalid();
					BlockId rhs_blk  = BlockId::Invalid();
					if (TryMatchShortCircuitPhi(m_fn, def, bc, lhs_v, rhs_v, &rhs_blk))
					{
						// When the short-circuit RHS block `rhs_blk` is strictly read-only,
						// `Load(place)` instructions defined in `rhs_blk` read the exact same
						// `Place` state as at the merge block `def.block` even though `JoinStates`
						// dropped `rhs_blk`-local `val_place_alias` entries. Overlay them soundly.
						const IrState* rhs_st_ptr = &st;
						IrState        rhs_st_copy;
						if (BlockHasNoWrites(m_fn, rhs_blk))
						{
							rhs_st_copy = st;
							for (InstructionId ri = m_fn.blocks[rhs_blk.value].first_instruction;
							     ri.IsValid() && ri.value < m_fn.instructions.size();
							     ri = m_fn.instructions[ri.value].next)
							{
								const auto& rinst = m_fn.instructions[ri.value];
								if (rinst.operation == VerificationOperation::Load
								    && rinst.result.IsValid() && rinst.place.IsValid()
								    && rhs_st_copy.val_place_alias.count(rinst.result.value) == 0)
									rhs_st_copy.val_place_alias[rinst.result.value] =
										rinst.place.value;
							}
							rhs_st_ptr = &rhs_st_copy;
						}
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
								rhs_v, negate, *rhs_st_ptr, atom_to_smt_var, jb, db_sub, depth + 1);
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
								rhs_v, negate, *rhs_st_ptr, atom_to_smt_var, J, D, depth + 1);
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

			void CollectNegatedConditionCases(
				ValueId                                                  cond,
				bool                                                     negate,
				const IrState&                                           st,
				const std::unordered_map<std::uint32_t, std::uint32_t>&  atom_to_smt_var,
				std::vector<std::vector<KernelLinearConstraint>>&        out_cases,
				unsigned                                                 depth = 0
			) const
			{
				out_cases.clear();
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
					CollectNegatedConditionCases(
						op(0), !negate, st, atom_to_smt_var, out_cases, depth + 1);
					return;
				}
				{
					bool    bc      = false;
					ValueId lhs_v   = ValueId::Invalid();
					ValueId rhs_v   = ValueId::Invalid();
					BlockId rhs_blk = BlockId::Invalid();
					if (TryMatchShortCircuitPhi(m_fn, def, bc, lhs_v, rhs_v, &rhs_blk))
					{
						const IrState* rhs_st_ptr = &st;
						IrState        rhs_st_copy;
						if (BlockHasNoWrites(m_fn, rhs_blk))
						{
							rhs_st_copy = st;
							for (InstructionId ri = m_fn.blocks[rhs_blk.value].first_instruction;
							     ri.IsValid() && ri.value < m_fn.instructions.size();
							     ri = m_fn.instructions[ri.value].next)
							{
								const auto& rinst = m_fn.instructions[ri.value];
								if (rinst.operation == VerificationOperation::Load
								    && rinst.result.IsValid() && rinst.place.IsValid()
								    && rhs_st_copy.val_place_alias.count(rinst.result.value) == 0)
									rhs_st_copy.val_place_alias[rinst.result.value] =
										rinst.place.value;
							}
							rhs_st_ptr = &rhs_st_copy;
						}
						std::vector<std::vector<KernelLinearConstraint>> la;
						std::vector<std::vector<KernelLinearConstraint>> lb;
						CollectNegatedConditionCases(
							lhs_v, negate, st, atom_to_smt_var, la, depth + 1);
						CollectNegatedConditionCases(
							rhs_v, negate, *rhs_st_ptr, atom_to_smt_var, lb, depth + 1);
						if (la.empty() || lb.empty())
							return;
						if ((bc == false && negate) || (bc == true && !negate))
						{
							// Disjunction: union of cases (cap at 16).
							if (la.size() + lb.size() > 16)
								return;
							out_cases = std::move(la);
							for (auto& c: lb)
								out_cases.push_back(std::move(c));
						}
						else
						{
							// Conjunction: cartesian product of cases (cap at 16).
							if (la.size() * lb.size() > 16)
								return;
							for (const auto& a: la)
								for (const auto& b: lb)
								{
									auto merged = a;
									merged.insert(merged.end(), b.begin(), b.end());
									out_cases.push_back(std::move(merged));
								}
						}
						return;
					}
				}
				std::vector<KernelLinearConstraint> j_sub;
				std::vector<std::pair<
					std::vector<KernelLinearConstraint>,
					std::vector<KernelLinearConstraint>>>
				    d_sub;
				AddNegatedConditionConstraints(
					cond, negate, st, atom_to_smt_var, j_sub, d_sub, depth);
				if (!d_sub.empty())
				{
					if (d_sub.size() == 1)
					{
						auto a = j_sub;
						a.insert(a.end(), d_sub[0].first.begin(), d_sub[0].first.end());
						auto b = j_sub;
						b.insert(b.end(), d_sub[0].second.begin(), d_sub[0].second.end());
						out_cases.push_back(std::move(a));
						out_cases.push_back(std::move(b));
					}
					return;
				}
				if (!j_sub.empty())
					out_cases.push_back(std::move(j_sub));
			}

			void CollectNegatedObligationCases(
				const VerificationInstruction&                          inst,
				VerificationObligationKind                              kind,
				std::uint32_t                                           clause_index,
				const IrState&                                          st,
				const std::unordered_map<std::uint32_t, std::uint32_t>& atom_to_smt_var,
				std::vector<std::vector<KernelLinearConstraint>>&       out_cases
			) const
			{
				out_cases.clear();
				auto op = [&](std::uint32_t i) -> ValueId
				{
					return (i < inst.operand_count && inst.first_operand + i < m_fn.operands.size())
					         ? m_fn.operands[inst.first_operand + i]
					         : ValueId::Invalid();
				};
				if (kind == VerificationObligationKind::Assert
				    || kind == VerificationObligationKind::EnsuresClause
				    || kind == VerificationObligationKind::LoopInvariant
				    || kind == VerificationObligationKind::StructInvariant
				    || kind == VerificationObligationKind::RefinementHolds)
				{
					CollectNegatedConditionCases(op(0), true, st, atom_to_smt_var, out_cases);
				}
				else if (kind == VerificationObligationKind::RequiresClause
				         && inst.callee.IsValid() && inst.callee.value < m_module.functions.size())
				{
					const VerificationFunction&    callee = m_module.functions[inst.callee.value];
					const VerificationInstruction* target_assume =
						FindCalleeAssume(callee, clause_index);
					if (target_assume && target_assume->operand_count == 1
					    && target_assume->first_operand < callee.operands.size())
					{
						const auto param_map = BuildCalleeParamMap(callee, inst);
						auto collect_callee = [&](const auto& self, ValueId ccond, bool neg,
						                          std::vector<std::vector<KernelLinearConstraint>>&
						                              res,
						                          unsigned d) -> void
						{
							res.clear();
							if (d > 12 || !ccond.IsValid() || ccond.value >= callee.values.size())
								return;
							const InstructionId cd = callee.values[ccond.value].definition;
							if (!cd.IsValid() || cd.value >= callee.instructions.size())
								return;
							const VerificationInstruction& cdef = callee.instructions[cd.value];
							auto cop = [&](std::uint32_t i) -> ValueId
							{
								return (i < cdef.operand_count
								        && cdef.first_operand + i < callee.operands.size())
								         ? callee.operands[cdef.first_operand + i]
								         : ValueId::Invalid();
							};
							if (cdef.operation == VerificationOperation::LogicalNot)
							{
								self(self, cop(0), !neg, res, d + 1);
								return;
							}
							bool    bc    = false;
							ValueId lhs_v = ValueId::Invalid();
							ValueId rhs_v = ValueId::Invalid();
							if (TryMatchShortCircuitPhi(callee, cdef, bc, lhs_v, rhs_v))
							{
								std::vector<std::vector<KernelLinearConstraint>> la;
								std::vector<std::vector<KernelLinearConstraint>> lb;
								self(self, lhs_v, neg, la, d + 1);
								self(self, rhs_v, neg, lb, d + 1);
								if (la.empty() || lb.empty())
									return;
								if ((bc == false && neg) || (bc == true && !neg))
								{
									if (la.size() + lb.size() > 16)
										return;
									res = std::move(la);
									for (auto& c: lb)
										res.push_back(std::move(c));
								}
								else
								{
									if (la.size() * lb.size() > 16)
										return;
									for (const auto& a: la)
										for (const auto& b: lb)
										{
											auto m = a;
											m.insert(m.end(), b.begin(), b.end());
											res.push_back(std::move(m));
										}
								}
								return;
							}
							VerificationOperation eff = cdef.operation;
							if (neg)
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
							auto map_callee_to_smt = [&](ValueId cv, LinearForm& out_smt) -> bool
							{
								const LinearForm raw =
									ExtractCalleeLinearForm(callee, cv, param_map, st, true);
								if (!raw.valid)
									return false;
								out_smt          = LinearForm{};
								out_smt.valid    = true;
								out_smt.constant = raw.constant;
								for (const auto& [aid, c]: raw.terms)
								{
									if (c == 0)
										continue;
									auto sit = atom_to_smt_var.find(aid);
									if (sit == atom_to_smt_var.end())
										return false;
									out_smt.terms.emplace_back(sit->second, c);
								}
								return true;
							};
							LinearForm lf;
							LinearForm rf;
							if (!map_callee_to_smt(cop(0), lf) || !map_callee_to_smt(cop(1), rf))
								return;
							KernelLinearConstraint c1;
							KernelLinearConstraint c2;
							switch (eff)
							{
								case VerificationOperation::Equal:
									if (MakeDiffLe(lf, rf, 0, c1) && MakeDiffLe(rf, lf, 0, c2))
										res.push_back({c1, c2});
									break;
								case VerificationOperation::NotEqual:
									if (MakeDiffLe(lf, rf, -1, c1) && MakeDiffLe(rf, lf, -1, c2))
									{
										res.push_back({c1});
										res.push_back({c2});
									}
									break;
								case VerificationOperation::Less:
									if (MakeDiffLe(lf, rf, -1, c1))
										res.push_back({c1});
									break;
								case VerificationOperation::LessEqual:
									if (MakeDiffLe(lf, rf, 0, c1))
										res.push_back({c1});
									break;
								case VerificationOperation::Greater:
									if (MakeDiffLe(rf, lf, -1, c1))
										res.push_back({c1});
									break;
								case VerificationOperation::GreaterEqual:
									if (MakeDiffLe(rf, lf, 0, c1))
										res.push_back({c1});
									break;
								default: break;
							}
						};
						collect_callee(
							collect_callee, callee.operands[target_assume->first_operand], true,
							out_cases, 0);
					}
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
				// Sound 3-term + 2-term -> <=3-term linear substitution followed by
				// 3-term + 3-term -> <=2-term cancellation (e.g.
				// `(pos + advance - len <= 0) + (clen - advance <= -12) + (data_pos - pos <= 8)
				//  + (data_end - data_pos - clen <= 0) => data_end - len <= -4`).
				{
					auto is_unit_coeffs = [](const KernelLinearConstraint& c) -> bool
					{
						for (const auto& [_v, k]: c.terms)
							if (k != 1 && k != -1)
								return false;
						return true;
					};
					std::vector<KernelLinearConstraint> tri_list;
					std::vector<KernelLinearConstraint> bin_list;
					for (const auto& c: J)
					{
						if (c.terms.size() == 3 && is_unit_coeffs(c) && tri_list.size() < 64)
							tri_list.push_back(c);
						else if (c.terms.size() == 2 && is_unit_coeffs(c) && bin_list.size() < 96)
							bin_list.push_back(c);
					}
					auto push_tri = [&](KernelLinearConstraint&& cand)
					{
						if (cand.terms.size() != 3 || !is_unit_coeffs(cand))
							return;
						for (auto& ex: tri_list)
							if (ex.terms == cand.terms)
							{
								if (cand.rhs < ex.rhs)
									ex.rhs = cand.rhs;
								return;
							}
						if (tri_list.size() < 128)
							tri_list.push_back(std::move(cand));
					};
					std::vector<KernelLinearConstraint> derived;
					auto push_derived = [&](KernelLinearConstraint&& cand)
					{
						if (cand.terms.empty() || cand.terms.size() > 2 || derived.size() >= 128)
							return;
						for (auto& ex: derived)
							if (ex.terms == cand.terms)
							{
								if (cand.rhs < ex.rhs)
									ex.rhs = cand.rhs;
								return;
							}
						derived.push_back(std::move(cand));
					};
					const std::size_t orig_tri = tri_list.size();
					for (int round = 0; round < 2; ++round)
					{
						const std::size_t n_tri = tri_list.size();
						for (std::size_t ti = 0; ti < n_tri; ++ti)
						{
							const auto c3 = tri_list[ti];
							for (const auto& c2: bin_list)
							{
								bool opp_shared = false;
								for (const auto& [v3, k3]: c3.terms)
									for (const auto& [v2, k2]: c2.terms)
										if (v3 == v2 && k3 == -k2)
											opp_shared = true;
								if (!opp_shared)
									continue;
								KernelInt128 srhs = 0;
								if (!CheckedAdd128(c3.rhs, c2.rhs, srhs))
									continue;
								KernelLinearConstraint sum;
								sum.rhs   = srhs;
								sum.terms = c3.terms;
								sum.terms.insert(sum.terms.end(), c2.terms.begin(), c2.terms.end());
								sum = NormalizeLinearConstraint(sum);
								if (sum.terms.size() == 3)
									push_tri(std::move(sum));
								else if (!sum.terms.empty() && sum.terms.size() <= 2)
									push_derived(std::move(sum));
							}
						}
					}
					for (std::size_t a = 0; a < tri_list.size() && derived.size() < 128; ++a)
					{
						for (std::size_t b = a + 1; b < tri_list.size() && derived.size() < 128; ++b)
						{
							const auto&  c1   = tri_list[a];
							const auto&  c2   = tri_list[b];
							KernelInt128 srhs = 0;
							if (!CheckedAdd128(c1.rhs, c2.rhs, srhs))
								continue;
							KernelLinearConstraint sum;
							sum.rhs   = srhs;
							sum.terms = c1.terms;
							sum.terms.insert(sum.terms.end(), c2.terms.begin(), c2.terms.end());
							sum = NormalizeLinearConstraint(sum);
							if (!sum.terms.empty() && sum.terms.size() <= 2)
								push_derived(std::move(sum));
						}
					}
					for (std::size_t i = orig_tri; i < tri_list.size() && J.size() < 512; ++i)
						J.push_back(std::move(tri_list[i]));
					for (auto& d: derived)
						J.push_back(std::move(d));
				}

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
							return self(self, dop(0), env, depth + 1);
						case VerificationOperation::Convert:
							if (auto a = self(self, dop(0), env, depth + 1))
							{
								if (d.type.IsValid() && d.type.value < m_module.types.size()
								    && m_module.types[d.type.value].kind
								           == VerificationTypeKind::Bool)
									return *a != 0 ? KernelInt128{1} : KernelInt128{0};
								return *a;
							}
							return std::nullopt;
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

		bool VerifyFarkasCertificateWithScratch(
			const KernelFarkasCertificate&    certificate,
			std::vector<ActiveConstraintRef>& active,
			FarkasVerifyScratch&              scratch,
			std::string&                      error_out
		)
		{
			if (certificate.nodes.empty())
			{
				error_out = "Farkas certificate has no proof nodes";
				return false;
			}
			active.clear();
			const std::size_t need = certificate.base_constraints.size() + 128u;
			if (active.capacity() < need)
				active.reserve(need);
			for (const KernelLinearConstraint& c: certificate.base_constraints)
				active.push_back(ActiveConstraintRef{c.terms.data(), c.terms.size(), c.rhs});
			std::size_t steps_remaining        = 4096;
			std::size_t coeff_visits_remaining = 8u * 1024u * 1024u;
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
				const std::array<std::uint8_t, 32> actual_hash = ComputeVerificationIRHash(*module);
				if (certificate.ir_hash != actual_hash)
				{
					add_error(
						SourceSpan{},
						"proof certificate IR hash mismatch",
						"certificate 256-bit SHA-256 IR hash does not match the VerificationModule being verified"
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

			FlatObligationKeySet seen_keys;
			seen_keys.Reserve(certificate.obligations.size());
			std::vector<ActiveConstraintRef> farkas_active;
			FarkasVerifyScratch              farkas_scratch;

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
					if (seen_keys.Contains(dup_key))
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
							ok = VerifyFarkasCertificateWithScratch(
								ob.witness.farkas, farkas_active, farkas_scratch, err
							);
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
						else if (module && ir_inst
						         && ob.witness.enum_wrapping != ir_inst->in_wrapping)
							err = "enum membership witness wrapping mode does not match "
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
					seen_keys.Insert(ObligationKey{
						ob.function_id.value,
						ob.instruction_id.value,
						static_cast<std::uint8_t>(ob.kind),
						ob.clause_index,
					});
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
						if (seen_keys.Contains(key))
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

	std::array<std::uint8_t, 32> ComputeVerificationIRHash(const VerificationModule& module)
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
		static constexpr std::string_view kIrHashDomain = "RHN-VIR-SHA256-v1";
		ByteWriter w;
		w.String(kIrHashDomain);
		w.String(module_string(module.name));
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
			w.Bool(fn.is_export);
			w.Bool(fn.is_spec);
			w.Bool(fn.is_lemma);
			w.Bool(fn.is_global_initializer);
			w.Bool(fn.is_contract_pure);
			w.Bool(fn.has_explicit_ensures);
			w.Bool(fn.has_explicit_modifies);
			w.U32(static_cast<std::uint32_t>(fn.out_param_fields_known.size()));
			for (bool known: fn.out_param_fields_known)
				w.Bool(known);
			w.U32(static_cast<std::uint32_t>(fn.out_param_written_masks.size()));
			for (std::uint64_t mask: fn.out_param_written_masks)
				w.U64(mask);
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
				w.Bool(blk.terminator.diagnose_impossible);
			}
			w.U32(static_cast<std::uint32_t>(fn.instructions.size()));
			for (const VerificationInstruction& inst: fn.instructions)
			{
				w.U8(static_cast<std::uint8_t>(inst.operation));
				w.U32(inst.block.value);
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
				w.Bool(inst.is_augmented_assignment);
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
		return KernelSha256(w.Data().data(), w.Data().size());
	}

	bool VerifyFarkasCertificate(
		const KernelFarkasCertificate& certificate,
		std::string&                   error_out
	)
	{
		std::vector<ActiveConstraintRef> active;
		FarkasVerifyScratch              scratch;
		return VerifyFarkasCertificateWithScratch(certificate, active, scratch, error_out);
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
		w.Bytes32(certificate.ir_hash);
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
					// Mandatory discriminator bit `0x80` separates the signedness-aware flags
					// layout (`0x80..0x83`) unambiguously from legacy Boolean encodings (`0x00`/`0x01`).
					w.U32(pw.enum_type.value);
					w.I128(pw.enum_interval.lo);
					w.I128(pw.enum_interval.hi);
					w.U32(pw.target_bit_width);
					w.U8(static_cast<std::uint8_t>(
						std::uint8_t{0x80u}
						| (pw.enum_wrapping ? std::uint8_t{1u} : std::uint8_t{0u})
						| (pw.target_is_signed ? std::uint8_t{2u} : std::uint8_t{0u})
					));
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

		const auto digest = KernelSha256(w.Data().data(), w.Data().size());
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
		const auto expected_digest = KernelSha256(data, size - 32);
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
		cert.ir_hash     = r.Bytes32();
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
										r.ReadTermPairs(mn, node.farkas.multipliers);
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
						pw.enum_type.value            = r.U32();
						pw.enum_interval.lo           = r.I128();
						pw.enum_interval.hi           = r.I128();
						pw.target_bit_width           = r.U32();
						const std::uint8_t enum_flags = r.U8();
						if (!r.Ok() || (enum_flags & std::uint8_t{0x80u}) == 0u
						    || (enum_flags & ~std::uint8_t{0x83u}) != 0u)
						{
							error_out = "legacy or invalid enum witness flags in certificate";
							return std::nullopt;
						}
						pw.enum_wrapping    = (enum_flags & std::uint8_t{1u}) != 0u;
						pw.target_is_signed = (enum_flags & std::uint8_t{2u}) != 0u;
						const std::uint32_t cn = r.U32();
						if (!r.Ok() || cn > 65536)
						{
							error_out = "invalid enum case count in certificate";
							return std::nullopt;
						}
						r.ReadU64Vec(cn, pw.enum_cases);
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
							r.ReadU32Vec(ln, c.lits);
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
							r.ReadU32Vec(ln, s.lits);
							const std::uint32_t hn = r.U32();
							if (!r.Ok() || hn > 65536u)
							{
								error_out = "invalid RUP step hint count in certificate";
								return std::nullopt;
							}
							r.ReadU32Vec(hn, s.hints);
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
		const std::vector<std::uint8_t> bytes = SerializeProofCertificate(certificate);
#if defined(_WIN32)
		const DWORD pid = GetCurrentProcessId();
		std::mt19937_64 rng(
			static_cast<std::uint64_t>(
				std::chrono::steady_clock::now().time_since_epoch().count()
			)
			^ (static_cast<std::uint64_t>(pid) << 32u)
		);
		HANDLE      handle = INVALID_HANDLE_VALUE;
		std::string tmp_path;
		for (int attempt = 0; attempt < 256; ++attempt)
		{
			tmp_path = path + ".tmp." + std::to_string(pid) + "." + std::to_string(rng());
			handle   = CreateFileA(
				tmp_path.c_str(),
				GENERIC_WRITE,
				0,
				nullptr,
				CREATE_NEW,
				FILE_ATTRIBUTE_NORMAL,
				nullptr
			);
			if (handle != INVALID_HANDLE_VALUE || GetLastError() != ERROR_FILE_EXISTS)
				break;
		}
		if (handle == INVALID_HANDLE_VALUE)
		{
			error_out = "cannot open `" + path + "` for writing";
			return false;
		}
		std::size_t written = 0;
		bool        ok      = true;
		while (written < bytes.size())
		{
			const DWORD chunk =
				static_cast<DWORD>(std::min<std::size_t>(bytes.size() - written, 0x7fff0000u));
			DWORD got = 0;
			if (!WriteFile(handle, bytes.data() + written, chunk, &got, nullptr) || got == 0)
			{
				ok = false;
				break;
			}
			written += static_cast<std::size_t>(got);
		}
		if (!CloseHandle(handle))
			ok = false;
		if (!ok)
		{
			DeleteFileA(tmp_path.c_str());
			error_out = "failed writing proof certificate `" + path + "`";
			return false;
		}
		bool moved = false;
		for (int retry = 0; retry < 20; ++retry)
		{
			if (MoveFileExA(tmp_path.c_str(), path.c_str(), MOVEFILE_REPLACE_EXISTING))
			{
				moved = true;
				break;
			}
			const DWORD err = GetLastError();
			if (err != ERROR_SHARING_VIOLATION && err != ERROR_ACCESS_DENIED)
				break;
			Sleep(50u);
		}
		if (!moved)
		{
			DeleteFileA(tmp_path.c_str());
			error_out = "failed finalizing proof certificate `" + path + "`";
			return false;
		}
		return true;
#else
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
#endif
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
		const auto                fsize = fs::file_size(path, ec);
		if (!ec && fsize > 0u && fsize <= (512ull << 20))
			bytes.reserve(static_cast<std::size_t>(fsize));
		char buf[65536];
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
		    << " (v" << certificate.format_version << ", ir_hash=sha256:"
		    << Sha256Hex(certificate.ir_hash) << ")\n"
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
			out << "VERIFIED-PARTIAL (prover-trusted: " << result.domain_step_present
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
		options.strict_kernel = true;
		bool        strict_explicit    = false;
		bool        allow_prover_steps = false;
		bool        print_summary      = true;
		std::string cert_path;

		for (const std::string& arg: arguments)
		{
			if (arg == "-h" || arg == "--help")
			{
				standard_output
					<< "Usage: rhenium-verify-cert [OPTIONS] CERT.rhcert\n\n"
					<< "Independently verify a Rhenium binary proof certificate using only\n"
					<< "the standalone proof-checking kernel (zero prover/SMT/LLVM deps).\n\n"
					<< "Options:\n"
					<< "  -h, --help            Show this help\n"
					<< "  --minimal-tcb         Require 100% kernel-verified witnesses (default)\n"
					<< "  --allow-prover-steps  Allow prover-trusted DomainStep witnesses (VERIFIED-PARTIAL)\n"
					<< "  --quiet               Suppress summary output on success\n";
				return 0;
			}
			if (arg == "--minimal-tcb" || arg == "--strict-kernel" || arg == "--strict")
			{
				strict_explicit = true;
				continue;
			}
			if (arg == "--allow-prover-steps")
			{
				allow_prover_steps = true;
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

		if (strict_explicit && allow_prover_steps)
		{
			standard_error
				<< "rhenium-verify-cert: --minimal-tcb cannot be combined with "
				   "--allow-prover-steps\n";
			return 2;
		}
		options.strict_kernel = !allow_prover_steps;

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
