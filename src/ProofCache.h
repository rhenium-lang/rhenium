#pragma once

#include "SmtSolver.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <mutex>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace Rhenium
{
	struct CachedVcEntry
	{
		SmtVerdict                verdict = SmtVerdict::Unknown;
		// Complete serialized RSMR v1 reply containing either the query-bound UNSAT proof
		// (RUP or Farkas + proof binding + optional UF lowering wrapper) or the typed SAT
		// model. Independently replayed against the live `SmtQuery` on EVERY cache hit!
		std::vector<std::uint8_t> reply_wire;
	};

	// Thread-safe persistent content-addressed proof cache (format v4) keyed by
	// (256-bit SHA-256 canonical query wire digest, solver_version).
	//
	// Soundness invariant: cache hits are NEVER trusted blindly. Every `Unsat` hit
	// replays `VerifySmtProofAgainstQuery` against the live `SmtQuery`; every `Sat` hit
	// replays `EvaluateSmtQueryModel` against the live `SmtQuery`. Any corrupted,
	// proof-less, or mismatched entry is treated as a cache miss.
	class ProofCache
	{
	public:
		bool LoadFromFile(const std::string& path);
		bool SaveToFile(const std::string& path) const;

		std::optional<SmtResult> Lookup(
			const SmtQuery&  query,
			std::uint64_t    vc_hash,
			std::string_view solver_version
		) const;

		void Store(const SmtQuery& query, const SmtResult& result);

		std::size_t Size() const;
		bool        Dirty() const;
		void        Clear();

	private:
		struct Key
		{
			std::array<std::uint8_t, 32> query_sha256{};
			std::string                  solver_version;

			bool operator==(const Key& other) const
			{
				return query_sha256 == other.query_sha256
				    && solver_version == other.solver_version;
			}
		};

		struct KeyHash
		{
			std::size_t operator()(const Key& key) const
			{
				std::uint64_t h1 = 0;
				std::uint64_t h2 = 0;
				std::memcpy(&h1, key.query_sha256.data(), 8);
				std::memcpy(&h2, key.query_sha256.data() + 8, 8);
				const std::size_t h3 = std::hash<std::string>{}(key.solver_version);
				std::size_t       h  = static_cast<std::size_t>(h1 ^ (h2 * 0x9e3779b97f4a7c15ULL));
				return h ^ (h3 + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2));
			}
		};

		mutable std::mutex                              m_mutex;
		std::unordered_map<Key, CachedVcEntry, KeyHash> m_entries;
		bool                                            m_dirty = false;
	};
}  // namespace Rhenium
