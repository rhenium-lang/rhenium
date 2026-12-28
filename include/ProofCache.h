#pragma once

#include "SmtSolver.h"

#include <cstddef>
#include <cstdint>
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
		SmtVerdict                             verdict = SmtVerdict::Unknown;
		// Counterexample values in canonical variable order (v0, v1, ...), populated for Sat.
		std::vector<std::string>               canonical_values;
		// Replayable elementary Farkas proof certificate when available for Unsat.
		std::optional<KernelFarkasCertificate> proof;
	};

	// Thread-safe persistent content-addressed proof cache keyed by
	// (canonical_vc_hash, solver_version). Only definitive verdicts (`Unsat` and
	// verified `Sat`) are stored; `Unknown` is never cached.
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
			std::uint64_t vc_hash = 0;
			std::string   solver_version;

			bool operator==(const Key& other) const
			{
				return vc_hash == other.vc_hash && solver_version == other.solver_version;
			}
		};

		struct KeyHash
		{
			std::size_t operator()(const Key& key) const
			{
				const std::size_t h1 = std::hash<std::uint64_t>{}(key.vc_hash);
				const std::size_t h2 = std::hash<std::string>{}(key.solver_version);
				return h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2));
			}
		};

		mutable std::mutex                             m_mutex;
		std::unordered_map<Key, CachedVcEntry, KeyHash> m_entries;
		bool                                           m_dirty = false;
	};
}  // namespace Rhenium
