#include "ProofCache.h"

#include <unistd.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint8_t  kMagic[4]        = {'R', 'V', 'C', '\0'};
		constexpr std::uint32_t kFormatVersion   = 1;
		constexpr std::uint32_t kMaxCacheEntries = 262144;
		constexpr std::uint32_t kMaxModelValues  = 1024;
		constexpr std::uint32_t kMaxStringBytes  = 4096;

		std::uint64_t Fnv1a64(const std::uint8_t* data, std::size_t size)
		{
			std::uint64_t hash = 14695981039346656037ULL;
			for (std::size_t i = 0; i < size; ++i)
			{
				hash ^= static_cast<std::uint64_t>(data[i]);
				hash *= 1099511628211ULL;
			}
			return hash;
		}

		void WriteU8(std::vector<std::uint8_t>& buf, std::uint8_t v) { buf.push_back(v); }

		void WriteU32(std::vector<std::uint8_t>& buf, std::uint32_t v)
		{
			for (unsigned s = 0; s < 32; s += 8)
				buf.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
		}

		void WriteU64(std::vector<std::uint8_t>& buf, std::uint64_t v)
		{
			for (unsigned s = 0; s < 64; s += 8)
				buf.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
		}

		void WriteString(std::vector<std::uint8_t>& buf, std::string_view s)
		{
			WriteU32(buf, static_cast<std::uint32_t>(s.size()));
			for (char c: s)
				buf.push_back(static_cast<std::uint8_t>(c));
		}

		class Reader
		{
		public:
			Reader(const std::uint8_t* data, std::size_t size)
				: m_data(data)
				, m_size(size)
			{}

			bool Ok() const { return m_ok; }
			bool AtEnd() const { return m_pos == m_size; }

			std::uint8_t U8()
			{
				if (!m_ok || m_pos + 1 > m_size)
				{
					m_ok = false;
					return 0;
				}
				return m_data[m_pos++];
			}

			std::uint32_t U32()
			{
				if (!m_ok || m_pos + 4 > m_size)
				{
					m_ok = false;
					return 0;
				}
				std::uint32_t v = 0;
				for (unsigned s = 0; s < 32; s += 8)
					v |= static_cast<std::uint32_t>(m_data[m_pos++]) << s;
				return v;
			}

			std::uint64_t U64()
			{
				if (!m_ok || m_pos + 8 > m_size)
				{
					m_ok = false;
					return 0;
				}
				std::uint64_t v = 0;
				for (unsigned s = 0; s < 64; s += 8)
					v |= static_cast<std::uint64_t>(m_data[m_pos++]) << s;
				return v;
			}

			std::string String()
			{
				const std::uint32_t len = U32();
				if (!m_ok || len > kMaxStringBytes || m_pos + len > m_size)
				{
					m_ok = false;
					return {};
				}
				std::string out(reinterpret_cast<const char*>(m_data + m_pos), len);
				m_pos += len;
				return out;
			}

		private:
			const std::uint8_t* m_data = nullptr;
			std::size_t         m_size = 0;
			std::size_t         m_pos  = 0;
			bool                m_ok   = true;
		};
	}  // namespace

	bool ProofCache::LoadFromFile(const std::string& path)
	{
		std::ifstream in(path, std::ios::binary);
		if (!in)
			return false;
		std::vector<std::uint8_t> bytes(
			(std::istreambuf_iterator<char>(in)),
			std::istreambuf_iterator<char>()
		);
		if (bytes.size() < 16)
			return false;
		if (std::memcmp(bytes.data(), kMagic, 4) != 0)
			return false;

		Reader hdr(bytes.data() + 4, 12);
		const std::uint32_t version = hdr.U32();
		const std::uint64_t stored_checksum = hdr.U64();
		if (version != kFormatVersion)
			return false;
		const std::uint64_t actual_checksum = Fnv1a64(bytes.data() + 16, bytes.size() - 16);
		if (stored_checksum != actual_checksum)
			return false;

		Reader body(bytes.data() + 16, bytes.size() - 16);
		const std::uint32_t count = body.U32();
		if (!body.Ok() || count > kMaxCacheEntries)
			return false;

		std::unordered_map<Key, CachedVcEntry, KeyHash> loaded;
		loaded.reserve(count);
		for (std::uint32_t i = 0; i < count && body.Ok(); ++i)
		{
			Key key;
			key.vc_hash        = body.U64();
			key.solver_version = body.String();
			const std::uint8_t vtag = body.U8();
			if (vtag != 0 && vtag != 1)
				return false;
			CachedVcEntry entry;
			entry.verdict = vtag == 0 ? SmtVerdict::Unsat : SmtVerdict::Sat;
			const std::uint32_t mcount = body.U32();
			if (!body.Ok() || mcount > kMaxModelValues)
				return false;
			entry.canonical_values.reserve(mcount);
			for (std::uint32_t m = 0; m < mcount && body.Ok(); ++m)
				entry.canonical_values.push_back(body.String());
			if (!body.Ok())
				return false;
			loaded.emplace(std::move(key), std::move(entry));
		}
		if (!body.Ok() || !body.AtEnd())
			return false;

		std::lock_guard<std::mutex> lock(m_mutex);
		m_entries = std::move(loaded);
		m_dirty   = false;
		return true;
	}

	bool ProofCache::SaveToFile(const std::string& path) const
	{
		std::vector<std::pair<Key, CachedVcEntry>> snapshot;
		{
			std::lock_guard<std::mutex> lock(m_mutex);
			snapshot.reserve(m_entries.size());
			for (const auto& [k, v]: m_entries)
				snapshot.emplace_back(k, v);
		}
		std::sort(
			snapshot.begin(),
			snapshot.end(),
			[](const auto& a, const auto& b)
			{
				if (a.first.vc_hash != b.first.vc_hash)
					return a.first.vc_hash < b.first.vc_hash;
				return a.first.solver_version < b.first.solver_version;
			}
		);

		std::vector<std::uint8_t> payload;
		WriteU32(payload, static_cast<std::uint32_t>(snapshot.size()));
		for (const auto& [k, e]: snapshot)
		{
			WriteU64(payload, k.vc_hash);
			WriteString(payload, k.solver_version);
			WriteU8(payload, e.verdict == SmtVerdict::Unsat ? 0u : 1u);
			WriteU32(payload, static_cast<std::uint32_t>(e.canonical_values.size()));
			for (const std::string& v: e.canonical_values)
				WriteString(payload, v);
		}

		std::vector<std::uint8_t> full;
		full.reserve(16 + payload.size());
		full.insert(full.end(), kMagic, kMagic + 4);
		WriteU32(full, kFormatVersion);
		WriteU64(full, Fnv1a64(payload.data(), payload.size()));
		full.insert(full.end(), payload.begin(), payload.end());

		namespace fs = std::filesystem;
		std::error_code ec;
		const fs::path  target(path);
		if (target.has_parent_path())
			fs::create_directories(target.parent_path(), ec);

		std::string       tmp_tmpl = path + ".tmp.XXXXXX";
		std::vector<char> tmp_buf(tmp_tmpl.begin(), tmp_tmpl.end());
		tmp_buf.push_back('\0');
		const int fd = mkstemp(tmp_buf.data());
		if (fd < 0)
			return false;

		std::size_t written = 0;
		bool        ok      = true;
		while (written < full.size())
		{
			const ssize_t n = write(fd, full.data() + written, full.size() - written);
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
			return false;
		}
		if (std::rename(tmp_buf.data(), path.c_str()) != 0)
		{
			std::remove(tmp_buf.data());
			return false;
		}
		return true;
	}

	std::optional<SmtResult> ProofCache::Lookup(
		const SmtQuery&  query,
		std::uint64_t    vc_hash,
		std::string_view solver_version
	) const
	{
		Key key{vc_hash, std::string(solver_version)};
		CachedVcEntry entry;
		{
			std::lock_guard<std::mutex> lock(m_mutex);
			const auto                  it = m_entries.find(key);
			if (it == m_entries.end())
				return std::nullopt;
			entry = it->second;
		}

		SmtResult res;
		res.verdict        = entry.verdict;
		res.solver_version = std::string(solver_version);
		res.vc_hash        = vc_hash;
		res.cache_hit      = true;
		if (entry.verdict == SmtVerdict::Sat)
		{
			const std::vector<SmtVarId> order = CanonicalSmtVarOrder(query);
			if (entry.canonical_values.size() != order.size())
				return std::nullopt;
			// Map canonical v0..vN values back to the querying VC's real source variable names
			// in declaration order.
			std::vector<std::string> by_var(query.Vars().size());
			for (std::size_t ci = 0; ci < order.size(); ++ci)
				if (order[ci] < by_var.size())
					by_var[order[ci]] = entry.canonical_values[ci];
			res.model.reserve(query.Vars().size());
			for (std::size_t vi = 0; vi < query.Vars().size(); ++vi)
				res.model.push_back(SmtCounterexampleEntry{query.Vars()[vi].name, by_var[vi]});
		}
		return res;
	}

	void ProofCache::Store(const SmtQuery& query, const SmtResult& result)
	{
		if (result.verdict != SmtVerdict::Unsat && result.verdict != SmtVerdict::Sat)
			return;
		if (result.vc_hash == 0 || result.solver_version.empty())
			return;

		CachedVcEntry entry;
		entry.verdict = result.verdict;
		if (result.verdict == SmtVerdict::Sat)
		{
			std::unordered_map<std::string, std::string> by_name;
			for (const auto& m: result.model)
				by_name[m.name] = m.value;
			const std::vector<SmtVarId> order = CanonicalSmtVarOrder(query);
			entry.canonical_values.reserve(order.size());
			for (SmtVarId vid: order)
			{
				if (vid >= query.Vars().size())
					return;
				const auto it = by_name.find(query.Vars()[vid].name);
				if (it == by_name.end())
					return;
				entry.canonical_values.push_back(it->second);
			}
		}

		std::lock_guard<std::mutex> lock(m_mutex);
		if (m_entries.size() >= kMaxCacheEntries)
			return;
		m_entries[Key{result.vc_hash, result.solver_version}] = std::move(entry);
		m_dirty                                               = true;
	}

	std::size_t ProofCache::Size() const
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		return m_entries.size();
	}

	bool ProofCache::Dirty() const
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		return m_dirty;
	}

	void ProofCache::Clear()
	{
		std::lock_guard<std::mutex> lock(m_mutex);
		m_entries.clear();
		m_dirty = false;
	}
}  // namespace Rhenium
