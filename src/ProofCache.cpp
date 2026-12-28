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
		constexpr std::uint32_t kFormatVersion   = 3;
		constexpr std::uint32_t kMaxCacheEntries = 262144;
		constexpr std::uint32_t kMaxModelValues  = 1024;
		constexpr std::uint32_t kMaxStringBytes  = 4096;
		constexpr std::uint32_t kMaxFarkasItems  = 65536;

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

		void WriteI128(std::vector<std::uint8_t>& buf, KernelInt128 v)
		{
			const KernelUInt128 u = static_cast<KernelUInt128>(v);
			WriteU64(buf, static_cast<std::uint64_t>(u));
			WriteU64(buf, static_cast<std::uint64_t>(u >> 64));
		}

		void WriteLinearConstraint(
			std::vector<std::uint8_t>&    buf,
			const KernelLinearConstraint& c
		)
		{
			WriteU32(buf, static_cast<std::uint32_t>(c.terms.size()));
			for (const auto& [var_id, coeff]: c.terms)
			{
				WriteU32(buf, var_id);
				WriteI128(buf, coeff);
			}
			WriteI128(buf, c.rhs);
		}

		void WriteFarkas(std::vector<std::uint8_t>& buf, const KernelFarkasCertificate& fc)
		{
			WriteU32(buf, static_cast<std::uint32_t>(fc.base_constraints.size()));
			for (const auto& c: fc.base_constraints)
				WriteLinearConstraint(buf, c);
			WriteU32(buf, static_cast<std::uint32_t>(fc.disjunctions.size()));
			for (const auto& [lhs, rhs]: fc.disjunctions)
			{
				WriteU32(buf, static_cast<std::uint32_t>(lhs.size()));
				for (const auto& c: lhs)
					WriteLinearConstraint(buf, c);
				WriteU32(buf, static_cast<std::uint32_t>(rhs.size()));
				for (const auto& c: rhs)
					WriteLinearConstraint(buf, c);
			}
			WriteU32(buf, static_cast<std::uint32_t>(fc.nodes.size()));
			for (const auto& n: fc.nodes)
			{
				WriteU8(buf, static_cast<std::uint8_t>(n.kind));
				WriteU32(buf, static_cast<std::uint32_t>(n.farkas.multipliers.size()));
				for (const auto& [ci, w]: n.farkas.multipliers)
				{
					WriteU32(buf, ci);
					WriteI128(buf, w);
				}
				WriteU32(buf, n.split_var);
				WriteI128(buf, n.split_floor);
				WriteU32(buf, n.disjunction_index);
				WriteU32(buf, n.left_child);
				WriteU32(buf, n.right_child);
				WriteU32(buf, static_cast<std::uint32_t>(n.small_domain_boxes.size()));
				for (const auto& [vid, iv]: n.small_domain_boxes)
				{
					WriteU32(buf, vid);
					WriteI128(buf, iv.lo);
					WriteI128(buf, iv.hi);
				}
			}
			WriteU32(buf, fc.root);
			WriteU64(buf, fc.vc_hash);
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

			KernelInt128 I128()
			{
				const std::uint64_t lo = U64();
				const std::uint64_t hi = U64();
				return static_cast<KernelInt128>(
					(static_cast<KernelUInt128>(hi) << 64) | static_cast<KernelUInt128>(lo)
				);
			}

			KernelLinearConstraint ReadLinearConstraint()
			{
				KernelLinearConstraint c;
				const std::uint32_t    n = U32();
				if (!m_ok || n > kMaxFarkasItems)
				{
					m_ok = false;
					return c;
				}
				c.terms.reserve(n);
				for (std::uint32_t i = 0; i < n && m_ok; ++i)
				{
					const std::uint32_t vid   = U32();
					const KernelInt128  coeff = I128();
					c.terms.emplace_back(vid, coeff);
				}
				c.rhs = I128();
				return c;
			}

			KernelFarkasCertificate ReadFarkas()
			{
				KernelFarkasCertificate fc;
				const std::uint32_t     bc = U32();
				if (!m_ok || bc > kMaxFarkasItems)
				{
					m_ok = false;
					return fc;
				}
				fc.base_constraints.reserve(bc);
				for (std::uint32_t i = 0; i < bc && m_ok; ++i)
					fc.base_constraints.push_back(ReadLinearConstraint());
				const std::uint32_t dc = U32();
				if (!m_ok || dc > kMaxFarkasItems)
				{
					m_ok = false;
					return fc;
				}
				fc.disjunctions.reserve(dc);
				for (std::uint32_t i = 0; i < dc && m_ok; ++i)
				{
					const std::uint32_t ln = U32();
					if (!m_ok || ln > kMaxFarkasItems)
					{
						m_ok = false;
						return fc;
					}
					std::vector<KernelLinearConstraint> lhs;
					lhs.reserve(ln);
					for (std::uint32_t j = 0; j < ln && m_ok; ++j)
						lhs.push_back(ReadLinearConstraint());
					const std::uint32_t rn = U32();
					if (!m_ok || rn > kMaxFarkasItems)
					{
						m_ok = false;
						return fc;
					}
					std::vector<KernelLinearConstraint> rhs;
					rhs.reserve(rn);
					for (std::uint32_t j = 0; j < rn && m_ok; ++j)
						rhs.push_back(ReadLinearConstraint());
					fc.disjunctions.emplace_back(std::move(lhs), std::move(rhs));
				}
				const std::uint32_t nc = U32();
				if (!m_ok || nc > kMaxFarkasItems)
				{
					m_ok = false;
					return fc;
				}
				fc.nodes.reserve(nc);
				for (std::uint32_t i = 0; i < nc && m_ok; ++i)
				{
					KernelProofNode n;
					const std::uint8_t k = U8();
					if (k > static_cast<std::uint8_t>(KernelProofNode::Kind::SmallDomainCheck))
					{
						m_ok = false;
						return fc;
					}
					n.kind = static_cast<KernelProofNode::Kind>(k);
					const std::uint32_t wc = U32();
					if (!m_ok || wc > kMaxFarkasItems)
					{
						m_ok = false;
						return fc;
					}
					n.farkas.multipliers.reserve(wc);
					for (std::uint32_t j = 0; j < wc && m_ok; ++j)
					{
						const std::uint32_t ci = U32();
						const KernelInt128  w  = I128();
						n.farkas.multipliers.emplace_back(ci, w);
					}
					n.split_var         = U32();
					n.split_floor       = I128();
					n.disjunction_index = U32();
					n.left_child        = U32();
					n.right_child       = U32();
					const std::uint32_t bcnt = U32();
					if (!m_ok || bcnt > kMaxFarkasItems)
					{
						m_ok = false;
						return fc;
					}
					n.small_domain_boxes.reserve(bcnt);
					for (std::uint32_t j = 0; j < bcnt && m_ok; ++j)
					{
						const std::uint32_t vid = U32();
						const KernelInt128  lo  = I128();
						const KernelInt128  hi  = I128();
						n.small_domain_boxes.emplace_back(vid, KernelInterval{lo, hi});
					}
					fc.nodes.push_back(std::move(n));
				}
				fc.root    = U32();
				fc.vc_hash = U64();
				return fc;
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
		namespace fs = std::filesystem;
		std::error_code ec;
		if (fs::is_directory(path, ec))
			return false;
		std::ifstream in(path, std::ios::binary);
		if (!in)
			return false;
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
			return false;
		if (bytes.size() < 40)
			return false;
		if (std::memcmp(bytes.data(), kMagic, 4) != 0)
			return false;

		Reader              hdr(bytes.data() + 4, 4);
		const std::uint32_t version = hdr.U32();
		if (version != kFormatVersion)
			return false;
		const auto actual_digest = Sha256(bytes.data() + 40, bytes.size() - 40);
		if (std::memcmp(bytes.data() + 8, actual_digest.data(), 32) != 0)
			return false;

		Reader body(bytes.data() + 40, bytes.size() - 40);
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
			const std::uint8_t has_proof = body.U8();
			if (has_proof > 1)
				return false;
			if (has_proof == 1)
				entry.proof = body.ReadFarkas();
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
			if (e.proof)
			{
				WriteU8(payload, 1u);
				WriteFarkas(payload, *e.proof);
			}
			else
			{
				WriteU8(payload, 0u);
			}
		}

		std::vector<std::uint8_t> full;
		full.reserve(40 + payload.size());
		full.insert(full.end(), kMagic, kMagic + 4);
		WriteU32(full, kFormatVersion);
		const auto digest = Sha256(payload.data(), payload.size());
		full.insert(full.end(), digest.begin(), digest.end());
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
		res.proof          = entry.proof;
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
		if (result.vc_hash == 0 || result.solver_version.empty()
		    || result.solver_version.size() > kMaxStringBytes)
			return;
		if (result.proof)
		{
			const auto& fc = *result.proof;
			if (fc.base_constraints.size() > kMaxFarkasItems
			    || fc.disjunctions.size() > kMaxFarkasItems
			    || fc.nodes.size() > kMaxFarkasItems)
				return;
		}

		CachedVcEntry entry;
		entry.verdict = result.verdict;
		entry.proof   = result.proof;
		if (result.verdict == SmtVerdict::Sat)
		{
			std::unordered_map<std::string, std::string> by_name;
			for (const auto& m: result.model)
				by_name[m.name] = m.value;
			const std::vector<SmtVarId> order = CanonicalSmtVarOrder(query);
			if (order.size() > kMaxModelValues)
				return;
			entry.canonical_values.reserve(order.size());
			for (SmtVarId vid: order)
			{
				if (vid >= query.Vars().size())
					return;
				const auto it = by_name.find(query.Vars()[vid].name);
				if (it == by_name.end() || it->second.size() > kMaxStringBytes)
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
