#include "ProofCache.h"

#include "SmtProofChecker.h"
#include "SmtWire.h"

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
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <string>
#include <vector>

namespace Rhenium
{
	namespace
	{
		constexpr std::uint8_t  kMagic[4]        = {'R', 'V', 'C', '\0'};
		constexpr std::uint32_t kFormatVersion   = 1u;
		constexpr std::uint32_t kMaxCacheEntries = 262144u;
		constexpr std::uint32_t kMaxStringBytes  = 4096u;
		constexpr std::uint32_t kMaxReplyBytes   = 8u * 1024u * 1024u;
		constexpr char          kSchemaDomain[]  = "RHN-RVC-v4-RSMT1-RSPF1";

		void WriteU8(std::vector<std::uint8_t>& buf, std::uint8_t v) { buf.push_back(v); }

		void WriteU32(std::vector<std::uint8_t>& buf, std::uint32_t v)
		{
			for (unsigned s = 0; s < 32u; s += 8u)
				buf.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
		}

		void WriteString(std::vector<std::uint8_t>& buf, std::string_view s)
		{
			WriteU32(buf, static_cast<std::uint32_t>(s.size()));
			for (char c: s)
				buf.push_back(static_cast<std::uint8_t>(c));
		}

		void WriteBytes(std::vector<std::uint8_t>& buf, const std::vector<std::uint8_t>& bytes)
		{
			WriteU32(buf, static_cast<std::uint32_t>(bytes.size()));
			buf.insert(buf.end(), bytes.begin(), bytes.end());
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
				if (!m_ok || m_pos + 1u > m_size)
				{
					m_ok = false;
					return 0;
				}
				return m_data[m_pos++];
			}

			std::uint32_t U32()
			{
				if (!m_ok || m_pos + 4u > m_size)
				{
					m_ok = false;
					return 0;
				}
				std::uint32_t v = 0;
				for (unsigned s = 0; s < 32u; s += 8u)
					v |= static_cast<std::uint32_t>(m_data[m_pos++]) << s;
				return v;
			}

			std::array<std::uint8_t, 32> Digest32()
			{
				std::array<std::uint8_t, 32> out{};
				if (!m_ok || m_pos + 32u > m_size)
				{
					m_ok = false;
					return out;
				}
				std::memcpy(out.data(), m_data + m_pos, 32u);
				m_pos += 32u;
				return out;
			}

			std::string String()
			{
				const std::uint32_t len = U32();
				if (!m_ok || len > kMaxStringBytes || len > m_size - m_pos)
				{
					m_ok = false;
					return {};
				}
				std::string out(reinterpret_cast<const char*>(m_data + m_pos), len);
				m_pos += len;
				return out;
			}

			std::vector<std::uint8_t> Bytes(std::uint32_t max_len)
			{
				const std::uint32_t len = U32();
				if (!m_ok || len > max_len || len > m_size - m_pos)
				{
					m_ok = false;
					return {};
				}
				std::vector<std::uint8_t> out(m_data + m_pos, m_data + m_pos + len);
				m_pos += len;
				return out;
			}

		private:
			const std::uint8_t* m_data = nullptr;
			std::size_t         m_size = 0;
			std::size_t         m_pos  = 0;
			bool                m_ok   = true;
		};

		// Compute canonical alpha-invariant 256-bit SHA-256 key directly from the
		// canonical RSMT v1 wire encoding of `query` (with vc_hash zeroed in header).
		bool ComputeCanonicalQueryDigest(
			const SmtQuery&               query,
			std::array<std::uint8_t, 32>& out_digest,
			std::vector<SmtVarId>&        out_canonical_vars
		)
		{
			std::vector<std::uint8_t> wire_bytes;
			std::string               err;
			if (!EncodeSmtQueryWire(query, 0u, wire_bytes, out_canonical_vars, err))
				return false;
			std::vector<std::uint8_t> preimage;
			preimage.reserve(sizeof(kSchemaDomain) + wire_bytes.size());
			preimage.insert(
				preimage.end(),
				reinterpret_cast<const std::uint8_t*>(kSchemaDomain),
				reinterpret_cast<const std::uint8_t*>(kSchemaDomain) + sizeof(kSchemaDomain)
			);
			preimage.insert(preimage.end(), wire_bytes.begin(), wire_bytes.end());
			out_digest = Sha256(preimage.data(), preimage.size());
			return true;
		}

		// Independently replay a cached RSMR v1 reply against the live `SmtQuery`.
		bool ReplayCachedEntry(
			const SmtQuery&              query,
			const std::vector<SmtVarId>& canonical_vars,
			std::uint64_t                vc_hash,
			std::string_view             solver_version,
			const CachedVcEntry&         entry,
			SmtResult&                   out_res
		)
		{
			if (entry.reply_wire.size() < kWireHeaderBytes)
				return false;
			DecodedSmtReply decoded;
			std::string     err;
			if (!DecodeSmtReplyWire(
					entry.reply_wire.data(),
					entry.reply_wire.size(),
					query,
					canonical_vars,
					0u,
					decoded,
					err
				))
				return false;

			out_res                     = SmtResult{};
			out_res.solver_version      = std::string(solver_version);
			out_res.vc_hash             = vc_hash;
			out_res.cache_hit           = true;
			out_res.verified_reply_wire = entry.reply_wire;

			if (entry.verdict == SmtVerdict::Unsat)
			{
				if (decoded.verdict != SmtWireVerdict::Unsat)
					return false;
				if (!VerifySmtProofAgainstQuery(query, canonical_vars, 0u, decoded, err))
					return false;
				if (decoded.rup_proof.has_value())
				{
					decoded.rup_proof->vc_hash = vc_hash;
					out_res.verdict            = SmtVerdict::Unsat;
					out_res.rup_proof          = std::move(decoded.rup_proof);
					out_res.proof_verified     = true;
					return true;
				}
				if (decoded.farkas_proof.has_value())
				{
					RemapFarkasCertificateVarsToQuery(
						*decoded.farkas_proof,
						static_cast<std::uint32_t>(query.Vars().size()),
						canonical_vars,
						decoded.uf_wrapper ? &*decoded.uf_wrapper : nullptr
					);
					decoded.farkas_proof->vc_hash = vc_hash;
					out_res.verdict               = SmtVerdict::Unsat;
					out_res.proof                 = std::move(decoded.farkas_proof);
					out_res.proof_verified        = true;
					return true;
				}
				return false;
			}

			if (entry.verdict == SmtVerdict::Sat)
			{
				if (decoded.verdict != SmtWireVerdict::Sat || !decoded.has_model)
					return false;
				if (!EvaluateSmtQueryModel(query, decoded.model, err))
					return false;
				out_res.verdict = SmtVerdict::Sat;
				out_res.model   = FormatDecodedSmtModel(query, decoded.model);
				return true;
			}

			return false;
		}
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
		if (in.bad() || bytes.size() < 40u)
			return false;
		if (std::memcmp(bytes.data(), kMagic, 4u) != 0)
			return false;

		Reader              hdr(bytes.data() + 4u, 4u);
		const std::uint32_t version = hdr.U32();
		if (version != kFormatVersion)
			return false;
		const auto actual_digest = Sha256(bytes.data() + 40u, bytes.size() - 40u);
		if (std::memcmp(bytes.data() + 8u, actual_digest.data(), 32u) != 0)
			return false;

		Reader              body(bytes.data() + 40u, bytes.size() - 40u);
		const std::uint32_t count = body.U32();
		if (!body.Ok() || count > kMaxCacheEntries)
			return false;

		std::unordered_map<Key, CachedVcEntry, KeyHash> loaded;
		loaded.reserve(count);
		for (std::uint32_t i = 0; i < count && body.Ok(); ++i)
		{
			Key key;
			key.query_sha256        = body.Digest32();
			key.solver_version      = body.String();
			const std::uint8_t vtag = body.U8();
			if (vtag != 0u && vtag != 1u)
				return false;
			CachedVcEntry entry;
			entry.verdict    = (vtag == 0u) ? SmtVerdict::Unsat : SmtVerdict::Sat;
			entry.reply_wire = body.Bytes(kMaxReplyBytes);
			if (!body.Ok() || entry.reply_wire.size() < kWireHeaderBytes)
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
				if (a.first.query_sha256 != b.first.query_sha256)
					return a.first.query_sha256 < b.first.query_sha256;
				return a.first.solver_version < b.first.solver_version;
			}
		);

		std::vector<std::uint8_t> payload;
		WriteU32(payload, static_cast<std::uint32_t>(snapshot.size()));
		for (const auto& [k, e]: snapshot)
		{
			payload.insert(payload.end(), k.query_sha256.begin(), k.query_sha256.end());
			WriteString(payload, k.solver_version);
			WriteU8(payload, e.verdict == SmtVerdict::Unsat ? 0u : 1u);
			WriteBytes(payload, e.reply_wire);
		}

		std::vector<std::uint8_t> full;
		full.reserve(40u + payload.size());
		full.insert(full.end(), kMagic, kMagic + 4u);
		WriteU32(full, kFormatVersion);
		const auto digest = Sha256(payload.data(), payload.size());
		full.insert(full.end(), digest.begin(), digest.end());
		full.insert(full.end(), payload.begin(), payload.end());

		namespace fs = std::filesystem;
		std::error_code ec;
		const fs::path  target(path);
		if (target.has_parent_path())
			fs::create_directories(target.parent_path(), ec);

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
			return false;

		std::size_t written = 0;
		bool        ok      = true;
		while (written < full.size())
		{
			const DWORD chunk =
				static_cast<DWORD>(std::min<std::size_t>(full.size() - written, 0x7fff0000u));
			DWORD got = 0;
			if (!WriteFile(handle, full.data() + written, chunk, &got, nullptr) || got == 0)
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
			return false;
		}
		return true;
#else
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
#endif
	}

	std::optional<SmtResult> ProofCache::Lookup(
		const SmtQuery&  query,
		std::uint64_t    vc_hash,
		std::string_view solver_version
	) const
	{
		std::array<std::uint8_t, 32> digest{};
		std::vector<SmtVarId>        canonical_vars;
		if (!ComputeCanonicalQueryDigest(query, digest, canonical_vars))
			return std::nullopt;

		Key           key{digest, std::string(solver_version)};
		CachedVcEntry entry;
		{
			std::lock_guard<std::mutex> lock(m_mutex);
			const auto                  it = m_entries.find(key);
			if (it == m_entries.end())
				return std::nullopt;
			entry = it->second;
		}

		// ALWAYS replay the cached proof / model against the live `SmtQuery`!
		SmtResult replayed;
		if (!ReplayCachedEntry(query, canonical_vars, vc_hash, solver_version, entry, replayed))
			return std::nullopt;
		return replayed;
	}

	void ProofCache::Store(const SmtQuery& query, const SmtResult& result)
	{
		if (result.verdict != SmtVerdict::Unsat && result.verdict != SmtVerdict::Sat)
			return;
		if (result.solver_version.empty() || result.solver_version.size() > kMaxStringBytes)
			return;
		if (result.verified_reply_wire.size() < kWireHeaderBytes
		    || result.verified_reply_wire.size() > kMaxReplyBytes)
			return;

		std::array<std::uint8_t, 32> digest{};
		std::vector<SmtVarId>        canonical_vars;
		if (!ComputeCanonicalQueryDigest(query, digest, canonical_vars))
			return;

		CachedVcEntry entry;
		entry.verdict    = result.verdict;
		entry.reply_wire = result.verified_reply_wire;

		// Only cache entries that independently replay cleanly against `query`!
		SmtResult verify_tmp;
		if (!ReplayCachedEntry(
				query, canonical_vars, result.vc_hash, result.solver_version, entry, verify_tmp
			))
			return;

		std::lock_guard<std::mutex> lock(m_mutex);
		if (m_entries.size() >= kMaxCacheEntries)
			return;
		m_entries[Key{digest, result.solver_version}] = std::move(entry);
		m_dirty                                       = true;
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
