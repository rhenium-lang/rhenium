#include "ProofCache.h"

#include "Parser.h"
#include "ProofKernel.h"
#include "Semantics.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>
#include <unistd.h>

#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace fs = std::filesystem;

namespace
{
	using namespace Rhenium;

	class TempDirectory
	{
	public:
		TempDirectory()
		{
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'p', 'c', '-',
			                          'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}

		~TempDirectory()
		{
			std::error_code error;
			fs::remove_all(m_path, error);
		}

		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	TEST(RheniumProofCache, PersistsRoundTripsAndRemapsAlphaEquivalentCounterexamples)
	{
		TempDirectory  temp;
		const fs::path cache_file = temp.Path() / "nested" / "proofs.rvc";
		auto           solver     = CreateBuiltinSmtBackend();

		// Query 1: proved (Unsat).
		SmtQuery q_unsat;
		const SmtVarId a = q_unsat.AddVar("a", 32, false);
		const SmtVarId b = q_unsat.AddVar("b", 32, false);
		q_unsat.AddPremise(q_unsat.Binary(SmtExprKind::Le, q_unsat.Var(a), q_unsat.IntConst(10)));
		q_unsat.AddPremise(q_unsat.Binary(SmtExprKind::Le, q_unsat.Var(b), q_unsat.IntConst(20)));
		q_unsat.SetGoal(
			q_unsat.Binary(
				SmtExprKind::Le,
				q_unsat.Binary(SmtExprKind::Add, q_unsat.Var(a), q_unsat.Var(b)),
				q_unsat.IntConst(30)
			)
		);
		const SmtResult r_unsat = solver->Check(q_unsat, 50000);
		ASSERT_EQ(r_unsat.verdict, SmtVerdict::Unsat);

		// Query 2: counterexample (Sat) with variable names `index`, `input.len`.
		SmtQuery q_sat;
		const SmtVarId idx = q_sat.AddVar("index", 64, false);
		const SmtVarId len = q_sat.AddVar("input.len", 64, false);
		q_sat.SetGoal(q_sat.Binary(SmtExprKind::Lt, q_sat.Var(idx), q_sat.Var(len)));
		const SmtResult r_sat = solver->Check(q_sat, 50000);
		ASSERT_EQ(r_sat.verdict, SmtVerdict::Sat);

		// Unknown must NEVER be cached.
		SmtResult r_unknown;
		r_unknown.verdict        = SmtVerdict::Unknown;
		r_unknown.vc_hash        = 0xdeadbeefULL;
		r_unknown.solver_version = solver->Version();

		ProofCache writer;
		writer.Store(q_unsat, r_unsat);
		writer.Store(q_sat, r_sat);
		writer.Store(q_sat, r_unknown);
		EXPECT_EQ(writer.Size(), 2u);
		EXPECT_TRUE(writer.Dirty());
		ASSERT_TRUE(writer.SaveToFile(cache_file.string()));

		ProofCache reader;
		ASSERT_TRUE(reader.LoadFromFile(cache_file.string()));
		EXPECT_EQ(reader.Size(), 2u);
		EXPECT_FALSE(reader.Dirty());

		// Hit for Unsat.
		const auto hit_unsat = reader.Lookup(q_unsat, r_unsat.vc_hash, solver->Version());
		ASSERT_TRUE(hit_unsat.has_value());
		EXPECT_EQ(hit_unsat->verdict, SmtVerdict::Unsat);
		EXPECT_TRUE(hit_unsat->cache_hit);

		// Solver-version mismatch must MISS.
		EXPECT_FALSE(reader.Lookup(q_unsat, r_unsat.vc_hash, "other-solver-v99").has_value());

		// Alpha-equivalent Sat query with DIFFERENT variable names (`pos`, `buf.len`) must hit
		// AND remap counterexample values to `pos` and `buf.len`!
		SmtQuery q_sat_renamed;
		const SmtVarId buf_len = q_sat_renamed.AddVar("buf.len", 64, false);
		const SmtVarId pos     = q_sat_renamed.AddVar("pos", 64, false);
		q_sat_renamed.SetGoal(
			q_sat_renamed.Binary(SmtExprKind::Lt, q_sat_renamed.Var(pos), q_sat_renamed.Var(buf_len))
		);
		const CanonicalSmtVC canon_renamed = CanonicalizeSmtQuery(q_sat_renamed);
		ASSERT_EQ(canon_renamed.hash, r_sat.vc_hash);

		const auto hit_sat = reader.Lookup(q_sat_renamed, canon_renamed.hash, solver->Version());
		ASSERT_TRUE(hit_sat.has_value());
		EXPECT_EQ(hit_sat->verdict, SmtVerdict::Sat);
		EXPECT_TRUE(hit_sat->cache_hit);
		ASSERT_EQ(hit_sat->model.size(), 2u);
		EXPECT_EQ(hit_sat->model[0].name, "buf.len");
		EXPECT_EQ(hit_sat->model[0].value, "0");
		EXPECT_EQ(hit_sat->model[1].name, "pos");
		EXPECT_EQ(hit_sat->model[1].value, "0");
	}

	TEST(RheniumProofCache, RejectsCorruptTruncatedFilesAndIsThreadSafe)
	{
		TempDirectory  temp;
		const fs::path cache_file = temp.Path() / "corrupt.rvc";
		{
			std::ofstream out(cache_file, std::ios::binary);
			out << "RVC\0bad_payload_bytes";
		}
		ProofCache cache;
		EXPECT_FALSE(cache.LoadFromFile(cache_file.string()));
		EXPECT_EQ(cache.Size(), 0u);

		// Concurrent Store/Lookup across 4 threads under ASan using real verified proofs.
		auto solver = CreateBuiltinSmtBackend();
		std::vector<SmtQuery>  queries(16);
		std::vector<SmtResult> results(16);
		for (int i = 0; i < 16; ++i)
		{
			SmtQuery&      q = queries[i];
			const SmtVarId x = q.AddVar("x", 32, false);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(i + 1)));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(i + 10)));
			results[i] = solver->Check(q, 50000);
			ASSERT_EQ(results[i].verdict, SmtVerdict::Unsat);
			ASSERT_FALSE(results[i].verified_reply_wire.empty());
		}

		// Forged proof-less UNSAT entry must NEVER be cached!
		{
			SmtResult forged;
			forged.verdict        = SmtVerdict::Unsat;
			forged.vc_hash        = 0x12345ULL;
			forged.solver_version = "forged-v1";
			cache.Store(queries[0], forged);
			EXPECT_EQ(cache.Size(), 0u);
		}

		std::vector<std::thread> threads;
		for (int t = 0; t < 4; ++t)
		{
			threads.emplace_back([&, t]()
			{
				for (int i = 0; i < 64; ++i)
				{
					const int idx = (t * 4 + i) % 16;
					cache.Store(queries[idx], results[idx]);
					auto found =
						cache.Lookup(queries[idx], results[idx].vc_hash, results[idx].solver_version);
					EXPECT_TRUE(found.has_value());
					if (found.has_value())
					{
						EXPECT_EQ(found->verdict, SmtVerdict::Unsat);
						EXPECT_TRUE(found->proof_verified);
					}
				}
			});
		}
		for (auto& th: threads)
			th.join();
		EXPECT_EQ(cache.Size(), 16u);
	}

	TEST(RheniumProofCache, Pass11PersistsFarkasCertificatesInV3AndReportsWriteFailure)
	{
		TempDirectory  temp;
		const fs::path cache_file = temp.Path() / "v3_farkas.rvc";
		auto           solver     = CreateBuiltinSmtBackend();

		SmtQuery q;
		const SmtVarId a = q.AddVar("a", 8, false);
		q.AddPremise(q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::Div, q.Var(a), q.IntConst(8)), q.IntConst(0)));
		q.SetGoal(q.Binary(SmtExprKind::Lt, q.Var(a), q.IntConst(8)));

		const SmtResult res = solver->Check(q, 50000);
		ASSERT_EQ(res.verdict, SmtVerdict::Unsat);
		ASSERT_TRUE(res.proof.has_value());

		ProofCache writer;
		writer.Store(q, res);
		ASSERT_TRUE(writer.SaveToFile(cache_file.string()));

		ProofCache reader;
		ASSERT_TRUE(reader.LoadFromFile(cache_file.string()));
		const auto hit = reader.Lookup(q, res.vc_hash, res.solver_version);
		ASSERT_TRUE(hit.has_value());
		EXPECT_EQ(hit->verdict, SmtVerdict::Unsat);
		ASSERT_TRUE(hit->proof.has_value());
		EXPECT_EQ(hit->proof->nodes.size(), res.proof->nodes.size());

		// Writing under a regular file (impossible parent dir) must return false cleanly.
		const fs::path regular = temp.Path() / "not_a_dir";
		{
			std::ofstream out(regular);
			out << "plain";
		}
		EXPECT_FALSE(writer.SaveToFile((regular / "child.rvc").string()));
	}

	TEST(RheniumProofCache, Pass12RejectsTamperedV3PayloadsOversizedCountsAndHashCollisions)
	{
		TempDirectory temp;
		auto          solver = CreateBuiltinSmtBackend();

		SmtQuery q1;
		const SmtVarId a1 = q1.AddVar("a", 8, false);
		q1.AddPremise(q1.Binary(SmtExprKind::Eq, q1.Binary(SmtExprKind::Div, q1.Var(a1), q1.IntConst(8)), q1.IntConst(0)));
		q1.SetGoal(q1.Binary(SmtExprKind::Lt, q1.Var(a1), q1.IntConst(8)));

		// Different bit width (16 vs 8) must hash distinctly and never hit the 8-bit cache entry.
		SmtQuery q2;
		const SmtVarId a2 = q2.AddVar("a", 16, false);
		q2.AddPremise(q2.Binary(SmtExprKind::Eq, q2.Binary(SmtExprKind::Div, q2.Var(a2), q2.IntConst(8)), q2.IntConst(0)));
		q2.SetGoal(q2.Binary(SmtExprKind::Lt, q2.Var(a2), q2.IntConst(8)));

		const SmtResult res = solver->Check(q1, 50000);
		ASSERT_EQ(res.verdict, SmtVerdict::Unsat);
		const SmtResult res2 = solver->Check(q2, 50000);
		ASSERT_EQ(res2.verdict, SmtVerdict::Unsat);
		EXPECT_NE(res.vc_hash, res2.vc_hash);

		ProofCache cache;
		cache.Store(q1, res);
		EXPECT_TRUE(cache.Lookup(q1, res.vc_hash, res.solver_version).has_value());
		EXPECT_FALSE(cache.Lookup(q2, res2.vc_hash, res2.solver_version).has_value());

		const fs::path ok_file = temp.Path() / "ok.rvc";
		ASSERT_TRUE(cache.SaveToFile(ok_file.string()));

		// Truncating a valid v3 cache file at any byte offset before EOF must fail cleanly.
		std::ifstream raw_in(ok_file, std::ios::binary);
		std::string   bytes((std::istreambuf_iterator<char>(raw_in)), {});
		ASSERT_GT(bytes.size(), 32u);
		const fs::path trunc_file = temp.Path() / "trunc.rvc";
		{
			std::ofstream out(trunc_file, std::ios::binary);
			out.write(bytes.data(), static_cast<std::streamsize>(bytes.size() - 5));
		}
		ProofCache bad_reader;
		EXPECT_FALSE(bad_reader.LoadFromFile(trunc_file.string()));
		EXPECT_EQ(bad_reader.Size(), 0u);

		// Oversized entry count in header must be rejected without huge allocation.
		std::string huge_hdr = bytes.substr(0, 16);
		// Overwrite entry count (bytes 8..11) with 0x7FFFFFFF.
		huge_hdr[8]  = static_cast<char>(0xFF);
		huge_hdr[9]  = static_cast<char>(0xFF);
		huge_hdr[10] = static_cast<char>(0xFF);
		huge_hdr[11] = static_cast<char>(0x7F);
		const fs::path huge_file = temp.Path() / "huge.rvc";
		{
			std::ofstream out(huge_file, std::ios::binary);
			out.write(huge_hdr.data(), static_cast<std::streamsize>(huge_hdr.size()));
		}
		ProofCache huge_reader;
		EXPECT_FALSE(huge_reader.LoadFromFile(huge_file.string()));
		EXPECT_EQ(huge_reader.Size(), 0u);
	}

	TEST(RheniumProofCache, FormatV4ReplaysBothRupAndFarkasAndRejectsWrongQueryOrTamperedProof)
	{
		TempDirectory  temp;
		const fs::path cache_file = temp.Path() / "v4_replay.rvc";
		auto           solver     = CreateBuiltinSmtBackend();

		// 1. QF_BV UNSAT (RUP proof) + QF_LIA UNSAT (Farkas proof) both round-trip & replay!
		SmtQuery q_bv;
		const SmtVarId x = q_bv.AddBvVar("x", 16);
		q_bv.SetGoal(
			q_bv.Binary(
				SmtExprKind::Eq,
				q_bv.Binary(SmtExprKind::BvXor, q_bv.Var(x), q_bv.Var(x)),
				q_bv.BvConst(16, 0)
			)
		);
		const SmtResult r_bv = solver->Check(q_bv, 200000);
		ASSERT_EQ(r_bv.verdict, SmtVerdict::Unsat);
		ASSERT_TRUE(r_bv.rup_proof.has_value());

		SmtQuery q_lia;
		const SmtVarId a = q_lia.AddVar("a", 32, false);
		q_lia.AddPremise(q_lia.Binary(SmtExprKind::Le, q_lia.Var(a), q_lia.IntConst(5)));
		q_lia.SetGoal(q_lia.Binary(SmtExprKind::Le, q_lia.Var(a), q_lia.IntConst(6)));
		const SmtResult r_lia = solver->Check(q_lia, 200000);
		ASSERT_EQ(r_lia.verdict, SmtVerdict::Unsat);
		ASSERT_TRUE(r_lia.proof.has_value());

		ProofCache writer;
		writer.Store(q_bv, r_bv);
		writer.Store(q_lia, r_lia);
		ASSERT_EQ(writer.Size(), 2u);
		ASSERT_TRUE(writer.SaveToFile(cache_file.string()));

		ProofCache reader;
		ASSERT_TRUE(reader.LoadFromFile(cache_file.string()));
		const auto hit_bv = reader.Lookup(q_bv, r_bv.vc_hash, r_bv.solver_version);
		ASSERT_TRUE(hit_bv.has_value());
		EXPECT_TRUE(hit_bv->cache_hit);
		EXPECT_TRUE(hit_bv->proof_verified);
		EXPECT_TRUE(hit_bv->rup_proof.has_value());

		const auto hit_lia = reader.Lookup(q_lia, r_lia.vc_hash, r_lia.solver_version);
		ASSERT_TRUE(hit_lia.has_value());
		EXPECT_TRUE(hit_lia->cache_hit);
		EXPECT_TRUE(hit_lia->proof_verified);
		EXPECT_TRUE(hit_lia->proof.has_value());

		// 2. Trying to store a valid proof from `q_bv` under an unrelated SAT query `q_false`
		//    MUST be rejected because ProofCache v4 replays `VerifySmtProofAgainstQuery`!
		SmtQuery q_false;
		const SmtVarId z = q_false.AddBvVar("z", 16);
		q_false.SetGoal(q_false.Binary(SmtExprKind::Eq, q_false.Var(z), q_false.BvConst(16, 1)));
		SmtResult transplanted = r_bv;
		transplanted.vc_hash   = CanonicalizeSmtQuery(q_false).hash;
		ProofCache bad_cache;
		bad_cache.Store(q_false, transplanted);
		EXPECT_EQ(bad_cache.Size(), 0u);
		EXPECT_FALSE(bad_cache.Lookup(q_false, transplanted.vc_hash, transplanted.solver_version).has_value());
	}

	TEST(RheniumProofCache, PersistentDiskFunctionCacheHitsInvalidatesAndFailsClosedOnTamper)
	{
		TempDirectory  temp;
		const fs::path cache_dir = temp.Path() / "fn_cache";

		auto build_mod = [](const std::string& src) -> VerificationModule
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			EXPECT_FALSE(HasErrors(built.diagnostics));
			return std::move(built.module);
		};

		const std::string src_v1 = R"rhn(
module disk_cache_demo;

u32 helper(u32 x)
requires x <= 100
ensures result <= 101
{
    return x + 1;
}

pub u32 compute(u32 a)
requires a <= 100
ensures result <= 202
{
    return helper(a) + helper(a);
}
)rhn";

		const VerificationModule mod1 = build_mod(src_v1);
		ProofOptions             opts;
		opts.function_cache_dir = cache_dir.string();
		opts.target_triple      = "x86_64-unknown-linux-gnu";
		opts.strict_kernel      = true;

		// 1. Cold run: 0 cache hits, persists verified `.rhfn` entries on disk.
		const VerificationProofResult cold = ProveVerificationIR(mod1, opts);
		ASSERT_TRUE(cold.complete);
		ASSERT_TRUE(cold.kernel_result.ok);
		EXPECT_EQ(cold.statistics.functions_cached, 0u);
		const std::vector<std::uint8_t> cold_cert_bytes =
			SerializeProofCertificate(cold.certificate);
		ASSERT_FALSE(cold_cert_bytes.empty());

		// 2. Warm run: 2/2 cache hits AND bit-identical verified `.rhcert` bytes!
		const VerificationProofResult warm = ProveVerificationIR(mod1, opts);
		ASSERT_TRUE(warm.complete);
		ASSERT_TRUE(warm.kernel_result.ok);
		EXPECT_EQ(warm.statistics.functions_cached, 2u);
		EXPECT_EQ(SerializeProofCertificate(warm.certificate), cold_cert_bytes);

		// 3. Key invalidation: changing target_triple or strict_kernel MUST miss.
		{
			ProofOptions arm_opts  = opts;
			arm_opts.target_triple = "aarch64-unknown-linux-gnu";
			const VerificationProofResult arm_res = ProveVerificationIR(mod1, arm_opts);
			ASSERT_TRUE(arm_res.complete);
			EXPECT_EQ(arm_res.statistics.functions_cached, 0u);
		}
		{
			ProofOptions non_strict  = opts;
			non_strict.strict_kernel = false;
			const VerificationProofResult ns_res = ProveVerificationIR(mod1, non_strict);
			ASSERT_TRUE(ns_res.complete);
			EXPECT_EQ(ns_res.statistics.functions_cached, 0u);
		}

		// 4. Editing `compute` body invalidates ONLY `compute`; `helper` stays a warm hit!
		const std::string src_v2 = R"rhn(
module disk_cache_demo;

u32 helper(u32 x)
requires x <= 100
ensures result <= 101
{
    return x + 1;
}

pub u32 compute(u32 a)
requires a <= 100
ensures result <= 203
{
    return helper(a) + helper(a) + 1;
}
)rhn";
		const VerificationModule mod2 = build_mod(src_v2);
		const VerificationProofResult partial = ProveVerificationIR(mod2, opts);
		ASSERT_TRUE(partial.complete);
		ASSERT_TRUE(partial.kernel_result.ok);
		EXPECT_EQ(partial.statistics.functions_cached, 1u);

		// 5. Tampering with a `.rhfn` file on disk (even corrupting bytes inside payload)
		//    MUST fail closed (reject tampered entry, re-prove cleanly from scratch!).
		std::size_t tampered_count = 0;
		for (const auto& entry: fs::recursive_directory_iterator(cache_dir))
		{
			if (!entry.is_regular_file() || entry.path().extension() != ".rhfn")
				continue;
			std::ifstream in(entry.path(), std::ios::binary);
			std::string   bytes((std::istreambuf_iterator<char>(in)), {});
			ASSERT_GT(bytes.size(), 80u);
			bytes[bytes.size() - 5] ^= static_cast<char>(0xFF);
			std::ofstream out(entry.path(), std::ios::binary | std::ios::trunc);
			out.write(bytes.data(), static_cast<std::streamsize>(bytes.size()));
			++tampered_count;
		}
		ASSERT_GE(tampered_count, 2u);

		const VerificationProofResult after_tamper = ProveVerificationIR(mod1, opts);
		ASSERT_TRUE(after_tamper.complete);
		ASSERT_TRUE(after_tamper.kernel_result.ok);
		EXPECT_EQ(after_tamper.statistics.functions_cached, 0u);
		EXPECT_EQ(SerializeProofCertificate(after_tamper.certificate), cold_cert_bytes);

		// 6. Subtle tamper with valid outer payload SHA-256 and valid span header (empty
		//    obligations injected for a function that has obligations): passes `.rhfn` parsing
		//    and reaches live `VerifyProofCertificate`, which catches the missing obligations,
		//    unlinks the bad entry, and recovers cleanly by re-proving from scratch!
		for (const auto& entry: fs::recursive_directory_iterator(cache_dir))
		{
			if (!entry.is_regular_file() || entry.path().extension() != ".rhfn")
				continue;
			std::ifstream in(entry.path(), std::ios::binary);
			std::vector<std::uint8_t> bytes(
				(std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>()
			);
			ASSERT_GE(bytes.size(), 96u);
			std::array<std::uint8_t, 32> stored_key{};
			std::memcpy(stored_key.data(), bytes.data() + 8u, 32u);
			ProofCertificate empty_cert;
			empty_cert.format_version = kProofCertificateVersion;
			empty_cert.ir_hash        = stored_key;
			empty_cert.module_name    = "disk_cache_demo";
			const auto empty_cert_bytes = SerializeProofCertificate(empty_cert);

			// Preserve the valid 20-byte fn_span header (`begin_off, end_off, begin_line`),
			// then inject `outcome_count = 0` and an empty serialized `ProofCertificate`.
			std::vector<std::uint8_t> forged_payload(
				bytes.begin() + 72, bytes.begin() + 92
			);
			auto push_u32 = [&](std::uint32_t v)
			{
				for (unsigned s = 0; s < 32u; s += 8u)
					forged_payload.push_back(static_cast<std::uint8_t>((v >> s) & 0xffu));
			};
			push_u32(0u);
			push_u32(static_cast<std::uint32_t>(empty_cert_bytes.size()));
			forged_payload.insert(
				forged_payload.end(), empty_cert_bytes.begin(), empty_cert_bytes.end()
			);
			const auto forged_sha = Sha256(forged_payload.data(), forged_payload.size());
			std::vector<std::uint8_t> forged_file(bytes.begin(), bytes.begin() + 40u);
			forged_file.insert(forged_file.end(), forged_sha.begin(), forged_sha.end());
			forged_file.insert(forged_file.end(), forged_payload.begin(), forged_payload.end());
			std::ofstream out(entry.path(), std::ios::binary | std::ios::trunc);
			out.write(
				reinterpret_cast<const char*>(forged_file.data()),
				static_cast<std::streamsize>(forged_file.size())
			);
		}
		const VerificationProofResult after_forged = ProveVerificationIR(mod1, opts);
		ASSERT_TRUE(after_forged.complete);
		ASSERT_TRUE(after_forged.kernel_result.ok);
		EXPECT_EQ(after_forged.statistics.functions_cached, 0u);
		EXPECT_EQ(SerializeProofCertificate(after_forged.certificate), cold_cert_bytes);

		// 7. Forged `.rhfn` containing a `DomainStep` witness with valid outer SHA-256
		//    MUST be rejected even when `strict_kernel == false` (disk cache only saves & loads
		//    100% elementary witnesses!).
		{
			TempDirectory  b1_temp;
			const fs::path b1_dir = b1_temp.Path() / "b1_cache";
			ProofOptions   ns_opts;
			ns_opts.function_cache_dir = b1_dir.string();
			ns_opts.target_triple      = "x86_64-unknown-linux-gnu";
			ns_opts.strict_kernel      = false;

			// 7a. Functions with non-strict `DomainStep` witnesses are NOT persisted to `.rhfn`.
			const VerificationProofResult non_elem = ProveVerificationIR(mod1, ns_opts);
			ASSERT_TRUE(non_elem.complete);
			EXPECT_GT(non_elem.kernel_result.domain_step_present, 0u);
			EXPECT_FALSE(fs::exists(b1_dir));

			// 7b. A function with elementary witnesses under `strict_kernel == false` IS persisted,
			//     and if its `.rhfn` is subsequently forged to contain a `DomainStep` witness
			//     (with valid outer SHA-256), `LoadDiskFunctionProof` MUST reject it even with
			//     `strict_kernel == false`!
			const VerificationModule mod_elem = build_mod(R"rhn(
module b1_elem_demo;
pub u32 add1(u32 x)
requires x <= 100
{
    return x + 1;
}
)rhn");
			const VerificationProofResult seed = ProveVerificationIR(mod_elem, ns_opts);
			ASSERT_TRUE(seed.complete);
			ASSERT_TRUE(seed.kernel_result.ok);
			ASSERT_EQ(seed.kernel_result.domain_step_present, 0u);
			ASSERT_TRUE(fs::exists(b1_dir));

			std::size_t poisoned = 0;
			for (const auto& entry: fs::recursive_directory_iterator(b1_dir))
			{
				if (!entry.is_regular_file() || entry.path().extension() != ".rhfn")
					continue;
				std::ifstream in(entry.path(), std::ios::binary);
				std::vector<std::uint8_t> bytes(
					(std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>()
				);
				// Header: 8-byte magic + 32-byte key + 32-byte payload sha256 = 72 bytes.
				// Payload: u64 begin + u64 end + u32 line + u32 outcome_count
				//          + outcome_count * 2 bytes + u32 cert_len + cert bytes.
				const std::size_t hdr_len = 72u;
				ASSERT_GE(bytes.size(), hdr_len + 28u);
				auto read_u32 = [&](std::size_t off) -> std::uint32_t
				{
					return static_cast<std::uint32_t>(bytes[off])
					     | (static_cast<std::uint32_t>(bytes[off + 1u]) << 8u)
					     | (static_cast<std::uint32_t>(bytes[off + 2u]) << 16u)
					     | (static_cast<std::uint32_t>(bytes[off + 3u]) << 24u);
				};
				const std::uint32_t outcome_count = read_u32(hdr_len + 20u);
				const std::size_t   cert_len_off =
					hdr_len + 24u + static_cast<std::size_t>(outcome_count) * 2u;
				ASSERT_GE(bytes.size(), cert_len_off + 4u);
				const std::uint32_t cert_len = read_u32(cert_len_off);
				ASSERT_EQ(cert_len_off + 4u + cert_len, bytes.size());
				std::string err;
				auto cert_opt = DeserializeProofCertificate(
					bytes.data() + cert_len_off + 4u, cert_len, err
				);
				ASSERT_TRUE(cert_opt.has_value()) << err;
				ASSERT_FALSE(cert_opt->obligations.empty());
				for (auto& ob: cert_opt->obligations)
				{
					ob.witness           = ProofWitness{};
					ob.witness.kind      = ProofWitnessKind::DomainStep;
					ob.witness.rule_name = "forged_domain_step";
				}
				const auto forged_cert = SerializeProofCertificate(*cert_opt);
				std::vector<std::uint8_t> forged_payload(
					bytes.begin() + static_cast<std::ptrdiff_t>(hdr_len),
					bytes.begin() + static_cast<std::ptrdiff_t>(cert_len_off)
				);
				for (unsigned s = 0; s < 32u; s += 8u)
					forged_payload.push_back(
						static_cast<std::uint8_t>((forged_cert.size() >> s) & 0xffu)
					);
				forged_payload.insert(
					forged_payload.end(), forged_cert.begin(), forged_cert.end()
				);
				const auto sha = Sha256(forged_payload.data(), forged_payload.size());
				std::vector<std::uint8_t> out_file(bytes.begin(), bytes.begin() + 40u);
				out_file.insert(out_file.end(), sha.begin(), sha.end());
				out_file.insert(out_file.end(), forged_payload.begin(), forged_payload.end());
				std::ofstream out(entry.path(), std::ios::binary | std::ios::trunc);
				out.write(
					reinterpret_cast<const char*>(out_file.data()),
					static_cast<std::streamsize>(out_file.size())
				);
				++poisoned;
			}
			ASSERT_EQ(poisoned, 1u);

			const VerificationProofResult after_ds = ProveVerificationIR(mod_elem, ns_opts);
			ASSERT_TRUE(after_ds.complete);
			ASSERT_TRUE(after_ds.kernel_result.ok);
			EXPECT_EQ(after_ds.statistics.functions_cached, 0u);
			EXPECT_EQ(after_ds.kernel_result.domain_step_present, 0u);
		}

		// 8. Changing a callee's short-circuit `requires` (`||` -> `&&`)
		//    MUST invalidate the caller's `.rhfn` cache key so an unsound caller is never
		//    accepted from cache!
		{
			TempDirectory  sc_temp;
			const fs::path sc_dir = sc_temp.Path() / "sc_cache";
			ProofOptions   sc_opts;
			sc_opts.function_cache_dir = sc_dir.string();
			sc_opts.target_triple      = "x86_64-unknown-linux-gnu";
			sc_opts.strict_kernel      = true;

			const VerificationModule m_or = build_mod(R"rhn(
module sc_invalidation;
u32 gate(u32 x, u32 y)
requires x < 10 || y < 10
{
    return 1;
}
pub u32 caller(u32 a)
requires a < 10
{
    return gate(a, 100);
}
)rhn");
			const VerificationProofResult r_or = ProveVerificationIR(m_or, sc_opts);
			ASSERT_TRUE(r_or.complete);
			ASSERT_TRUE(r_or.kernel_result.ok);

			const VerificationModule m_and = build_mod(R"rhn(
module sc_invalidation;
u32 gate(u32 x, u32 y)
requires x < 10 && y < 10
{
    return 1;
}
pub u32 caller(u32 a)
requires a < 10
{
    return gate(a, 100);
}
)rhn");
			const VerificationProofResult r_and = ProveVerificationIR(m_and, sc_opts);
			EXPECT_FALSE(r_and.complete);
			EXPECT_EQ(r_and.statistics.functions_cached, 0u);
		}

		// 9. Nested struct fields of identical type
		//    MUST NOT collide even when the differing branch (`.l` vs `.r`) sits ABOVE 66
		//    identical `.f` descendants (forcing leaf-to-root parent walking past 64 levels!).
		{
			FunctionProofCache mem_cache;
			TempDirectory      nf_temp;
			const fs::path     nf_dir = nf_temp.Path() / "nf_cache";
			ProofOptions       nf_opts;
			nf_opts.function_cache     = &mem_cache;
			nf_opts.function_cache_dir = nf_dir.string();
			nf_opts.target_triple      = "x86_64-unknown-linux-gnu";
			nf_opts.strict_kernel      = false;

			auto make_deep_nested = [](const char* branch) -> std::string
			{
				std::string s = "module nested_field_hash;\nstruct W0 { u32 v; }\n";
				for (int i = 1; i <= 66; ++i)
					s += "struct W" + std::to_string(i) + " { W" + std::to_string(i - 1)
					   + " f; }\n";
				s += "struct Root { W66 l; W66 r; }\n";
				std::string suffix;
				for (int i = 0; i < 66; ++i)
					suffix += ".f";
				suffix += ".v";
				const std::string left_path = "b.l" + suffix;
				const std::string gate_path = std::string("b.") + branch + suffix;
				s += "u32 gate(Root b)\nrequires " + gate_path + " < 10\nensures result == 1\n"
				     "{ return 1; }\n";
				s += "u32 caller(Root b)\nrequires " + left_path + " < 10\n"
				     "{ return gate(b); }\n";
				return s;
			};

			const VerificationModule m_left = build_mod(make_deep_nested("l"));
			ASSERT_TRUE(ProveVerificationIR(m_left, nf_opts).complete);

			const VerificationModule m_right = build_mod(make_deep_nested("r"));
			const VerificationProofResult r_right = ProveVerificationIR(m_right, nf_opts);
			EXPECT_FALSE(r_right.complete);
		}

		// 10. Editing a multi-block short-circuit `forall` predicate
		//     in a callee's `requires` MUST invalidate callers in the in-memory cache (confirming
		//     warm hit before edit and failure after edit), and editing a strict multi-block
		//     `requires` MUST invalidate persisted `.rhfn` entries on disk (confirming `.rhfn`
		//     presence & warm hit before edit!).
		{
			FunctionProofCache mem_cache;
			ProofOptions       fa_mem_opts;
			fa_mem_opts.function_cache = &mem_cache;
			fa_mem_opts.strict_kernel  = false;

			const VerificationModule m_fa1 = build_mod(R"rhn(
module forall_subblock_hash;
u32 gate(const u8[] x)
requires forall (usize i in 0 .. x.len) (x[i] == 1 || x[i] == 2)
ensures result == 1
{ return 1; }
u32 caller(const u8[] x)
requires x.len == 0 || forall (usize i in 0 .. x.len) (x[i] == 1 || x[i] == 2)
{ return gate(x); }
)rhn");
			ASSERT_TRUE(ProveVerificationIR(m_fa1, fa_mem_opts).complete);
			const VerificationProofResult fa1_warm = ProveVerificationIR(m_fa1, fa_mem_opts);
			ASSERT_TRUE(fa1_warm.complete);
			EXPECT_EQ(fa1_warm.statistics.functions_cached, 2u);

			const VerificationModule m_fa2 = build_mod(R"rhn(
module forall_subblock_hash;
u32 gate(const u8[] x)
requires forall (usize i in 0 .. x.len) (x[i] == 1 && x[i] == 2)
ensures result == 1
{ return 1; }
u32 caller(const u8[] x)
requires x.len == 0 || forall (usize i in 0 .. x.len) (x[i] == 1 || x[i] == 2)
{ return gate(x); }
)rhn");
			EXPECT_FALSE(ProveVerificationIR(m_fa2, fa_mem_opts).complete);

			// Independent disk-cache warm-hit-then-invalidate check (verifies `.rhfn` files
			// actually exist and hit before editing the callee's multi-block contract).
			TempDirectory  fa_temp;
			const fs::path fa_dir = fa_temp.Path() / "fa_disk_cache";
			ProofOptions   fa_disk_opts;
			fa_disk_opts.function_cache_dir = fa_dir.string();
			fa_disk_opts.target_triple      = "x86_64-unknown-linux-gnu";
			fa_disk_opts.strict_kernel      = true;

			const VerificationModule m_d1 = build_mod(R"rhn(
module disk_contract_inval;
u32 gate(u32 a, u32 b)
requires a < 10 || b < 10
ensures result == 1
{ return 1; }
pub u32 caller(u32 x)
requires x < 10
{ return gate(x, 50); }
)rhn");
			ASSERT_TRUE(ProveVerificationIR(m_d1, fa_disk_opts).complete);
			std::size_t rhfn_count = 0;
			for (const auto& entry: fs::recursive_directory_iterator(fa_dir))
				if (entry.is_regular_file() && entry.path().extension() == ".rhfn")
					++rhfn_count;
			ASSERT_GE(rhfn_count, 2u);
			const VerificationProofResult d1_warm = ProveVerificationIR(m_d1, fa_disk_opts);
			ASSERT_TRUE(d1_warm.complete);
			EXPECT_EQ(d1_warm.statistics.functions_cached, 2u);

			const VerificationModule m_d2 = build_mod(R"rhn(
module disk_contract_inval;
u32 gate(u32 a, u32 b)
requires a < 10 && b < 10
ensures result == 1
{ return 1; }
pub u32 caller(u32 x)
requires x < 10
{ return gate(x, 50); }
)rhn");
			const VerificationProofResult d2_res = ProveVerificationIR(m_d2, fa_disk_opts);
			EXPECT_FALSE(d2_res.complete);
			EXPECT_EQ(d2_res.statistics.functions_cached, 0u);
		}
	}
}  // namespace
