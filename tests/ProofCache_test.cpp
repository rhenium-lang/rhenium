#include "ProofCache.h"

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
}  // namespace
