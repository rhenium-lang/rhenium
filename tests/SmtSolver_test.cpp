#include "SmtSolver.h"

#include <gtest/gtest.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cstdio>
#include <filesystem>
#include <fstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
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
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 's', 'm', 't', '-',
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

	std::unordered_map<std::string, std::string> ModelMap(const SmtResult& r)
	{
		std::unordered_map<std::string, std::string> m;
		for (const auto& entry: r.model)
			m.emplace(entry.name, entry.value);
		return m;
	}

	TEST(RheniumSmtSolver, ProvesMultiVariableLinearAndIntegerBranchAndBoundTheorems)
	{
		auto backend = CreateBuiltinSmtBackend();

		// 3-variable linear combination: a + b <= 10, b + c <= 10, a + c <= 10 => a + b + c <= 15.
		{
			SmtQuery q;
			const SmtVarId a = q.AddVar("a", 32, false);
			const SmtVarId b = q.AddVar("b", 32, false);
			const SmtVarId c = q.AddVar("c", 32, false);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.IntConst(10)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(b), q.Var(c)), q.IntConst(10)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(c)), q.IntConst(10)));
			const SmtExprId sum = q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.Var(c));
			q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(15)));

			const SmtResult res = backend->Check(q, 50000);
			EXPECT_EQ(res.verdict, SmtVerdict::Unsat);
		}

		// Integer rounding via Branch-and-Bound:
		// a + b <= 9, b + c <= 9, a + c <= 9 => 2*(a+b+c) <= 27 => integer a + b + c <= 13!
		{
			SmtQuery q;
			const SmtVarId a = q.AddVar("a", 32, false);
			const SmtVarId b = q.AddVar("b", 32, false);
			const SmtVarId c = q.AddVar("c", 32, false);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.IntConst(9)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(b), q.Var(c)), q.IntConst(9)));
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(c)), q.IntConst(9)));
			const SmtExprId sum = q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Add, q.Var(a), q.Var(b)), q.Var(c));
			q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(13)));

			const SmtResult res = backend->Check(q, 50000);
			EXPECT_EQ(res.verdict, SmtVerdict::Unsat);

			// Tightness check: a + b + c <= 12 MUST be Sat with a concrete verified counterexample!
			q.SetGoal(q.Binary(SmtExprKind::Le, sum, q.IntConst(12)));
			const SmtResult sat_res = backend->Check(q, 50000);
			EXPECT_EQ(sat_res.verdict, SmtVerdict::Sat);
			ASSERT_EQ(sat_res.model.size(), 3u);
		}

		// Weighted coefficients: 2*x + y <= 100 && x >= 30 => y <= 40.
		{
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 32, false);
			const SmtVarId y = q.AddVar("y", 32, false);
			q.AddPremise(q.Binary(
				SmtExprKind::Le,
				q.Binary(SmtExprKind::Add, q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)), q.Var(y)),
				q.IntConst(100)
			));
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(30)));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(y), q.IntConst(40)));
			EXPECT_EQ(backend->Check(q, 50000).verdict, SmtVerdict::Unsat);
		}
	}

	TEST(RheniumSmtSolver, ProvesDisjunctionsConstantDivModAndSmallDomainBitwise)
	{
		auto backend = CreateBuiltinSmtBackend();

		// Disjunctive case split: (x == 1 || x == 2) && (y == 3 || y == 4) => x + y <= 6.
		{
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 32, false);
			const SmtVarId y = q.AddVar("y", 32, false);
			q.AddPremise(q.Binary(
				SmtExprKind::Or,
				q.Binary(SmtExprKind::Eq, q.Var(x), q.IntConst(1)),
				q.Binary(SmtExprKind::Eq, q.Var(x), q.IntConst(2))
			));
			q.AddPremise(q.Binary(
				SmtExprKind::Or,
				q.Binary(SmtExprKind::Eq, q.Var(y), q.IntConst(3)),
				q.Binary(SmtExprKind::Eq, q.Var(y), q.IntConst(4))
			));
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(x), q.Var(y)), q.IntConst(6)));
			EXPECT_EQ(backend->Check(q, 50000).verdict, SmtVerdict::Unsat);
		}

		// Constant div/mod identity: (x / 4) * 4 + (x % 4) == x for unsigned x <= 1000.
		{
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 32, false);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(1000)));
			const SmtExprId q4 = q.Binary(SmtExprKind::Div, q.Var(x), q.IntConst(4));
			const SmtExprId r4 = q.Binary(SmtExprKind::Mod, q.Var(x), q.IntConst(4));
			const SmtExprId recon = q.Binary(
				SmtExprKind::Add,
				q.Binary(SmtExprKind::Mul, q4, q.IntConst(4)),
				r4
			);
			q.SetGoal(q.Binary(SmtExprKind::Eq, recon, q.Var(x)));
			EXPECT_EQ(backend->Check(q, 50000).verdict, SmtVerdict::Unsat);
		}

		// Small-domain bitwise: for u4 x, y: (x & y) <= x is Unsat; (x | y) <= x is Sat.
		{
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 4, false);
			const SmtVarId y = q.AddVar("y", 4, false);
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::BitAnd, q.Var(x), q.Var(y)), q.Var(x)));
			EXPECT_EQ(backend->Check(q, 50000).verdict, SmtVerdict::Unsat);

			q.SetGoal(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::BitOr, q.Var(x), q.Var(y)), q.Var(x)));
			const SmtResult sat = backend->Check(q, 50000);
			EXPECT_EQ(sat.verdict, SmtVerdict::Sat);
		}
	}

	TEST(RheniumSmtSolver, ProducesVerifiedConcreteCounterexamplesAt64BitAndSignedExtremes)
	{
		auto backend = CreateBuiltinSmtBackend();

		// Unchecked index: input.len >= 0, index >= 0; goal: index < input.len => Sat (0, 0).
		{
			SmtQuery q;
			const SmtVarId len = q.AddVar("input.len", 64, false);
			const SmtVarId idx = q.AddVar("index", 64, false);
			q.SetGoal(q.Binary(SmtExprKind::Lt, q.Var(idx), q.Var(len)));
			const SmtResult res = backend->Check(q, 50000);
			ASSERT_EQ(res.verdict, SmtVerdict::Sat);
			const auto m = ModelMap(res);
			EXPECT_EQ(m.at("input.len"), "0");
			EXPECT_EQ(m.at("index"), "0");
		}

		// Signed i8 division MIN / -1: b != 0; goal: !(a == -128 && b == -1) => Sat (-128, -1).
		{
			SmtQuery q;
			const SmtVarId a = q.AddVar("a", 8, true);
			const SmtVarId b = q.AddVar("b", 8, true);
			q.AddPremise(q.Binary(SmtExprKind::Ne, q.Var(b), q.IntConst(0)));
			q.SetGoal(q.Unary(
				SmtExprKind::Not,
				q.Binary(
					SmtExprKind::And,
					q.Binary(SmtExprKind::Eq, q.Var(a), q.IntConst(-128)),
					q.Binary(SmtExprKind::Eq, q.Var(b), q.IntConst(-1))
				)
			));
			const SmtResult res = backend->Check(q, 50000);
			ASSERT_EQ(res.verdict, SmtVerdict::Sat);
			const auto m = ModelMap(res);
			EXPECT_EQ(m.at("a"), "-128");
			EXPECT_EQ(m.at("b"), "-1");
		}

		// rlimit == 0 must fail closed as Unknown (never Unsat).
		{
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 32, false);
			q.SetGoal(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(0)));
			EXPECT_EQ(backend->Check(q, 0).verdict, SmtVerdict::Unknown);
		}
	}

	TEST(RheniumSmtSolver, CanonicalizesQueriesAlphaEquivalentlyAndOrderIndependently)
	{
		SmtQuery q1;
		const SmtVarId a1 = q1.AddVar("alpha", 32, false);
		const SmtVarId b1 = q1.AddVar("beta", 32, false);
		q1.AddPremise(q1.Binary(SmtExprKind::Le, q1.Var(a1), q1.IntConst(10)));
		q1.AddPremise(q1.Binary(SmtExprKind::Le, q1.Var(b1), q1.IntConst(20)));
		q1.SetGoal(q1.Binary(SmtExprKind::Le, q1.Binary(SmtExprKind::Add, q1.Var(a1), q1.Var(b1)), q1.IntConst(30)));

		SmtQuery q2;
		// Different variable names, reversed declaration order, reversed premise order!
		const SmtVarId b2 = q2.AddVar("y_name", 32, false);
		const SmtVarId a2 = q2.AddVar("x_name", 32, false);
		q2.AddPremise(q2.Binary(SmtExprKind::Le, q2.Var(b2), q2.IntConst(20)));
		q2.AddPremise(q2.Binary(SmtExprKind::Le, q2.Var(a2), q2.IntConst(10)));
		q2.SetGoal(q2.Binary(SmtExprKind::Le, q2.Binary(SmtExprKind::Add, q2.Var(a2), q2.Var(b2)), q2.IntConst(30)));

		const CanonicalSmtVC c1 = CanonicalizeSmtQuery(q1, 10000);
		const CanonicalSmtVC c2 = CanonicalizeSmtQuery(q2, 10000);
		EXPECT_EQ(c1.hash, c2.hash);
		EXPECT_EQ(c1.smtlib2, c2.smtlib2);
		EXPECT_NE(c1.smtlib2.find("(set-option :rlimit 10000)"), std::string::npos);

		// Different bit width must change the hash.
		SmtQuery q3;
		const SmtVarId a3 = q3.AddVar("alpha", 64, false);
		const SmtVarId b3 = q3.AddVar("beta", 32, false);
		q3.AddPremise(q3.Binary(SmtExprKind::Le, q3.Var(a3), q3.IntConst(10)));
		q3.AddPremise(q3.Binary(SmtExprKind::Le, q3.Var(b3), q3.IntConst(20)));
		q3.SetGoal(q3.Binary(SmtExprKind::Le, q3.Binary(SmtExprKind::Add, q3.Var(a3), q3.Var(b3)), q3.IntConst(30)));
		EXPECT_NE(CanonicalizeSmtQuery(q3).hash, c1.hash);
	}

	TEST(RheniumSmtSolver, ExternalSmtLibBackendSpeaksSmtLib2AndFailsClosed)
	{
		TempDirectory temp;
		const fs::path unsat_script = temp.Path() / "fake_unsat.sh";
		const fs::path sat_script   = temp.Path() / "fake_sat.sh";
		const fs::path crash_script = temp.Path() / "fake_crash.sh";
		const fs::path captured     = temp.Path() / "captured.smt2";

		{
			std::ofstream f(unsat_script);
			f << "#!/bin/sh\ncat > \"" << captured.string() << "\"\necho unsat\n";
		}
		{
			std::ofstream f(sat_script);
			f << "#!/bin/sh\ncat > /dev/null\n"
			  << "echo sat\n"
			  << "echo '(model (define-fun v0 () Int 7) (define-fun v1 () Int 3))'\n";
		}
		{
			std::ofstream f(crash_script);
			f << "#!/bin/sh\ncat > /dev/null\nexit 1\n";
		}
		chmod(unsat_script.c_str(), 0755);
		chmod(sat_script.c_str(), 0755);
		chmod(crash_script.c_str(), 0755);

		SmtQuery q;
		const SmtVarId idx = q.AddVar("index", 32, false);
		const SmtVarId len = q.AddVar("buf.len", 32, false);
		q.SetGoal(q.Binary(SmtExprKind::Lt, q.Var(idx), q.Var(len)));

		{
			auto ext = CreateExternalSmtLibBackend(unsat_script.string());
			const SmtResult r = ext->Check(q, 12345);
			EXPECT_EQ(r.verdict, SmtVerdict::Unsat);
			std::ifstream in(captured);
			std::string   sent((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
			EXPECT_NE(sent.find("(set-option :rlimit 12345)"), std::string::npos);
			EXPECT_NE(sent.find("(check-sat)"), std::string::npos);
		}
		{
			auto ext = CreateExternalSmtLibBackend(sat_script.string());
			const SmtResult r = ext->Check(q, 12345);
			ASSERT_EQ(r.verdict, SmtVerdict::Sat);
			const auto m = ModelMap(r);
			EXPECT_EQ(m.at("index"), "7");
			EXPECT_EQ(m.at("buf.len"), "3");
		}
		{
			auto ext = CreateExternalSmtLibBackend(crash_script.string());
			EXPECT_EQ(ext->Check(q, 12345).verdict, SmtVerdict::Unknown);
		}
		// Post-UNSAT non-zero exit (e.g. solver errors on trailing `(get-model)` after `unsat`)
		// must still be accepted as Unsat while keeping crash/empty output as Unknown.
		{
			const fs::path unsat_nonzero_script = temp.Path() / "fake_unsat_nonzero.sh";
			{
				std::ofstream f(unsat_nonzero_script);
				f << "#!/bin/sh\ncat > /dev/null\necho unsat\necho '(error \"no model\")'\nexit 1\n";
			}
			chmod(unsat_nonzero_script.c_str(), 0755);
			auto ext = CreateExternalSmtLibBackend(unsat_nonzero_script.string());
			EXPECT_EQ(ext->Check(q, 12345).verdict, SmtVerdict::Unsat);
		}
		// Large SMT-LIB2 script (>128 KiB, exceeding Linux 64 KiB pipe buffer) with a child
		// that writes output while reading stdin must not deadlock under bidirectional poll().
		{
			const fs::path large_io_script = temp.Path() / "fake_large_io.sh";
			{
				std::ofstream f(large_io_script);
				f << "#!/bin/sh\n"
				  << "echo unsat\n"
				  << "dd if=/dev/zero bs=4096 count=20 2>/dev/null | tr '\\0' ' '\n"
				  << "cat > /dev/null\n";
			}
			chmod(large_io_script.c_str(), 0755);
			SmtQuery big_q;
			SmtExprId sum = big_q.IntConst(0);
			for (int i = 0; i < 400; ++i)
			{
				const SmtVarId v = big_q.AddVar("big_var_name_padding_" + std::to_string(i), 32, false);
				big_q.AddPremise(big_q.Binary(SmtExprKind::Le, big_q.Var(v), big_q.IntConst(10)));
				sum = big_q.Binary(SmtExprKind::Add, sum, big_q.Var(v));
			}
			big_q.SetGoal(big_q.Binary(SmtExprKind::Ge, sum, big_q.IntConst(0)));
			auto ext = CreateExternalSmtLibBackend(large_io_script.string());
			EXPECT_EQ(ext->Check(big_q, 12345).verdict, SmtVerdict::Unsat);
		}
		{
			auto none = CreateSmtBackend(SmtOptions{"none", 1000});
			EXPECT_EQ(none, nullptr);
		}
	}

	TEST(RheniumSmtSolver, AuditRemediationWideIntSignedDivAndBvFailClosedRegressions)
	{
		// 1. Wide u128 variables are never unsoundly clamped to `<= 2^126 - 1`:
		//    claiming `x <= 2^126 - 1` for an unconstrained u128 must NOT prove Unsat!
		{
			auto solver = CreateBuiltinSmtBackend();
			SmtQuery q;
			const SmtVarId x = q.AddVar("x", 128, false);
			const SmtInt128 big = (static_cast<SmtInt128>(1) << 126) - 1;
			q.SetGoal(q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(big)));
			const SmtResult r = solver->Check(q, 20000);
			EXPECT_NE(r.verdict, SmtVerdict::Unsat);
		}

		// 2. External SMT-LIB2 emits truncating `rhn_tdiv`/`rhn_tmod` (not Euclidean `div`/`mod`),
		//    fails closed (`Unknown`) on `uses_bv` queries, and reflects extra args in `Version()`.
		{
			const fs::path tmp_dir =
				fs::temp_directory_path() / ("rhenium_smt_audit_" + std::to_string(::getpid()));
			fs::create_directories(tmp_dir);
			const fs::path script   = tmp_dir / "cap.sh";
			const fs::path captured = tmp_dir / "q.smt2";
			{
				std::ofstream f(script);
				f << "#!/bin/sh\ncat > \"" << captured.string() << "\"\necho unsat\n";
			}
			chmod(script.c_str(), 0755);

			auto ext_a = CreateExternalSmtLibBackend(script.string(), {"-a"});
			auto ext_b = CreateExternalSmtLibBackend(script.string(), {"-b"});
			EXPECT_NE(ext_a->Version(), ext_b->Version());

			// Truncating div and mod queries must emit `rhn_tdiv` / `rhn_tmod` (never `tn_*`).
			SmtQuery div_q;
			const SmtVarId a = div_q.AddVar("a", 32, true);
			div_q.AddPremise(div_q.Binary(SmtExprKind::Eq, div_q.Var(a), div_q.IntConst(-7)));
			div_q.SetGoal(div_q.Binary(
				SmtExprKind::Eq,
				div_q.Binary(SmtExprKind::Div, div_q.Var(a), div_q.IntConst(2)),
				div_q.IntConst(-3)
			));
			EXPECT_EQ(ext_a->Check(div_q, 10000).verdict, SmtVerdict::Unsat);
			{
				std::ifstream in(captured);
				std::string   smt((std::istreambuf_iterator<char>(in)), {});
				EXPECT_NE(smt.find("define-fun rhn_tdiv"), std::string::npos);
				EXPECT_NE(smt.find("(rhn_tdiv "), std::string::npos);
				EXPECT_EQ(smt.find("tn_tdiv"), std::string::npos);
				EXPECT_EQ(smt.find("tn_tmod"), std::string::npos);
			}

			SmtQuery mod_q;
			const SmtVarId m = mod_q.AddVar("m", 32, true);
			mod_q.AddPremise(mod_q.Binary(SmtExprKind::Eq, mod_q.Var(m), mod_q.IntConst(-7)));
			mod_q.SetGoal(mod_q.Binary(
				SmtExprKind::Eq,
				mod_q.Binary(SmtExprKind::Mod, mod_q.Var(m), mod_q.IntConst(2)),
				mod_q.IntConst(-1)
			));
			EXPECT_EQ(ext_a->Check(mod_q, 10000).verdict, SmtVerdict::Unsat);
			{
				std::ifstream in(captured);
				std::string   smt((std::istreambuf_iterator<char>(in)), {});
				EXPECT_NE(smt.find("define-fun rhn_tmod"), std::string::npos);
				EXPECT_NE(smt.find("(rhn_tmod "), std::string::npos);
				EXPECT_EQ(smt.find("tn_tdiv"), std::string::npos);
				EXPECT_EQ(smt.find("tn_tmod"), std::string::npos);
			}

			// Bitwise (`uses_bv`) query must fail closed (`Unknown`) on external LIA backend.
			SmtQuery bv_q;
			const SmtVarId b = bv_q.AddVar("b", 32, false);
			bv_q.SetGoal(bv_q.Binary(
				SmtExprKind::Le,
				bv_q.Binary(SmtExprKind::BitAnd, bv_q.Var(b), bv_q.IntConst(7)),
				bv_q.IntConst(7)
			));
			EXPECT_EQ(ext_a->Check(bv_q, 10000).verdict, SmtVerdict::Unknown);

			std::error_code ec;
			fs::remove_all(tmp_dir, ec);
		}
	}
}  // namespace
