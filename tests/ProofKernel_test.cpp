#include "CompilerCLI.h"
#include "Parser.h"
#include "ProofKernel.h"
#include "Semantics.h"
#include "SmtSolver.h"
#include "VerificationIR.h"
#include "VerificationProver.h"

#include <gtest/gtest.h>
#include <unistd.h>

#include <algorithm>
#include <cmath>
#include <filesystem>
#include <fstream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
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
			std::vector<char> pattern{'/', 't', 'm', 'p', '/', 'r', 'h', 'e', 'n', 'i', 'u', 'm', '-', 'k', 'e', 'r', 'n',
			                          '-', 'X', 'X', 'X', 'X', 'X', 'X', '\0'};
			char*             created = mkdtemp(pattern.data());
			if (created == nullptr)
				throw std::runtime_error("mkdtemp failed");
			m_path = created;
		}
		~TempDirectory()
		{
			std::error_code ec;
			fs::remove_all(m_path, ec);
		}
		const fs::path& Path() const { return m_path; }

	private:
		fs::path m_path;
	};

	void WriteFile(const fs::path& path, const std::string& text)
	{
		std::ofstream out(path);
		out << text;
	}

	TEST(RheniumProofKernel, VerifiesValidFarkasTreesAndRejectsForgeries)
	{
		// 1. Valid Farkas leaf: (x - y <= -1) + (y - x <= 0) => 0 <= -1.
		{
			KernelFarkasCertificate cert;
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, 1}, {1, -1}}, -1});
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, -1}, {1, 1}}, 0});
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0, 1}, {1, 1}};
			cert.nodes.push_back(leaf);
			cert.root = 0;

			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// Forgery A: non-canceling variable coefficient (multiplier 2 on c0).
			KernelFarkasCertificate bad_cancel = cert;
			bad_cancel.nodes[0].farkas.multipliers = {{0, 2}, {1, 1}};
			EXPECT_FALSE(VerifyFarkasCertificate(bad_cancel, err));

			// Forgery B: non-negative RHS sum (c0 rhs = 0 => 0 <= 0, no contradiction).
			KernelFarkasCertificate bad_rhs = cert;
			bad_rhs.base_constraints[0].rhs = 0;
			EXPECT_FALSE(VerifyFarkasCertificate(bad_rhs, err));

			// Forgery C: non-positive multiplier (lambda = 0 or -1).
			KernelFarkasCertificate bad_sign = cert;
			bad_sign.nodes[0].farkas.multipliers = {{0, -1}, {1, -1}};
			EXPECT_FALSE(VerifyFarkasCertificate(bad_sign, err));

			// Forgery D: out-of-range constraint index.
			KernelFarkasCertificate bad_idx = cert;
			bad_idx.nodes[0].farkas.multipliers = {{99, 1}};
			EXPECT_FALSE(VerifyFarkasCertificate(bad_idx, err));
		}

		// 2. Valid Branch-and-Bound IntBoundSplit: 2*x <= 1 and -2*x <= -1 (impossible in integers).
		{
			KernelFarkasCertificate cert;
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, 2}}, 1});   // c0: 2x <= 1
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, -2}}, -1}); // c1: -2x <= -1

			// Left leaf (active c2: x <= 0): 1*c1 + 2*c2 => (-2x + 2x) <= -1 + 0 = -1.
			KernelProofNode left;
			left.kind               = KernelProofNode::Kind::FarkasLeaf;
			left.farkas.multipliers = {{1, 1}, {2, 2}};

			// Right leaf (active c2: -x <= -1): 1*c0 + 2*c2 => (2x - 2x) <= 1 - 2 = -1.
			KernelProofNode right;
			right.kind               = KernelProofNode::Kind::FarkasLeaf;
			right.farkas.multipliers = {{0, 1}, {2, 2}};

			KernelProofNode split;
			split.kind        = KernelProofNode::Kind::IntBoundSplit;
			split.split_var   = 0;
			split.split_floor = 0;
			split.left_child  = 0;
			split.right_child = 1;

			cert.nodes = {left, right, split};
			cert.root  = 2;

			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;
		}

		// 3. SmallDomainCheck accepts unsatisfiable box and rejects satisfiable box.
		{
			KernelFarkasCertificate cert;
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, 2}}, 1});
			cert.base_constraints.push_back(KernelLinearConstraint{{{0, -2}}, -1});
			KernelProofNode box;
			box.kind               = KernelProofNode::Kind::SmallDomainCheck;
			box.small_domain_boxes = {{0, KernelInterval{-4, 4}}};
			cert.nodes             = {box};
			cert.root              = 0;

			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(cert, err)) << err;

			// If c0 is relaxed to 2*x <= 2, x = 1 satisfies both constraints -> kernel must reject!
			cert.base_constraints[0].rhs = 2;
			EXPECT_FALSE(VerifyFarkasCertificate(cert, err));
		}
	}

	TEST(RheniumProofKernel, BuiltinSmtBackendEmitsKernelVerifiedFarkasProofTrees)
	{
		auto solver = CreateBuiltinSmtBackend();

		// 1. Multi-variable Simplex conflict: x + y <= 10, x >= 7, y >= 5 => false (Unsat).
		{
			SmtQuery q;
			SmtVarId x = q.AddVar("x", 32, false);
			SmtVarId y = q.AddVar("y", 32, false);
			q.AddPremise(q.Binary(SmtExprKind::Le, q.Binary(SmtExprKind::Add, q.Var(x), q.Var(y)), q.IntConst(10)));
			q.AddPremise(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(7)));
			q.SetGoal(q.Binary(SmtExprKind::Lt, q.Var(y), q.IntConst(5)));

			SmtResult r = solver->Check(q, 20000);
			ASSERT_EQ(r.verdict, SmtVerdict::Unsat);
			ASSERT_TRUE(r.proof.has_value());
			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(*r.proof, err)) << err;

			// Corrupting any leaf multiplier must fail kernel verification.
			KernelFarkasCertificate tampered = *r.proof;
			for (KernelProofNode& n: tampered.nodes)
				if (n.kind == KernelProofNode::Kind::FarkasLeaf && !n.farkas.multipliers.empty())
					n.farkas.multipliers[0].second += 1;
			EXPECT_FALSE(VerifyFarkasCertificate(tampered, err));
		}

		// 2. Integer Branch-and-Bound proof: 2 * x == 1 is impossible for integer x!
		{
			SmtQuery q;
			SmtVarId x = q.AddVar("x", 32, true);
			q.AddPremise(q.Binary(SmtExprKind::Eq, q.Binary(SmtExprKind::Mul, q.IntConst(2), q.Var(x)), q.IntConst(1)));
			q.SetGoal(q.BoolConst(false));

			SmtResult r = solver->Check(q, 20000);
			ASSERT_EQ(r.verdict, SmtVerdict::Unsat);
			ASSERT_TRUE(r.proof.has_value());
			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(*r.proof, err)) << err;
			bool has_int_split = false;
			for (const KernelProofNode& n: r.proof->nodes)
				if (n.kind == KernelProofNode::Kind::IntBoundSplit)
					has_int_split = true;
			EXPECT_TRUE(has_int_split);
		}

		// 3. DPLL(T) DisjunctionSplit proof: (x <= 5 || x >= 10) && x > 5 && x < 10 => false.
		{
			SmtQuery q;
			SmtVarId x = q.AddVar("x", 32, false);
			q.AddPremise(
				q.Binary(
					SmtExprKind::Or,
					q.Binary(SmtExprKind::Le, q.Var(x), q.IntConst(5)),
					q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(10))
				)
			);
			q.AddPremise(q.Binary(SmtExprKind::Gt, q.Var(x), q.IntConst(5)));
			q.SetGoal(q.Binary(SmtExprKind::Ge, q.Var(x), q.IntConst(10)));

			SmtResult r = solver->Check(q, 20000);
			ASSERT_EQ(r.verdict, SmtVerdict::Unsat);
			ASSERT_TRUE(r.proof.has_value());
			std::string err;
			EXPECT_TRUE(VerifyFarkasCertificate(*r.proof, err)) << err;
			bool has_disj_split = false;
			for (const KernelProofNode& n: r.proof->nodes)
				if (n.kind == KernelProofNode::Kind::DisjunctionSplit)
					has_disj_split = true;
			EXPECT_TRUE(has_disj_split);
		}
	}

	TEST(RheniumProofKernel, RejectsForgedIntervalFloatAndEnumWitnesses)
	{
		auto check_single = [](ObligationCertificate ob)
		{
			ProofCertificate cert;
			cert.obligations.push_back(std::move(ob));
			return VerifyStandaloneCertificate(cert);
		};

		// Overflowing u8 addition [200, 250] + [10, 20] -> rejected!
		{
			ObligationCertificate ob;
			ob.kind                     = VerificationObligationKind::ArithmeticFits;
			ob.witness.kind             = ProofWitnessKind::IntervalArithmetic;
			ob.witness.operation        = VerificationOperation::CheckedAdd;
			ob.witness.lhs              = {200, 250};
			ob.witness.rhs              = {10, 20};
			ob.witness.has_rhs          = true;
			ob.witness.target_bit_width = 8;
			ob.witness.target_is_signed = false;
			EXPECT_FALSE(check_single(ob).ok);
		}

		// Divisor interval [-1, 1] containing zero -> rejected!
		{
			ObligationCertificate ob;
			ob.kind         = VerificationObligationKind::DivisorNonzero;
			ob.witness.kind = ProofWitnessKind::IntervalArithmetic;
			ob.witness.lhs  = {-1, 1};
			EXPECT_FALSE(check_single(ob).ok);
		}

		// Float32 precision trap: 2147483647.0 rounds to 2^31 in float32 -> rejected for i32!
		{
			ObligationCertificate ob;
			ob.kind                     = VerificationObligationKind::FloatToIntFits;
			ob.witness.kind             = ProofWitnessKind::FloatInterval;
			ob.witness.float_lo         = 0.0;
			ob.witness.float_hi         = 2147483647.0;
			ob.witness.float_is_finite  = true;
			ob.witness.float_bit_width  = 32;
			ob.witness.float_round_mode = KernelFloatRoundMode::Trunc;
			ob.witness.target_bit_width = 32;
			ob.witness.target_is_signed = true;
			EXPECT_FALSE(check_single(ob).ok);
		}

		// Enum witness with non-declared case value 99 -> rejected!
		{
			ObligationCertificate ob;
			ob.kind                     = VerificationObligationKind::ConversionProducesValidEnum;
			ob.witness.kind             = ProofWitnessKind::EnumMembership;
			ob.witness.enum_interval    = {99, 99};
			ob.witness.enum_cases       = {1, 2, 3};
			ob.witness.target_bit_width = 8;
			EXPECT_FALSE(check_single(ob).ok);
		}
	}

	TEST(RheniumProofKernel, VerifiesEndToEndModuleCertificatesDetectsDroppedObligationsAndTampering)
	{
		const std::string src = R"rhn(
module kernel.demo;

enum Mode: u8 { low = 1, high = 2 }

u32 compute(u32 a, u32 b, float64 f)
requires a <= 100
requires b >= 1 && b <= 50
requires finite(f) && f >= 0.0 && f <= 200.0
{
    const u32 sum = a + b;
    const u32 q = sum / b;
    const u32 rounded = u32(trunc(f));
    const Mode m = Mode(1u8);
    assert 2 * a + 2 * b <= 300;
    return q + rounded + u32(m);
}
)rhn";
		ParseResult parsed = Parser(src).ParseModule();
		ASSERT_FALSE(HasErrors(parsed.diagnostics));
		SemanticModel sem = TypeChecker().Check(*parsed.module);
		ASSERT_FALSE(HasErrors(sem.diagnostics));
		VerificationBuildResult ir = BuildVerificationIR(*parsed.module, sem);
		ASSERT_FALSE(HasErrors(ir.diagnostics));

		ProofOptions opts;
		opts.strict_kernel = true;
		VerificationProofResult proof = ProveVerificationIR(ir.module, opts);
		for (const Diagnostic& d: proof.diagnostics)
			EXPECT_NE(d.severity, DiagnosticSeverity::Error) << d.message << ": " << d.detail;
		ASSERT_TRUE(proof.complete);
		ASSERT_TRUE(proof.kernel_result.ok);
		EXPECT_GT(proof.kernel_result.elementary_verified, 0u);
		EXPECT_GT(proof.kernel_result.interval_verified, 0u);
		EXPECT_GT(proof.kernel_result.float_verified, 0u);
		EXPECT_GT(proof.kernel_result.enum_verified, 0u);
		EXPECT_EQ(proof.kernel_result.domain_step_accepted, 0u);

		// 1. Tamper: dropping an obligation causes kernel IR coverage check to fail!
		{
			ProofCertificate missing = proof.certificate;
			ASSERT_FALSE(missing.obligations.empty());
			missing.obligations.pop_back();
			KernelVerifyResult bad = VerifyProofCertificate(ir.module, missing);
			EXPECT_FALSE(bad.ok);
			ASSERT_FALSE(bad.diagnostics.empty());
			EXPECT_NE(bad.diagnostics[0].message.find("missing certificate"), std::string::npos);
		}

		// 2. Tamper: flipping the IR hash causes kernel to reject!
		{
			ProofCertificate wrong_hash = proof.certificate;
			wrong_hash.ir_hash ^= 1u;
			KernelVerifyResult bad = VerifyProofCertificate(ir.module, wrong_hash);
			EXPECT_FALSE(bad.ok);
			ASSERT_FALSE(bad.diagnostics.empty());
			EXPECT_NE(bad.diagnostics[0].message.find("IR hash mismatch"), std::string::npos);
		}

		// 3. Binary `.rhcert` roundtrip + checksum tampering detection!
		{
			std::vector<std::uint8_t> bytes = SerializeProofCertificate(proof.certificate);
			std::string               err;
			auto loaded = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
			ASSERT_TRUE(loaded.has_value()) << err;
			KernelVerifyOptions strict;
			strict.strict_kernel = true;
			KernelVerifyResult standalone = VerifyStandaloneCertificate(*loaded, strict);
			EXPECT_TRUE(standalone.ok);
			EXPECT_EQ(standalone.total_obligations, proof.kernel_result.total_obligations);

			// Corrupt 1 payload byte -> checksum mismatch!
			bytes[bytes.size() / 2] ^= 0x5Au;
			EXPECT_FALSE(DeserializeProofCertificate(bytes.data(), bytes.size(), err).has_value());
			EXPECT_NE(err.find("checksum mismatch"), std::string::npos);
		}
	}

	TEST(RheniumProofKernel, CliEmitsVerifiableCertificateAndEnforcesStrictKernelFlag)
	{
		TempDirectory  temp;
		const fs::path ok_src   = temp.Path() / "strict_ok.rhn";
		const fs::path ok_cert  = temp.Path() / "strict_ok.rhcert";
		const fs::path dom_src  = temp.Path() / "domain_step.rhn";

		WriteFile(ok_src, R"rhn(
module cli.strict_ok;

u8 indexed(const u8[] xs, usize i)
requires i < xs.len
{
    return xs[i];
}

u32 f(u32 a, u32 b)
requires a <= 10
requires b <= 20
ensures result <= 30
{
    assert 3 * a + 2 * b <= 70;
    return a + b;
}
)rhn");

		WriteFile(dom_src, R"rhn(
module cli.dom;

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;

		// 1. `--check --strict-kernel --emit-certificate=PATH` succeeds and writes valid `.rhcert`.
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"--check",
					"--strict-kernel",
					"--emit-certificate=" + ok_cert.string(),
					ok_src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(ok_cert));

		std::string err;
		auto        cert = ReadProofCertificateFile(ok_cert.string(), err);
		ASSERT_TRUE(cert.has_value()) << err;
		KernelVerifyOptions strict_opts;
		strict_opts.strict_kernel = true;
		KernelVerifyResult res    = VerifyStandaloneCertificate(*cert, strict_opts);
		EXPECT_TRUE(res.ok);
		EXPECT_GE(res.farkas_verified, 1u);
		EXPECT_EQ(res.domain_step_accepted, 0u);

		// 2. Program relying on relational `DomainStep` passes default check, rejected by `--strict-kernel`.
		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--check", dom_src.string()}, input, output, error), 0)
			<< error.str();
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI({"--check", "--strict-kernel", dom_src.string()}, input, output, error),
			1
		);
		EXPECT_NE(error.str().find("strict kernel mode rejects"), std::string::npos) << error.str();
	}

	TEST(RheniumProofKernel, CertifiesPortableIntrinsicsAndCompileTimeCfg)
	{
		TempDirectory  temp;
		const fs::path src  = temp.Path() / "intrinsics_cert.rhn";
		const fs::path cert = temp.Path() / "intrinsics_cert.rhcert";

		WriteFile(src, R"rhn(
module cli.intrinsics_cert;

const bool kFast = cfg("fast");

u32 copy_and_cmp(const u8[] a, u8[] b, usize off, u64 diff)
requires a.len <= 1_000_000
requires b.len <= 1_000_000
requires off <= a.len
requires off + 16 <= a.len
requires off + 16 <= b.len
requires diff != 0
{
    const u64 w = load_le64(a, off);
    store_le64(b, off, bswap64(w));
    const u32 rev = bitreverse32(load_le32(a, off));
    store_le32(b, off, rev);
    if (kFast) {
        return simd_mismatch_u8x16(a, off, b, off) + ctz64(diff);
    }
    return clz64(diff);
}
)rhn");

		std::istringstream input;
		std::ostringstream output;
		std::ostringstream error;
		ASSERT_EQ(
			RunCompilerCLI(
				{
					"--check",
					"--cfg",
					"fast=true",
					"--emit-certificate=" + cert.string(),
					src.string(),
				},
				input,
				output,
				error
			),
			0
		) << error.str();
		ASSERT_TRUE(fs::exists(cert));

		std::string err;
		auto        loaded = ReadProofCertificateFile(cert.string(), err);
		ASSERT_TRUE(loaded.has_value()) << err;
		KernelVerifyResult res = VerifyStandaloneCertificate(*loaded);
		EXPECT_TRUE(res.ok);
		EXPECT_GT(res.total_obligations, 0u);
	}

	TEST(RheniumProofKernel, AuditRemediationSha256SmallDomainFloat32AndIrHashRegressions)
	{
		// 1. FIPS 180-4 SHA-256 NIST vectors.
		{
			const auto empty_d = Sha256(nullptr, 0);
			EXPECT_EQ(
				Sha256Hex(empty_d),
				"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
			);
			const char* abc = "abc";
			const auto  abc_d =
				Sha256(reinterpret_cast<const std::uint8_t*>(abc), 3);
			EXPECT_EQ(
				Sha256Hex(abc_d),
				"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
			);
		}

		// 2. SmallDomainCheck rejects inverted boxes (lo > hi) and unentailed boxes.
		{
			KernelFarkasCertificate inverted;
			inverted.base_constraints.push_back(KernelLinearConstraint{{{0, 1}}, 10});
			KernelProofNode node;
			node.kind               = KernelProofNode::Kind::SmallDomainCheck;
			node.small_domain_boxes = {{0, KernelInterval{5, 2}}};
			inverted.nodes          = {node};
			inverted.root           = 0;
			std::string err;
			EXPECT_FALSE(VerifyFarkasCertificate(inverted, err));

			// Active constraints allow x in [10, 20], forged box [0, 5] must be rejected!
			KernelFarkasCertificate forged;
			forged.base_constraints.push_back(KernelLinearConstraint{{{0, -1}}, -10});
			forged.base_constraints.push_back(KernelLinearConstraint{{{0, 1}}, 20});
			KernelProofNode forged_node;
			forged_node.kind               = KernelProofNode::Kind::SmallDomainCheck;
			forged_node.small_domain_boxes = {{0, KernelInterval{0, 5}}};
			forged.nodes                   = {forged_node};
			forged.root                    = 0;
			EXPECT_FALSE(VerifyFarkasCertificate(forged, err));
		}

		// 3. Float32 outward rounding rejects upper endpoint that rounds up to 2^31 (overflows i32).
		{
			ProofCertificate cert;
			cert.format_version = kProofCertificateVersion;
			ObligationCertificate ob;
			ob.kind                     = VerificationObligationKind::FloatToIntFits;
			ob.witness.kind             = ProofWitnessKind::FloatInterval;
			ob.witness.float_is_finite  = true;
			ob.witness.float_bit_width  = 32;
			ob.witness.float_lo         = 0.0;
			// Exact double just below 2^31 that rounds UP to 2^31 (2147483648.0f) in binary32!
			ob.witness.float_hi         = 2147483584.0;  // 2^31 - 64; midpoint between 2^31-128 and 2^31
			ob.witness.target_bit_width = 32;
			ob.witness.target_is_signed = true;
			ob.witness.float_round_mode = KernelFloatRoundMode::Trunc;
			cert.obligations.push_back(ob);
			const KernelVerifyResult res = VerifyStandaloneCertificate(cert);
			EXPECT_FALSE(res.ok);
		}

		// 4. `check_ir_coverage` detects missing `RequiresClause` certificates on calls to
		//    contracted callees and missing `RawPointerSafety` outside `unsafe`.
		{
			const std::string src = R"rhn(
u32 callee(u32 x) requires x < 10 { return x + 1; }
u32 caller() { return callee(5); }
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel           sem   = TypeChecker().Check(*parsed.module);
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			VerificationProofResult proof = ProveVerificationIR(built.module);
			ASSERT_TRUE(proof.complete);

			// Strip the `RequiresClause` certificate and verify kernel catches the omission!
			ProofCertificate stripped = proof.certificate;
			stripped.obligations.erase(
				std::remove_if(
					stripped.obligations.begin(),
					stripped.obligations.end(),
					[](const ObligationCertificate& o)
					{ return o.kind == VerificationObligationKind::RequiresClause; }
				),
				stripped.obligations.end()
			);
			const KernelVerifyResult check = VerifyProofCertificate(built.module, stripped);
			EXPECT_FALSE(check.ok);
		}

		// Vector lane extract & insert emit elementary IntervalArithmetic witnesses accepted by --strict-kernel.
		{
			const std::string src = R"rhn(
u32 lane_val(u32x4 v, usize i) requires i < 4 {
    v[0] = 1;
    return v[i];
}
)rhn";
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel           sem   = TypeChecker().Check(*parsed.module);
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			VerificationProofResult proof = ProveVerificationIR(built.module);
			ASSERT_TRUE(proof.complete);

			KernelVerifyOptions kopts;
			kopts.strict_kernel     = true;
			kopts.check_ir_coverage = true;
			const KernelVerifyResult strict_ok =
				VerifyProofCertificate(built.module, proof.certificate, kopts);
			EXPECT_TRUE(strict_ok.ok);

			// L07: Rejected strict witness must NOT emit a duplicate "missing certificate" diagnostic.
			ProofCertificate downgraded = proof.certificate;
			ASSERT_FALSE(downgraded.obligations.empty());
			downgraded.obligations[0].witness.kind      = ProofWitnessKind::DomainStep;
			downgraded.obligations[0].witness.rule_name = "synthetic_domain_step";
			const KernelVerifyResult check =
				VerifyProofCertificate(built.module, downgraded, kopts);
			EXPECT_FALSE(check.ok);
			for (const Diagnostic& d: check.diagnostics)
				EXPECT_EQ(d.message.find("missing certificate"), std::string::npos) << d.message;
		}
	}

	TEST(RheniumProofKernel, Pass11DeepHashCacheRebindOmissionAndTamperRejection)
	{
		auto build_ir = [](const std::string& src) -> VerificationModule
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			EXPECT_FALSE(HasErrors(built.diagnostics));
			return std::move(built.module);
		};

		// C1: Deep expression trees (>23 levels) must not hash-collide.
		{
			std::string zeros;
			for (int i = 0; i < 24; ++i)
				zeros += " + 0";
			const VerificationModule m7 = build_ir(
				"u8 g() ensures result <= 7" + zeros + " { return 7; }\n"
				"u8 f() { return g() + 248; }\n"
			);
			const VerificationModule m8 = build_ir(
				"u8 g() ensures result <= 8" + zeros + " { return 8; }\n"
				"u8 f() { return g() + 248; }\n"
			);
			EXPECT_NE(ComputeVerificationIRHash(m7), ComputeVerificationIRHash(m8));
			FunctionProofCache fn_cache;
			ProofOptions       opts;
			opts.function_cache = &fn_cache;
			EXPECT_TRUE(ProveVerificationIR(m7, opts).complete);
			EXPECT_FALSE(ProveVerificationIR(m8, opts).complete);
		}

		// C3: FunctionProofCache must rebind function_id when preceding functions shift indices.
		{
			const VerificationModule m_first  = build_ir("u8 f(u8 x) requires x < 128 { return x + 1; }\n");
			const VerificationModule m_second = build_ir(
				"u8 g() { return 0; }\n"
				"u8 f(u8 x) requires x < 128 { return x + 1; }\n"
			);
			FunctionProofCache fn_cache;
			ProofOptions       opts;
			opts.function_cache = &fn_cache;
			const VerificationProofResult r1 = ProveVerificationIR(m_first, opts);
			ASSERT_TRUE(r1.complete);
			ASSERT_TRUE(r1.kernel_result.ok);
			const VerificationProofResult r2 = ProveVerificationIR(m_second, opts);
			EXPECT_TRUE(r2.complete);
			EXPECT_TRUE(r2.kernel_result.ok);
			EXPECT_GE(r2.statistics.functions_cached, 1u);
		}

		// K1-K4: Omitting any required safety obligation or tampering witnesses/blocks fails kernel.
		{
			const VerificationModule mod = build_ir(R"rhn(
u8 g(u8 x) requires x > 0 requires x < 8 ensures result < 8 { return x; }
u8 f(u8 x) requires x < 15 ensures result <= 16 {
    assert x < 20;
    u8 y = g(4);
    u8 z = u8(floor(127.5float32));
    u8 s = y >> 3u8;
    _ = z;
    _ = s;
    return x + 2;
}
)rhn");
			ProofOptions opts;
			opts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(mod, opts);
			ASSERT_TRUE(pr.complete);
			ASSERT_TRUE(pr.kernel_result.ok);
			ASSERT_FALSE(pr.certificate.obligations.empty());

			KernelVerifyOptions kopts;
			kopts.check_ir_coverage = true;
			kopts.strict_kernel     = true;
			ASSERT_TRUE(VerifyProofCertificate(mod, pr.certificate, kopts).ok);

			int forged_checked = 0;
			int dup_checked    = 0;
			for (std::size_t i = 0; i < pr.certificate.obligations.size(); ++i)
			{
				const auto kind = pr.certificate.obligations[i].kind;
				if (kind == VerificationObligationKind::NonredundantRequires)
					continue;
				ProofCertificate omitted = pr.certificate;
				omitted.obligations.erase(
					omitted.obligations.begin() + static_cast<std::ptrdiff_t>(i)
				);
				EXPECT_FALSE(VerifyProofCertificate(mod, omitted, kopts).ok)
					<< "omitted entry " << i << " was accepted";

				if (kind != VerificationObligationKind::RequiresClause
				    && pr.certificate.obligations[i].witness.kind != ProofWitnessKind::ConstantEval)
				{
					ProofCertificate forged                      = pr.certificate;
					forged.obligations[i].witness                = ProofWitness{};
					forged.obligations[i].witness.kind           = ProofWitnessKind::ConstantEval;
					forged.obligations[i].witness.constant_holds = true;
					EXPECT_FALSE(VerifyProofCertificate(mod, forged, kopts).ok)
						<< "forged ConstantEval at " << i << " was accepted";
					++forged_checked;
				}
				if (kind == VerificationObligationKind::ArithmeticFits)
				{
					ProofCertificate dup = pr.certificate;
					dup.obligations.push_back(pr.certificate.obligations[i]);
					EXPECT_FALSE(VerifyProofCertificate(mod, dup, kopts).ok)
						<< "duplicate ArithmeticFits at " << i << " was accepted";
					++dup_checked;
				}
			}
			EXPECT_GE(forged_checked, 4);
			EXPECT_GE(dup_checked, 1);

			ProofCertificate bad_blk = pr.certificate;
			bad_blk.obligations[0].block_id.value += 1000;
			EXPECT_FALSE(VerifyProofCertificate(mod, bad_blk, kopts).ok);
		}
	}

	TEST(RheniumProofKernel, Pass12CoversSpecLemmaCallsRotatesVectorCastsAndRejectsMalformedCerts)
	{
		auto build_ir = [](const std::string& src) -> VerificationModule
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			EXPECT_FALSE(HasErrors(built.diagnostics));
			return std::move(built.module);
		};

		// K2: SpecCall, LemmaCall, RotateLeft, and VectorCast obligations are checked by IR coverage.
		{
			const VerificationModule mod = build_ir(R"rhn(
spec u32 bounded(u32 x) requires x < 10 { return x + 1; }
lemma check_small(u32 x) requires x < 10 ensures x < 10 {}
u32 use_all(u32 x, u32 r)
requires x < 10
requires r < 32
{
    check_small(x);
    assert bounded(x) <= 10;
    const u32 rot = rotl32(x, r);
    const u32x4 v = vcast(u32x4, u16x4(u16(x)));
    return (rot & 255) + v[0];
}
)rhn");
			ProofOptions popts;
			popts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(mod, popts);
			ASSERT_TRUE(pr.complete);
			ASSERT_TRUE(pr.kernel_result.ok);

			KernelVerifyOptions kopts;
			kopts.strict_kernel     = true;
			kopts.check_ir_coverage = true;
			ASSERT_TRUE(VerifyProofCertificate(mod, pr.certificate, kopts).ok);

			// Stripping ANY `RequiresClause` (for spec or lemma) or `ShiftInRange` (for rotate)
			// must be caught by `check_ir_coverage`.
			int stripped_checks = 0;
			for (std::size_t i = 0; i < pr.certificate.obligations.size(); ++i)
			{
				const auto k = pr.certificate.obligations[i].kind;
				if (k == VerificationObligationKind::RequiresClause
				    || k == VerificationObligationKind::ShiftCountInRange)
				{
					ProofCertificate c = pr.certificate;
					c.obligations.erase(c.obligations.begin() + static_cast<std::ptrdiff_t>(i));
					EXPECT_FALSE(VerifyProofCertificate(mod, c, kopts).ok)
						<< "omitted obligation " << i << " was accepted";
					++stripped_checks;
				}
			}
			EXPECT_GE(stripped_checks, 3);
		}

		// K3/K4: Malformed Farkas certificate (out-of-bounds constraint index) and truncated
		// binary `.rhcert` payload are rejected cleanly.
		{
			KernelFarkasCertificate bad_ref;
			bad_ref.base_constraints.push_back(KernelLinearConstraint{{{0, 1}}, 5});
			KernelProofNode bad_node;
			bad_node.kind               = KernelProofNode::Kind::FarkasLeaf;
			bad_node.farkas.multipliers = {{999, 1}};
			bad_ref.nodes               = {bad_node};
			bad_ref.root                = 0;
			std::string err;
			EXPECT_FALSE(VerifyFarkasCertificate(bad_ref, err));

			std::vector<std::uint8_t> garbage = {'R', 'H', 'C', '1', 0xFF, 0xFF, 0xFF, 0x7F};
			EXPECT_FALSE(DeserializeProofCertificate(garbage.data(), garbage.size(), err).has_value());
		}
	}

	TEST(RheniumProofKernel, AuditHardeningRejectsAssertFalseValueHashTamperDupClauseAndEmptyStandalone)
	{
		auto build_ir = [](const std::string& src) -> VerificationModule
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			EXPECT_FALSE(HasErrors(built.diagnostics));
			return std::move(built.module);
		};

		// P0 #5: Unconditionally reachable `assert false` with no entry assumptions MUST fail
		// strict verification even with an unrelated RUP or Farkas witness!
		{
			const VerificationModule mod = build_ir("void bad() { assert false; }\n");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto& fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
					break;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			KernelVerifyOptions strict;
			strict.strict_kernel     = true;
			strict.check_ir_coverage = true;

			ProofCertificate rup_cert;
			rup_cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id            = fn.id;
			ob.block_id               = assert_bid;
			ob.instruction_id         = assert_iid;
			ob.kind                   = VerificationObligationKind::Assert;
			ob.witness.kind           = ProofWitnessKind::RupProof;
			ob.witness.rup.num_vars   = 1;
			ob.witness.rup.vc_hash    = 42;
			ob.witness.rup.initial_clauses.push_back({1, {}});
			rup_cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, rup_cert, strict).ok);

			ProofCertificate fk_cert;
			fk_cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate fob;
			fob.function_id    = fn.id;
			fob.block_id       = assert_bid;
			fob.instruction_id = assert_iid;
			fob.kind           = VerificationObligationKind::Assert;
			fob.witness.kind   = ProofWitnessKind::FarkasTree;
			fob.witness.farkas.vc_hash = 42;
			fob.witness.farkas.base_constraints.push_back(KernelLinearConstraint{{}, -1});
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0, 1}};
			fob.witness.farkas.nodes = {leaf};
			fk_cert.obligations.push_back(fob);
			EXPECT_FALSE(VerifyProofCertificate(mod, fk_cert, strict).ok);
		}

		// P0 #8: Changing `fn.values[v].type` MUST change `ComputeVerificationIRHash`.
		{
			VerificationModule mod = build_ir("u8 f(const u8[] s) requires s.len > 0 { return s[0]; }\n");
			const std::uint64_t h1 = ComputeVerificationIRHash(mod);
			ASSERT_FALSE(mod.functions.empty());
			ASSERT_FALSE(mod.functions[0].values.empty());
			mod.functions[0].values[0].type.value += 1u;
			const std::uint64_t h2 = ComputeVerificationIRHash(mod);
			EXPECT_NE(h1, h2);
		}

		// P0 #7: Duplicating clause_index=0 to cover a 2-requires call MUST be rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
void callee(u32 x)
requires x > 0
requires x < 10
{}
void caller() { callee(5); }
)rhn");
			ProofOptions popts;
			popts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(mod, popts);
			ASSERT_TRUE(pr.complete);
			KernelVerifyOptions kopts;
			kopts.strict_kernel     = true;
			kopts.check_ir_coverage = true;
			ASSERT_TRUE(VerifyProofCertificate(mod, pr.certificate, kopts).ok);

			ProofCertificate dup_clause = pr.certificate;
			int              req_seen   = 0;
			for (auto& ob: dup_clause.obligations)
				if (ob.kind == VerificationObligationKind::RequiresClause)
				{
					ob.clause_index = 0;  // Forge both clauses as clause_index 0!
					++req_seen;
				}
			ASSERT_GE(req_seen, 2);
			EXPECT_FALSE(VerifyProofCertificate(mod, dup_clause, kopts).ok);
		}

		// P3 #43: Empty standalone certificate MUST be rejected in strict mode.
		{
			KernelVerifyOptions strict;
			strict.strict_kernel = true;
			EXPECT_FALSE(VerifyStandaloneCertificate(ProofCertificate{}, strict).ok);
		}
	}
}  // namespace
