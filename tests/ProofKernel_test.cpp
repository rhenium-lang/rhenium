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

		// 2. Tamper: flipping ANY single bit in byte 0, byte 15, or byte 31 of the
		// 256-bit SHA-256 `ir_hash` (including after re-serializing with a valid
		// outer file SHA-256 checksum) MUST be rejected when verified against the IR!
		{
			const std::string summary =
				FormatProofCertificateSummary(proof.certificate, proof.kernel_result);
			const std::string expected_hex = Sha256Hex(proof.certificate.ir_hash);
			EXPECT_EQ(expected_hex.size(), 64u);
			EXPECT_NE(summary.find("ir_hash=sha256:" + expected_hex), std::string::npos);

			// Determinism: recomputing produces the exact same 256-bit digest.
			EXPECT_EQ(ComputeVerificationIRHash(ir.module), proof.certificate.ir_hash);

			for (const std::size_t byte_idx: {std::size_t{0}, std::size_t{15}, std::size_t{31}})
			{
				for (unsigned bit = 0; bit < 8; ++bit)
				{
					ProofCertificate wrong_hash = proof.certificate;
					wrong_hash.ir_hash[byte_idx] ^= static_cast<std::uint8_t>(1u << bit);
					// Direct in-memory rejection:
					KernelVerifyResult bad = VerifyProofCertificate(ir.module, wrong_hash);
					EXPECT_FALSE(bad.ok) << "byte=" << byte_idx << " bit=" << bit;
					ASSERT_FALSE(bad.diagnostics.empty());
					EXPECT_NE(bad.diagnostics[0].message.find("IR hash mismatch"), std::string::npos);

					// Re-serialized with valid outer `.rhcert` checksum, deserialized, then verified against IR:
					const auto  tampered_bytes = SerializeProofCertificate(wrong_hash);
					std::string deser_err;
					auto        reloaded = DeserializeProofCertificate(
                        tampered_bytes.data(), tampered_bytes.size(), deser_err
                    );
					ASSERT_TRUE(reloaded.has_value()) << deser_err;
					EXPECT_EQ(reloaded->ir_hash, wrong_hash.ir_hash);
					KernelVerifyResult bad_roundtrip = VerifyProofCertificate(ir.module, *reloaded);
					EXPECT_FALSE(bad_roundtrip.ok) << "roundtrip byte=" << byte_idx << " bit=" << bit;
					ASSERT_FALSE(bad_roundtrip.diagnostics.empty());
					EXPECT_NE(
						bad_roundtrip.diagnostics[0].message.find("IR hash mismatch"),
						std::string::npos
					);
				}
			}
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

		// 2. Bounded quantifier now closes under `--strict-kernel` with the self-hosted solver;
		//    forcing `--smt-solver=none` triggers the `DomainStep` fallback, which passes default
		//    `--check` and is rejected by `--strict-kernel`.
		error.str("");
		EXPECT_EQ(RunCompilerCLI({"--check", "--strict-kernel", dom_src.string()}, input, output, error), 0)
			<< error.str();
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--check", "--smt-solver=none", dom_src.string()}, input, output, error
			),
			0
		) << error.str();
		error.str("");
		EXPECT_EQ(
			RunCompilerCLI(
				{"--check", "--strict-kernel", "--smt-solver=none", dom_src.string()},
				input,
				output,
				error
			),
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
			const std::array<std::uint8_t, 32> h1 = ComputeVerificationIRHash(mod);
			ASSERT_FALSE(mod.functions.empty());
			ASSERT_FALSE(mod.functions[0].values.empty());
			mod.functions[0].values[0].type.value += 1u;
			const std::array<std::uint8_t, 32> h2 = ComputeVerificationIRHash(mod);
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

	TEST(RheniumProofKernel, Milestone2RejectsForgedWitnessesAgainstIrProvenanceAndDropsLintCerts)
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

		KernelVerifyOptions strict;
		strict.strict_kernel     = true;
		strict.check_ir_coverage = true;

		// 1. Audit #5: `void bad(u32 x) { if (x > 0) { assert false; } }` MUST reject BOTH
		// forged `FarkasTree` (`0 <= -1` AND fabricated `x <= 0`) AND forged `RupProof`
		// (`{}` AND nontrivial 3-clause UNSAT CNF)!
		{
			const VerificationModule mod =
				build_ir("void bad(u32 x) { if (x > 0) { assert false; } }\n");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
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

			// 1a. Forged Farkas with fabricated `x <= 0` contradicting IR `x >= 1`.
			ProofCertificate fk_fake;
			fk_fake.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id            = fn.id;
			ob.block_id               = assert_bid;
			ob.instruction_id         = assert_iid;
			ob.kind                   = VerificationObligationKind::Assert;
			ob.witness.kind           = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings    = {{0u, KernelIrVarKind::Place, 0u}};
			ob.witness.farkas.vc_hash = 77;
			ob.witness.farkas.base_constraints.push_back(KernelLinearConstraint{{{0u, 1}}, 0});
			ob.witness.farkas.base_constraints.push_back(KernelLinearConstraint{{{0u, -1}}, -1});
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			ob.witness.farkas.nodes = {leaf};
			fk_fake.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, fk_fake, strict).ok);

			// 1b. Forged Farkas using unbound aux var `v99` to synthesize `v99 <= 0 && -v99 <= -1`.
			ob.witness.farkas.base_constraints[0] = KernelLinearConstraint{{{99u, 1}}, 0};
			ob.witness.farkas.base_constraints[1] = KernelLinearConstraint{{{99u, -1}}, -1};
			fk_fake.obligations[0]                = ob;
			EXPECT_FALSE(VerifyProofCertificate(mod, fk_fake, strict).ok);

			// 1c. Forged RUP with nontrivial 3-clause UNSAT CNF `(v0) && (!v0 || v1) && (!v1)`.
			ProofCertificate rup_fake;
			rup_fake.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate rob;
			rob.function_id             = fn.id;
			rob.block_id                = assert_bid;
			rob.instruction_id          = assert_iid;
			rob.kind                    = VerificationObligationKind::Assert;
			rob.witness.kind            = ProofWitnessKind::RupProof;
			rob.witness.has_ir_bindings = true;
			rob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			rob.witness.rup.num_vars    = 2;
			rob.witness.rup.vc_hash     = 88;
			rob.witness.rup.initial_clauses = {
				{1u, {2u}},       // +v0
				{2u, {3u, 4u}},   // -v0 | +v1
				{3u, {5u}},       // -v1
			};
			rob.witness.rup.steps = {
				{false, 4u, {}, {1u, 2u, 3u}},  // empty clause derived by RUP!
			};
			rup_fake.obligations.push_back(rob);
			EXPECT_FALSE(VerifyProofCertificate(mod, rup_fake, strict).ok);
		}

		// 2. Audit #5: `10 / x` with forged `IntervalArithmetic [1, 1]` MUST be rejected!
		{
			const VerificationModule mod = build_ir("u32 bad_div(u32 x) { return 10 / x; }\n");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId div_iid;
			BlockId       div_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Divide)
				{
					div_iid = InstructionId{i};
					div_bid = fn.instructions[i].block;
					break;
				}
			ASSERT_TRUE(div_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id    = fn.id;
			ob.block_id       = div_bid;
			ob.instruction_id = div_iid;
			ob.kind           = VerificationObligationKind::DivisorNonzero;
			ob.witness.kind   = ProofWitnessKind::IntervalArithmetic;
			ob.witness.lhs    = KernelInterval{1, 1};
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok);
		}

		// 3. Audit #5: `a[idx]` on `u8[2]` with forged `IntervalArithmetic [0, 0], [2, 2]` rejected!
		{
			const VerificationModule mod = build_ir(
				"u8 bad_idx(usize idx) { const u8[2] a = { 1, 2 }; return a[idx]; }\n");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId idx_iid;
			BlockId       idx_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Index)
				{
					idx_iid = InstructionId{i};
					idx_bid = fn.instructions[i].block;
					break;
				}
			ASSERT_TRUE(idx_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id     = fn.id;
			ob.block_id        = idx_bid;
			ob.instruction_id  = idx_iid;
			ob.kind            = VerificationObligationKind::IndexInBounds;
			ob.witness.kind    = ProofWitnessKind::IntervalArithmetic;
			ob.witness.lhs     = KernelInterval{0, 0};
			ob.witness.has_rhs = true;
			ob.witness.rhs     = KernelInterval{2, 2};
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok);
		}

		// 4. Audit #5: Unconstrained `float64 f` -> `u32(trunc(f))` with forged `FloatInterval`!
		{
			const VerificationModule mod =
				build_ir("u32 bad_f(float64 f) { return u32(trunc(f)); }\n");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId f_iid;
			BlockId       f_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::FloatToInt)
				{
					f_iid = InstructionId{i};
					f_bid = fn.instructions[i].block;
					break;
				}
			ASSERT_TRUE(f_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id              = fn.id;
			ob.block_id                 = f_bid;
			ob.instruction_id           = f_iid;
			ob.kind                     = VerificationObligationKind::FloatToIntFits;
			ob.witness.kind             = ProofWitnessKind::FloatInterval;
			ob.witness.float_is_finite  = true;
			ob.witness.float_lo         = 0.0;
			ob.witness.float_hi         = 0.0;
			ob.witness.target_bit_width = 32;
			ob.witness.target_is_signed = false;
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok);
		}

		// 5. Audit #5: `callee(20)` requiring `x > 0 && x < 10` with forged `ConstantEval` rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
void callee(u32 x)
requires x > 0
requires x < 10
{}
void bad_call() { callee(20); }
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId call_iid;
			BlockId       call_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Call)
				{
					call_iid = InstructionId{i};
					call_bid = fn.instructions[i].block;
					break;
				}
			ASSERT_TRUE(call_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			for (std::uint32_t ci = 0; ci < 2u; ++ci)
			{
				ObligationCertificate ob;
				ob.function_id       = fn.id;
				ob.block_id          = call_bid;
				ob.instruction_id    = call_iid;
				ob.clause_index      = ci;
				ob.kind              = VerificationObligationKind::RequiresClause;
				ob.witness.kind      = ProofWitnessKind::ConstantEval;
				ob.witness.constant_holds = true;
				cert.obligations.push_back(ob);
			}
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok);
		}

		// 6. Audit #6: `NonredundantRequires` is a lint, NOT a proof certificate obligation,
		// and standalone certificates containing `NonredundantRequires` MUST be rejected!
		{
			const VerificationModule mod = build_ir("u32 f(u32 x) requires x < 10 { return x; }\n");
			const VerificationProofResult pr = ProveVerificationIR(mod);
			ASSERT_TRUE(pr.complete);
			for (const ObligationCertificate& ob: pr.certificate.obligations)
				EXPECT_NE(ob.kind, VerificationObligationKind::NonredundantRequires);

			ProofCertificate forged;
			ObligationCertificate lob;
			lob.kind              = VerificationObligationKind::NonredundantRequires;
			lob.witness.kind      = ProofWitnessKind::ConstantEval;
			lob.witness.constant_holds = true;
			forged.obligations.push_back(lob);
			EXPECT_FALSE(VerifyStandaloneCertificate(forged, strict).ok);
		}
	}

	TEST(RheniumProofKernel, Stage4StrictKernelPatternsVerifyCleanly)
	{
		auto check_strict = [](const std::string& src, const char* label)
		{
			ParseResult parsed = Parser(src).ParseModule();
			ASSERT_FALSE(HasErrors(parsed.diagnostics)) << label;
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			ASSERT_FALSE(HasErrors(sem.diagnostics)) << label;
			VerificationBuildResult built = BuildVerificationIR(*parsed.module, sem);
			ASSERT_FALSE(HasErrors(built.diagnostics)) << label;
			ProofOptions popts;
			popts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(built.module, popts);
			if (!pr.complete || !pr.kernel_result.ok)
			{
				std::string msg = std::string(label) + " failed:\n";
				for (const auto& d: pr.diagnostics)
					msg += "  diag: " + d.message + " | " + d.detail + "\n";
				for (const auto& d: pr.kernel_result.diagnostics)
					msg += "  kdiag: " + d.message + " | " + d.detail + "\n";
				msg += DumpVerificationIR(built.module);
				ADD_FAILURE() << msg;
			}
		};

		check_strict(R"rhn(
struct ReplyWriter { usize pos; usize cap; bool overflow; }
void write_u8(u8[] dst, out ReplyWriter w, u8 v)
requires w.cap == dst.len
ensures w.cap == dst.len
modifies dst, w
{
    if (w.pos < w.cap) {
        dst[w.pos] = v;
        w.pos += 1;
    } else {
        w.overflow = true;
    }
}
)rhn", "write_u8");

		check_strict(R"rhn(
bool validate_vars(const u8[] query, u32 vars_off, u32 var_count)
requires query.len >= 64
requires query.len <= 16_777_216
requires vars_off <= 16_777_216
requires var_count <= 262_144
{
    for (u32 vi = 0; vi < var_count; vi++)
    invariant vi <= var_count
    decreases var_count - vi
    {
        const usize voff = usize(vars_off) + usize(vi) * 16;
        if (voff + 16 > query.len) {
            return false;
        }
    }
    return true;
}
)rhn", "validate_vars");

		check_strict(R"rhn(
bool emit_cnf_cl1(u32[] cl_off, u32[] cl_len, u32[] cnf_lits, out u32 n_cl, out u32 n_lits, u32 a)
requires cl_off.len == cl_len.len
requires cl_off.len <= 1_048_576
requires cnf_lits.len <= 4_194_304
requires usize(n_cl) <= cl_off.len
requires usize(n_lits) <= cnf_lits.len
ensures usize(n_cl) <= cl_off.len
ensures usize(n_lits) <= cnf_lits.len
modifies cl_off, cl_len, cnf_lits, n_cl, n_lits
{
    if (usize(n_cl) >= cl_off.len || usize(n_lits) + 1 > cnf_lits.len) {
        return false;
    }
    cl_off[usize(n_cl)] = n_lits;
    cl_len[usize(n_cl)] = 1;
    cnf_lits[usize(n_lits)] = a;
    n_cl += 1;
    n_lits += 1;
    return true;
}
)rhn", "emit_cnf_cl1");

		check_strict(R"rhn(
struct Big {
    u32[16] limbs;
}

i32 bi_cmp_abs(const Big a, const Big b, u32 al_in)
{
    u32 al = al_in;
    if (al > 16) { al = 16; }
    u32 i = al;
    while (i > 0)
    invariant i <= al
    invariant al <= 16
    decreases i
    {
        i -= 1;
        const u32 av = a.limbs[usize(i)];
        const u32 bv = b.limbs[usize(i)];
        if (av != bv) {
            if (av < bv) { return -1; }
            return 1;
        }
    }
    return 0;
}
)rhn", "bi_cmp_abs");

		check_strict(R"rhn(
void lp_restore(u32 undo_used, u32 cp_undo, const u32[] undo_log)
{
    u32 u = undo_used;
    if (usize(u) > undo_log.len) {
        u = u32(undo_log.len);
    }
    while (u > cp_undo)
    invariant usize(u) <= undo_log.len
    decreases u
    {
        u -= 1;
        const u32 vid = undo_log[usize(u)];
        _ = vid;
    }
}
)rhn", "lp_restore");

		check_strict(R"rhn(
void pop_step(out u32 hs)
requires hs > 0
ensures hs == old(hs) - 1
modifies hs
{
    hs -= 1;
}

void pick_loop(out u32 hs)
modifies hs
{
    while (hs > 0)
    decreases hs
    {
        pop_step(hs);
    }
}
)rhn", "pick_loop");

		check_strict(R"rhn(
void sift_up_like(u32[] heap, u32 start_idx)
requires heap.len <= 262_144
modifies heap
{
    if (usize(start_idx) >= heap.len) {
        return;
    }
    u32 idx = start_idx;
    u32 sfuel = 32;
    while (idx > 0 && sfuel > 0)
    invariant usize(idx) < heap.len
    decreases sfuel
    {
        sfuel -= 1;
        const u32 parent = (idx - 1) / 2;
        if (parent >= idx) {
            break;
        }
        heap[usize(idx)] = heap[usize(parent)];
        idx = parent;
    }
}
)rhn", "sift_up_like");

		check_strict(R"rhn(
void nested_ternary_decreases(u32 a_width)
{
    const u32 w = a_width <= 128 ? a_width : 128;
    const u32 cnt_w = w < 8 ? w : 8;
    for (u32 i = 0; i < w; i++)
    invariant i <= w
    decreases w - i
    {
        for (u32 j = 0; j < cnt_w; j++)
        invariant j <= cnt_w
        decreases cnt_w - j
        {
        }
    }
}
)rhn", "nested_ternary_decreases");

		check_strict(R"rhn(
bool rec_hints(const u32[] hints, u32 hcnt)
requires usize(hcnt) <= hints.len
{
    return hcnt == 0;
}

void merge_at_most_len(const u32[] hints_rev, u32 hcnt)
requires hints_rev.len <= 1024
{
    u32 emit_hcnt = 0;
    if (usize(hcnt) < hints_rev.len) {
        emit_hcnt = hcnt;
    }
    _ = rec_hints(hints_rev, emit_hcnt);
}
)rhn", "merge_at_most_len");

		check_strict(R"rhn(
void multihop_len_eq(u32 var_cnt, u64[] lv_lo, u64[] lv_hi)
requires usize(var_cnt) <= lv_lo.len
requires lv_lo.len == lv_hi.len
modifies lv_lo, lv_hi
{
    for (u32 i = 0; i < var_cnt; i++)
    invariant i <= var_cnt
    decreases var_cnt - i
    {
        lv_lo[usize(i)] = 0;
        lv_hi[usize(i)] = 0;
    }
}
)rhn", "multihop_len_eq");
	}

	TEST(RheniumProofKernel, AuditPhase2ProofKernelSoundnessRegressions)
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

		KernelVerifyOptions strict;
		strict.strict_kernel     = true;
		strict.check_ir_coverage = true;

		// K1. Audit P0: `fn_has_aux_op` exemption closed — presence of `Divide` in function MUST
		//     NOT authorize forged unbound aux constraints `v99 <= 0 && -v99 <= -1`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_aux(u32 a, u32 b, u32 c, u32 d)
{
    const u32 q = a / 2;
    assert q + b + c + d == 999;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			InstructionId div_iid;
			BlockId       div_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
				if (fn.instructions[i].operation == VerificationOperation::Divide)
				{
					div_iid = InstructionId{i};
					div_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_TRUE(div_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			// Valid divisor_nonzero witness for `a / 2`
			ObligationCertificate dob;
			dob.function_id    = fn.id;
			dob.block_id       = div_bid;
			dob.instruction_id = div_iid;
			dob.kind           = VerificationObligationKind::DivisorNonzero;
			dob.witness.kind   = ProofWitnessKind::IntervalArithmetic;
			dob.witness.lhs    = KernelInterval{2, 2};
			cert.obligations.push_back(dob);

			// Forged Farkas witness using unbound aux var `v99`: `v99 <= 0 && -v99 <= -1`!
			ObligationCertificate aob;
			aob.function_id             = fn.id;
			aob.block_id                = assert_bid;
			aob.instruction_id          = assert_iid;
			aob.kind                    = VerificationObligationKind::Assert;
			aob.witness.kind            = ProofWitnessKind::FarkasTree;
			aob.witness.has_ir_bindings = true;
			aob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			aob.witness.farkas.vc_hash  = 123;
			aob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{99u, 1}}, 0},
				KernelLinearConstraint{{{99u, -1}}, -1},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			aob.witness.farkas.nodes = {leaf};
			cert.obligations.push_back(aob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "unbound aux contradiction must be rejected even when function contains Divide";
		}

		// K2. Audit P0: incompatible `aux_to_bound_var` bindings (`v99 == a` and `v99 == b`) MUST
		//     NOT prove `a == b`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_eq(u32 a, u32 b, u32 c, u32 d)
{
    assert a + c == b + d;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, 0u},
                {1u, KernelIrVarKind::Place, 1u},
            };
			ob.witness.farkas.vc_hash = 456;
			// Incompatible equalities: `v99 == v0` and `v99 == v1` plus `v0 <= 0` / `-v1 <= -1`!
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{99u, 1}, {0u, -1}}, 0},
				KernelLinearConstraint{{{99u, -1}, {0u, 1}}, 0},
				KernelLinearConstraint{{{99u, 1}, {1u, -1}}, 0},
				KernelLinearConstraint{{{99u, -1}, {1u, 1}}, 0},
				KernelLinearConstraint{{{99u, 1}}, 0},
				KernelLinearConstraint{{{99u, -1}}, -1},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{4u, 1}, {5u, 1}};
			ob.witness.farkas.nodes = {leaf};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "incompatible aux equality bindings must be rejected";
		}

		// K3. Audit P0: `has_unmodeled_assumption` MUST NOT authorize arbitrary Farkas premises!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_unmodeled(u32 a, u32 b, u32 c, u32 d)
{
    if ((a & b) != 0) {
        assert a + b + c + d == 999;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			ob.witness.farkas.vc_hash  = 789;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, 0},
				KernelLinearConstraint{{{0u, -1}}, -1},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			ob.witness.farkas.nodes = {leaf};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "unmodeled assumption must not bypass Farkas premise entailment";
		}

		// K4. Audit P0: unbound RUP `{x}, {!x}` MUST be rejected even with >3 variables!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_rup_4vars(u32 a, u32 b, u32 c, u32 d)
{
    if (a > 0) {
        assert a + b + c + d == 999;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::RupProof;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			ob.witness.rup.num_vars    = 2;
			ob.witness.rup.vc_hash     = 321;
			ob.witness.rup.initial_clauses = {
				{1u, {2u}},
				{2u, {3u}},
			};
			ob.witness.rup.steps = {{false, 3u, {}, {1u, 2u}}};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "unbound RUP `{x}, {!x}` must be rejected";
		}

		// K5. Audit P0: primitive `u64[n]` allocation witness claiming `element_size = 0` MUST be
		//     rejected by independently computed `KernelAutomaticElementSize == 8`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_alloc(usize n)
{
    u64[n] buf else { return; };
    _ = buf.len;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId alloc_iid;
			BlockId       alloc_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::AllocateAutomatic)
				{
					alloc_iid = InstructionId{i};
					alloc_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(alloc_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id          = fn.id;
			ob.block_id             = alloc_bid;
			ob.instruction_id       = alloc_iid;
			ob.kind                 = VerificationObligationKind::AutomaticAllocationFits;
			ob.witness.kind         = ProofWitnessKind::IntervalArithmetic;
			ob.witness.lhs          = KernelInterval{0, std::numeric_limits<std::uint64_t>::max()};
			ob.witness.element_size = 0;  // Forged zero-byte element size for u64!
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "zero element_size spoof on u64[n] must be rejected";
		}

		// K6. Audit P1: Standalone `--strict` rejects `ConstantEval` (no IR module to check it!).
		{
			ProofCertificate cert;
			ObligationCertificate ob;
			ob.kind                   = VerificationObligationKind::RequiresClause;
			ob.witness.kind           = ProofWitnessKind::ConstantEval;
			ob.witness.constant_holds = true;
			cert.obligations.push_back(ob);

			KernelVerifyOptions def_opts;
			def_opts.strict_kernel = false;
			EXPECT_TRUE(VerifyStandaloneCertificate(cert, def_opts).ok);
			EXPECT_FALSE(VerifyStandaloneCertificate(cert, strict).ok);
		}

		// K7. Audit P2: `VerifyRupCertificate` normalizes duplicate literals `{x, x}` cleanly!
		{
			KernelRupCertificate rc;
			rc.num_vars        = 2;
			rc.vc_hash         = 55;
			rc.initial_clauses = {
				{1u, {2u, 2u}},  // duplicate literal -> logically unit `{+v1}`!
				{2u, {3u, 3u}},  // duplicate literal -> logically unit `{-v1}`!
			};
			rc.steps = {{false, 3u, {}, {1u, 2u}}};
			std::string err;
			EXPECT_TRUE(VerifyRupCertificate(rc, err)) << err;
		}

		// K8. Audit Stage-4 P1: Module-bound `.rhcert` replay + negative dropped-obligation &
		//     unrelated-premise checks!
		{
			const VerificationModule mod = build_ir(R"rhn(
i32 farkas_bound(i32 a, i32 b, i32 c, i32 d, i32 e)
requires a >= -1000 && a <= 1000
requires b >= -1000 && b <= 1000
requires c >= -1000 && c <= 1000
requires d >= -1000 && d <= 1000
requires e >= -1000 && e <= 1000
{
    if (a + b <= 100) {
        if (c - b <= 100) {
            if (d - c <= 100) {
                if (e - d <= 100) {
                    if (a - e <= 100) {
                        assert a <= 250;
                    }
                }
            }
        }
    }
    return a;
}
)rhn");
			ProofOptions popts;
			popts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(mod, popts);
			ASSERT_TRUE(pr.complete);
			ASSERT_TRUE(pr.kernel_result.ok);
			ASSERT_GE(pr.certificate.obligations.size(), 1u);

			const auto bytes = SerializeProofCertificate(pr.certificate);
			std::string err;
			auto loaded = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
			ASSERT_TRUE(loaded.has_value()) << err;
			EXPECT_TRUE(VerifyProofCertificate(mod, *loaded, strict).ok);

			// Drop one obligation -> module-bound replay MUST reject!
			ProofCertificate dropped = *loaded;
			dropped.obligations.pop_back();
			EXPECT_FALSE(VerifyProofCertificate(mod, dropped, strict).ok);

			// Substitute unrelated valid Farkas refutation on the Assert obligation ->
			// module-bound replay MUST reject!
			ProofCertificate swapped = *loaded;
			std::size_t      target_idx = swapped.obligations.size();
			for (std::size_t i = 0; i < swapped.obligations.size(); ++i)
			{
				if (swapped.obligations[i].kind == VerificationObligationKind::Assert)
				{
					target_idx = i;
					break;
				}
			}
			ASSERT_LT(target_idx, swapped.obligations.size());
			swapped.obligations[target_idx].witness.kind = ProofWitnessKind::FarkasTree;
			swapped.obligations[target_idx].witness.has_ir_bindings = true;
			swapped.obligations[target_idx].witness.ir_bindings = {
				{0u, KernelIrVarKind::Place, 0u},
			};
			swapped.obligations[target_idx].witness.farkas.vc_hash = 999;
			swapped.obligations[target_idx].witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, -1},
				KernelLinearConstraint{{{0u, -1}}, 0},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			swapped.obligations[target_idx].witness.farkas.nodes = {leaf};
			EXPECT_FALSE(VerifyProofCertificate(mod, swapped, strict).ok);
		}

		// K9. Symbolic loop-index element cache survives `s: [0,0] -> [0,N]` widening!
		{
			const VerificationModule mod = build_ir(R"rhn(
u32 loop_elem_guard(u32[] counts, const u64[] hashes, usize n, u64 key)
requires counts.len == 256 && hashes.len == 256 && n <= 256
{
    u32 res = 1;
    for (usize s = 0; s < n; s++)
    invariant s <= n && n <= 256
    decreases n - s {
        if (hashes[s] == key) {
            if (counts[s] < 1_000_000) {
                counts[s] += 1;
            }
            res = counts[s];
            break;
        }
    }
    return res;
}
)rhn");
			ProofOptions popts;
			const VerificationProofResult pr = ProveVerificationIR(mod, popts);
			EXPECT_TRUE(pr.complete);
			EXPECT_TRUE(pr.kernel_result.ok);
			EXPECT_GT(pr.kernel_result.interval_verified, 0u);
		}

		// K10. Audit Final P0 #K-F1: non-injective RUP `ir_bindings` (mapping independent bool
		//      params `a` and `d` to the SAME SAT `var_id = 0`) and `var_id = UINT32_MAX`
		//      overflow MUST be rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_rup_injective(bool a, bool b, bool c, bool d)
{
    if (a && b && c) {
        assert d;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;

			// Non-injective binding: Place 0 (`a`) and Place 3 (`d`) both map to var_id 0!
			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::RupProof;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, 0u},
                {0u, KernelIrVarKind::Place, 3u},
            };
			ob.witness.rup.num_vars        = 2;
			ob.witness.rup.vc_hash         = 501;
			ob.witness.rup.initial_clauses = {
				{1u, {2u}},  // +sat_var1 (claimed to be `a`)
				{2u, {3u}},  // -sat_var1 (claimed to be `!d`)
			};
			ob.witness.rup.steps = {{false, 3u, {}, {1u, 2u}}};
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "non-injective RUP SAT binding must be rejected";

			// Overflowing var_id (`UINT32_MAX` -> `1u + var_id == 0`, colliding with TRUE!)
			ob.witness.ir_bindings = {{std::numeric_limits<std::uint32_t>::max(),
			                           KernelIrVarKind::Place, 3u}};
			ob.witness.rup.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
			cert.obligations[0]            = ob;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "overflowing RUP var_id must be rejected";
		}

		// K11. Audit Final P0 #K-F2: `SmallDomainCheck` using cancelling terms `x - x - y <= -256`
		//      to forge box `y in [256, 256]` MUST NOT bypass Farkas provenance checking!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_small_domain(u8 x, u8 y)
{
    assert y == 0;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, 0u},  // x
                {1u, KernelIrVarKind::Place, 1u},  // y
            };
			ob.witness.farkas.vc_hash = 502;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{1u, 1}}, 255},                           // legitimate y <= 255
				KernelLinearConstraint{{{0u, 1}, {0u, -1}, {1u, -1}}, -256},      // forged x - x - y <= -256
				KernelLinearConstraint{{{1u, 1}}, 256},                           // redundant y <= 256
			};
			KernelProofNode sd;
			sd.kind               = KernelProofNode::Kind::SmallDomainCheck;
			sd.small_domain_boxes = {{1u, KernelInterval{256, 256}}};
			ob.witness.farkas.nodes = {sd};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "cancelling-term SmallDomainCheck bound must require provenance";
		}

		// K12. Audit Final P0 #K-F3: single-survivor Boolean Phi refinement MUST invalidate
		//      places written in the merge block before `if (phi)` so stale predecessor facts
		//      (`x == 0`) never intersect with post-store (`x == 1`) into a fake contradiction!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_phi_single_survivor(bool c, bool v)
{
    u32 x = 0;
    bool flag = c && v;
    x = 1;
    if (flag) {
        assert false;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			ob.witness.farkas.vc_hash  = 503;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, 0},
				KernelLinearConstraint{{{0u, -1}}, -1},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
			ob.witness.farkas.nodes = {leaf};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "single-survivor Phi must not reimport stale pre-write place facts";
		}

		// K13. Audit Final P1 #K-F4: nested loop where outer iteration resets only `i = 0`
		//      (leaving `j` incremented) MUST NOT inject unsound `i == j` into the inner header!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_nested_cursors(u32 n)
requires n <= 10
{
    u32 i = 0;
    u32 j = 0;
    for (u32 outer = 0; outer < 2; outer++)
    decreases 2 - outer {
        i = 0;
        while (i < n && j < 20)
        decreases n - i {
            assert i == j;
            i += 1;
            j += 1;
        }
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			// Find places for `i` and `j`.
			std::uint32_t pi = 0;
			std::uint32_t pj = 0;
			for (std::uint32_t p = 0; p < fn.places.size(); ++p)
			{
				if (fn.places[p].symbol.IsValid()
				    && fn.places[p].symbol.value < fn.symbols.size())
				{
					const auto nm = mod.String(fn.symbols[fn.places[p].symbol.value].name);
					if (nm == "i")
						pi = p;
					else if (nm == "j")
						pj = p;
				}
			}
			ASSERT_NE(pi, pj);

			// Forge Farkas claiming `i - j <= 0` and `j - i <= 0` contradicting `i != j`.
			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, pi},
                {1u, KernelIrVarKind::Place, pj},
            };
			ob.witness.farkas.vc_hash = 504;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}, {1u, -1}}, 0},
				KernelLinearConstraint{{{1u, 1}, {0u, -1}}, 0},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}, {1u, -1}}, -1}},
					{KernelLinearConstraint{{{1u, 1}, {0u, -1}}, -1}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "non-inductive nested loop cursor equality must be rejected";
		}

		// K14. Audit Final P1 #K-F5: historical `Load(p)` before `p = false` MUST NOT alias
		//      current `Place(p)` in `VerifyRupProvenance`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_historical_load_rup(bool p)
{
    bool old_p = p;
    if (old_p) {
        p = false;
        assert p;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::RupProof;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, 0u}};
			ob.witness.rup.num_vars    = 2;
			ob.witness.rup.vc_hash     = 505;
			ob.witness.rup.initial_clauses = {
				{1u, {2u}},  // claimed from historical `old_p`
				{2u, {3u}},  // negated goal `!p`
			};
			ob.witness.rup.steps = {{false, 3u, {}, {1u, 2u}}};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "historical Load before Store must not alias current Place in RUP";
		}

		// K15. Audit Final P1 #K-F6: non-short-circuit shared-false Boolean Phi (`a ? (b ? r : false) : false`)
		//      MUST NOT drop outer condition `a` in `AddNegatedConditionConstraints`!
		{
			// Construct a minimal CFG with shared `b_false` entered from BOTH `B_a --False--> b_false`
			// and `B_b --False--> b_false`, while `B_b --True--> b_rhs` (producing `x > 0`), and
			// merge `M` has `phi = Phi(b_false -> false, b_rhs -> (x > 0))` followed by `assert phi;`
			// under assumptions `b == true` (`y == 1`) and `x == 1`, while `a` (`z == 0`) is false!
			VerificationModule mod = build_ir(R"rhn(
void bad_shared_false_phi(u32 a, u32 b, u32 x)
requires b == 1 && x == 1
{
    bool ok = (a == 1) ? ((b == 1) ? (x == 1) : false) : false;
    assert ok;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			// Find places for `b` and `x`.
			std::uint32_t pb = 0;
			std::uint32_t px = 0;
			for (std::uint32_t p = 0; p < fn.places.size(); ++p)
			{
				if (fn.places[p].symbol.IsValid()
				    && fn.places[p].symbol.value < fn.symbols.size())
				{
					const auto nm = mod.String(fn.symbols[fn.places[p].symbol.value].name);
					if (nm == "b")
						pb = p;
					else if (nm == "x")
						px = p;
				}
			}
			ASSERT_NE(pb, px);

			// Forged Farkas refuting only `b != 1 || x != 1` (dropping `a != 1`): MUST FAIL!
			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, pb},
                {1u, KernelIrVarKind::Place, px},
            };
			ob.witness.farkas.vc_hash = 506;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, 1},
				KernelLinearConstraint{{{0u, -1}}, -1},
				KernelLinearConstraint{{{1u, 1}}, 1},
				KernelLinearConstraint{{{1u, -1}}, -1},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}}, 0}},
					{KernelLinearConstraint{{{0u, -1}}, -2}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{1u, 1}, {4u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {4u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "non-short-circuit Boolean Phi must not drop outer condition";
		}

		// K16. Audit Re-Check P0: `out`-argument call (`WritePlace` effect) resetting one cursor
		//      inside a loop MUST disqualify `loop_cursors` equality `i == j`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void reset_u32(out u32 dst)
ensures dst == 0
{
    dst = 0;
}

void bad_out_call_cursor(u32 n)
requires n <= 10
{
    u32 i = 0;
    u32 j = 0;
    while (i < n && j < 20)
    decreases 20 - j {
        if (j == 2) {
            reset_u32(i);
        }
        assert i == j;
        i += 1;
        j += 1;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			std::uint32_t pi = 0;
			std::uint32_t pj = 0;
			for (std::uint32_t p = 0; p < fn.places.size(); ++p)
			{
				if (fn.places[p].symbol.IsValid()
				    && fn.places[p].symbol.value < fn.symbols.size())
				{
					const auto nm = mod.String(fn.symbols[fn.places[p].symbol.value].name);
					if (nm == "i")
						pi = p;
					else if (nm == "j")
						pj = p;
				}
			}
			ASSERT_NE(pi, pj);

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, pi},
                {1u, KernelIrVarKind::Place, pj},
            };
			ob.witness.farkas.vc_hash = 507;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}, {1u, -1}}, 0},
				KernelLinearConstraint{{{1u, 1}, {0u, -1}}, 0},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}, {1u, -1}}, -1}},
					{KernelLinearConstraint{{{1u, 1}, {0u, -1}}, -1}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			KernelVerifyOptions check_only = strict;
			check_only.check_ir_coverage   = false;
			EXPECT_FALSE(VerifyProofCertificate(mod, cert, check_only).ok)
				<< "out-argument WritePlace mutation inside loop must disqualify cursor equality";
		}

		// K17. Thread-count-independent `.rhcert` determinism: max_threads=1 and max_threads=4
		//      MUST emit byte-for-byte identical serialized proof certificates!
		{
			const VerificationModule mod = build_ir(R"rhn(
u32 f1(u32 a, u32 b) requires a < 100 && b < 100 { return a + b; }
u32 f2(u32 a, u32 b) requires a < 200 && b < 200 { return a + b; }
u32 f3(u32 a, u32 b) requires a < 300 && b < 300 { return a + b; }
u32 f4(u32 a, u32 b) requires a < 400 && b < 400 { return a + b; }
u32 f5(u32 a, u32 b) requires a < 500 && b < 500 { return a + b; }
)rhn");
			ProofOptions p1;
			p1.strict_kernel = true;
			p1.max_threads   = 1;
			ProofOptions p4  = p1;
			p4.max_threads   = 4;
			const auto r1    = ProveVerificationIR(mod, p1);
			const auto r4    = ProveVerificationIR(mod, p4);
			ASSERT_TRUE(r1.complete);
			ASSERT_TRUE(r4.complete);
			EXPECT_EQ(SerializeProofCertificate(r1.certificate),
			          SerializeProofCertificate(r4.certificate))
				<< "max_threads=1 and max_threads=4 must emit byte-identical .rhcert";
		}
	}

	TEST(RheniumProofKernel, VerifyCertCliMinimalTcbAndStatusOutputDistinction)
	{
		TempDirectory  temp;
		const fs::path ok_src   = temp.Path() / "vcert_ok.rhn";
		const fs::path ok_cert  = temp.Path() / "vcert_ok.rhcert";
		const fs::path dom_src  = temp.Path() / "vcert_dom.rhn";
		const fs::path dom_cert = temp.Path() / "vcert_dom.rhcert";

		WriteFile(ok_src, R"rhn(
module vcert.ok;

pub u32 bounded_sum(u32 a, u32 b)
requires a <= 10
requires b <= 20
ensures result <= 30
{
    assert 3 * a + 2 * b <= 70;
    return a + b;
}
)rhn");

		WriteFile(dom_src, R"rhn(
module vcert.dom;

void quantifier_proof() {
    assert forall (u32 k in 0..4) k < 4;
}
)rhn");

		// 1. `--help` documents `--minimal-tcb` and `--allow-prover-steps` (not `--strict`).
		{
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunVerifyCertCLI({"--help"}, out, err), 0);
			EXPECT_NE(out.str().find("--minimal-tcb"), std::string::npos) << out.str();
			EXPECT_NE(out.str().find("--allow-prover-steps"), std::string::npos) << out.str();
			EXPECT_EQ(out.str().find("--strict"), std::string::npos) << out.str();
		}

		// 2. Emit kernel-only `.rhcert` with `rheniumc --emit-certificate=...` (no `--minimal-tcb`
		//    required: strict kernel-only mode is automatic when emitting certificates!) and
		//    verify via `rhenium-verify-cert` (default, `--minimal-tcb`, `--strict-kernel`, `--strict`).
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--emit-certificate=" + ok_cert.string(),
						ok_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(ok_cert));
		}

		for (const std::vector<std::string>& args: std::vector<std::vector<std::string>>{
		         {ok_cert.string()},
		         {"--minimal-tcb", ok_cert.string()},
		         {"--strict-kernel", ok_cert.string()},
		         {"--strict", ok_cert.string()},
		     })
		{
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(RunVerifyCertCLI(args, out, err), 0) << err.str();
			EXPECT_NE(
				out.str().find("status: VERIFIED (kernel-only, 0 prover-trusted steps)\n"),
				std::string::npos
			) << out.str();
		}

		// 3. Emit a partial `.rhcert` containing DomainStep obligations via
		//    `--smt-solver=none --allow-prover-steps`:
		//    - `--smt-solver=none --emit-certificate=...` WITHOUT `--allow-prover-steps` MUST fail
		//    - default `rhenium-verify-cert` (and `--minimal-tcb`/`--strict-kernel`/`--strict`)
		//      exits 1 and prints REJECTED
		//    - `rhenium-verify-cert --allow-prover-steps` exits 0 and prints VERIFIED-PARTIAL
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--smt-solver=none",
						"--emit-certificate=" + dom_cert.string(),
						dom_src.string(),
					},
					in,
					out,
					err
				),
				1
			);
			EXPECT_NE(err.str().find("strict kernel mode rejects"), std::string::npos) << err.str();
		}

		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunCompilerCLI(
					{
						"--check",
						"--smt-solver=none",
						"--allow-prover-steps",
						"--emit-certificate=" + dom_cert.string(),
						dom_src.string(),
					},
					in,
					out,
					err
				),
				0
			) << err.str();
			ASSERT_TRUE(fs::exists(dom_cert));
		}

		for (const std::vector<std::string>& args: std::vector<std::vector<std::string>>{
		         {dom_cert.string()},
		         {"--minimal-tcb", dom_cert.string()},
		         {"--strict-kernel", dom_cert.string()},
		         {"--strict", dom_cert.string()},
		     })
		{
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(RunVerifyCertCLI(args, out, err), 1);
			EXPECT_NE(out.str().find("status: REJECTED\n"), std::string::npos) << out.str();
			EXPECT_NE(err.str().find("strict kernel mode rejects"), std::string::npos) << err.str();
		}

		{
			std::ostringstream out;
			std::ostringstream err;
			ASSERT_EQ(
				RunVerifyCertCLI({"--allow-prover-steps", dom_cert.string()}, out, err), 0
			) << err.str();
			EXPECT_NE(
				out.str().find("status: VERIFIED-PARTIAL (prover-trusted: "),
				std::string::npos
			) << out.str();
			EXPECT_NE(out.str().find(" abstract-interpretation steps)\n"), std::string::npos)
				<< out.str();
			EXPECT_EQ(out.str().find("status: VERIFIED ("), std::string::npos) << out.str();
			EXPECT_EQ(out.str().find("kernel-only"), std::string::npos) << out.str();
		}

		// 4. Contradictory strict + `--allow-prover-steps` flags fail with exit code 2 on both tools.
		{
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunVerifyCertCLI({"--minimal-tcb", "--allow-prover-steps", ok_cert.string()}, out, err),
				2
			);
			EXPECT_NE(err.str().find("cannot be combined"), std::string::npos) << err.str();
		}
		{
			std::istringstream in;
			std::ostringstream out;
			std::ostringstream err;
			EXPECT_EQ(
				RunCompilerCLI(
					{"--check", "--minimal-tcb", "--allow-prover-steps", ok_src.string()},
					in,
					out,
					err
				),
				2
			);
			EXPECT_NE(err.str().find("cannot be combined"), std::string::npos) << err.str();
		}
	}

	TEST(RheniumProofKernel, StrictKernelNewWitnessSoundnessRegressions)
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

		auto find_place = [](const VerificationModule&   mod,
		                     const VerificationFunction& fn,
		                     const char*                 name) -> std::uint32_t
		{
			for (std::uint32_t p = 0; p < fn.places.size(); ++p)
			{
				if (fn.places[p].symbol.IsValid()
				    && fn.places[p].symbol.value < fn.symbols.size()
				    && mod.String(fn.symbols[fn.places[p].symbol.value].name) == name)
					return p;
			}
			return ~0u;
		};

		KernelVerifyOptions strict;
		strict.strict_kernel     = true;
		strict.check_ir_coverage = false;

		// K18. Forged `ScaledAuxDef` / `scaled_div_rels`: without IR congruence `x + 2 ≡ 0 (mod 3)`,
		//      a witness claiming `3 * q == x + 2` (omitting remainder) MUST be rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
inline u32 scaled_div(u32 x)
requires x <= 1_000_000
{
    return ((x + 2) / 3) * 4;
}

void bad_scaled_div(u32 x)
requires x <= 1_000_000
{
    const u32 y = scaled_div(x);
    assert y == 0;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());
			const std::uint32_t px = find_place(mod, fn, "x");
			const std::uint32_t py = find_place(mod, fn, "y");
			ASSERT_NE(px, ~0u);
			ASSERT_NE(py, ~0u);

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, px},
                {1u, KernelIrVarKind::Place, py},
            };
			ob.witness.farkas.vc_hash = 601;
			// Forged exact divisibility: `3 * v2 == x + 2`, `y == 4 * v2`, `v2 <= 0`.
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{2u, 3}, {0u, -1}}, 2},
				KernelLinearConstraint{{{0u, 1}, {2u, -3}}, -2},
				KernelLinearConstraint{{{1u, 1}, {2u, -4}}, 0},
				KernelLinearConstraint{{{2u, 4}, {1u, -1}}, 0},
				KernelLinearConstraint{{{1u, 1}}, 0},
				KernelLinearConstraint{{{1u, -1}}, -1},
			};
			KernelProofNode leaf;
			leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf.farkas.multipliers = {{4u, 1}, {5u, 1}};
			ob.witness.farkas.nodes = {leaf};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "forged scaled-division witness without mod proof must be rejected";
		}

		// K19. Forged `GuardedElemEq` after region write: mutating `a[usize(idx)] = 999`
		//      MUST invalidate guarded element postcondition `idx < 0 || a[usize(idx)] == needle`!
		{
			const VerificationModule mod = build_ir(R"rhn(
i32 find_val(const u32[] a, u32 needle)
requires a.len <= 1024
ensures result >= -1 && result < i32(a.len)
ensures result < 0 || a[usize(result)] == needle
{
    for (usize i = 0; i < a.len; i += 1)
    invariant i <= a.len
    decreases a.len - i {
        if (a[i] == needle) {
            return i32(i);
        }
    }
    return -1;
}

void bad_stale_guarded_elem(u32[] a, u32 needle)
requires a.len == 4 && needle == 7
modifies a
{
    const i32 idx = find_val(a, needle);
    if (idx >= 0) {
        a[usize(idx)] = 999;
        assert a[usize(idx)] == needle;
    }
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			ValueId       load_elem;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Index)
					load_elem = fn.instructions[i].result;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_TRUE(load_elem.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Value, load_elem.value}};
			ob.witness.farkas.vc_hash  = 602;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, 7},
				KernelLinearConstraint{{{0u, -1}}, -7},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}}, 6}},
					{KernelLinearConstraint{{{0u, -1}}, -8}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "stale GuardedElemEq after array write must be rejected";
		}

		// K20. Forged multi-way disjunction dropping an arm (`a == 1 || a == 2 || a == 3`
		//      must NOT authorize 2-way split `a == 1 || a == 2` to prove `a <= 2`)!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_dropped_disj_arm(u32 a)
requires a == 1 || a == 2 || a == 3
{
    assert a <= 2;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());
			const std::uint32_t pa = find_place(mod, fn, "a");
			ASSERT_NE(pa, ~0u);

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Place, pa}};
			ob.witness.farkas.vc_hash  = 603;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, -3},  // negated goal `a >= 3`
			};
			// Forged 2-way disjunction dropping `a == 3`!
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}}, 1}},
					{KernelLinearConstraint{{{0u, 1}}, 2}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{0u, 1}, {1u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {1u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "2-way disjunction dropping third arm of 3-way disjunction must be rejected";
		}

		// K21. Forged `SpecCall` unfolding ignoring branch guard (`k == 0`) MUST be rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
spec u64 toy_spec(u32 n, u32 k)
requires k <= n
decreases n
{
    if (k == 0 || k == n) {
        return 1;
    }
    return toy_spec(n - 1, k - 1) + toy_spec(n - 1, k);
}

void bad_spec_unfold(u32 n, u32 k)
requires k <= n && n <= 10
{
    assert toy_spec(n, k) == 1;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			ValueId       spec_val;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::SpecCall)
					spec_val = fn.instructions[i].result;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_TRUE(spec_val.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {{0u, KernelIrVarKind::Value, spec_val.value}};
			ob.witness.farkas.vc_hash  = 604;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}}, 1},
				KernelLinearConstraint{{{0u, -1}}, -1},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{0u, 1}}, 0}},
					{KernelLinearConstraint{{{0u, -1}}, -2}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "forged SpecCall base-case unfolding without guard must be rejected";
		}

		// K22. Forged `Forall` `FarkasTree`:
		//      (a) forged `A: [] || B: [0 <= -1]` or ungrounded empty-branch split MUST be rejected;
		//      (b) stale McCarthy read-over-write after an intervening unknown-index write MUST
		//          be rejected!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_forall_splits(u32 idx)
requires idx < 4
{
    u32[4] a;
    a[0] = 1;
    assert forall (u32 c in 0 ..= 3) a[c] == 1;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			std::uint32_t c_place = ~0u;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Forall)
					c_place = fn.instructions[i].place.value;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_NE(c_place, ~0u);

			// (a1) Forged `A: [] || B: [0 <= -1]` empty-branch split!
			{
				ProofCertificate cert;
				cert.ir_hash = ComputeVerificationIRHash(mod);
				ObligationCertificate ob;
				ob.function_id             = fn.id;
				ob.block_id                = assert_bid;
				ob.instruction_id          = assert_iid;
				ob.kind                    = VerificationObligationKind::Assert;
				ob.witness.kind            = ProofWitnessKind::FarkasTree;
				ob.witness.has_ir_bindings = true;
				ob.witness.ir_bindings     = {
                    {0u, KernelIrVarKind::Place, c_place},
                    {1u, KernelIrVarKind::Aux, 0u},
                };
				ob.witness.farkas.vc_hash = 605;
				ob.witness.farkas.base_constraints = {
					KernelLinearConstraint{{{0u, -1}}, 0},
					KernelLinearConstraint{{{0u, 1}}, 3},
				};
				ob.witness.farkas.disjunctions = {
					{{}, {KernelLinearConstraint{{}, -1}}},
					{
						{KernelLinearConstraint{{{0u, 1}}, -1}},
						{KernelLinearConstraint{{{0u, -1}}, -1}},
					},
				};
				KernelProofNode bad_leaf;
				bad_leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				bad_leaf.farkas.multipliers = {{2u, 1}};
				KernelProofNode root;
				root.kind              = KernelProofNode::Kind::DisjunctionSplit;
				root.disjunction_index = 0;
				root.left_child        = 1;
				root.right_child       = 1;
				ob.witness.farkas.nodes = {root, bad_leaf};
				cert.obligations.push_back(ob);

				EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
					<< "forged A:[] || B:[0<=-1] Forall split must be rejected";
			}

			// (a2) Forged `A: [] || B: [elem == 1]` where `A` does NOT actually refute `c != 0`!
			{
				ProofCertificate cert;
				cert.ir_hash = ComputeVerificationIRHash(mod);
				ObligationCertificate ob;
				ob.function_id             = fn.id;
				ob.block_id                = assert_bid;
				ob.instruction_id          = assert_iid;
				ob.kind                    = VerificationObligationKind::Assert;
				ob.witness.kind            = ProofWitnessKind::FarkasTree;
				ob.witness.has_ir_bindings = true;
				ob.witness.ir_bindings     = {
                    {0u, KernelIrVarKind::Place, c_place},
                    {1u, KernelIrVarKind::Aux, 0u},
                };
				ob.witness.farkas.vc_hash = 606;
				ob.witness.farkas.base_constraints = {
					KernelLinearConstraint{{{0u, -1}}, 0},
					KernelLinearConstraint{{{0u, 1}}, 3},
					KernelLinearConstraint{{{1u, 1}}, 1},
					KernelLinearConstraint{{{1u, -1}}, -1},
				};
				ob.witness.farkas.disjunctions = {
					{
						{KernelLinearConstraint{{{1u, 1}}, 0}},
						{KernelLinearConstraint{{{1u, -1}}, -2}},
					},
				};
				KernelProofNode l0;
				l0.kind               = KernelProofNode::Kind::FarkasLeaf;
				l0.farkas.multipliers = {{3u, 1}, {4u, 1}};
				KernelProofNode l1;
				l1.kind               = KernelProofNode::Kind::FarkasLeaf;
				l1.farkas.multipliers = {{2u, 1}, {4u, 1}};
				KernelProofNode root;
				root.kind              = KernelProofNode::Kind::DisjunctionSplit;
				root.disjunction_index = 0;
				root.left_child        = 1;
				root.right_child       = 2;
				ob.witness.farkas.nodes = {root, l0, l1};
				cert.obligations.push_back(ob);

				EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
					<< "unconditional elem == 1 outside write index must be rejected";
			}
		}

		// K22b. Stale McCarthy read-over-write after intervening write at unknown index `idx`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_stale_mccarthy(u32 idx)
requires idx < 4
{
    u32[4] a;
    a[0] = 1;
    a[usize(idx)] = 2;
    assert forall (u32 c in 0 ..= 0) a[c] == 1;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			std::uint32_t c_place = ~0u;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Forall)
					c_place = fn.instructions[i].place.value;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_NE(c_place, ~0u);

			// Forge `A: [] || B: [elem == 1]` trying to reuse pre-mutation `a[0] = 1`!
			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, c_place},
                {1u, KernelIrVarKind::Aux, 0u},
            };
			ob.witness.farkas.vc_hash = 607;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 0},
			};
			ob.witness.farkas.disjunctions = {
				{
					{},
					{
						KernelLinearConstraint{{{1u, 1}}, 1},
						KernelLinearConstraint{{{1u, -1}}, -1},
					},
				},
				{
					{KernelLinearConstraint{{{0u, 1}}, -1}},
					{KernelLinearConstraint{{{0u, -1}}, -1}},
				},
				{
					{KernelLinearConstraint{{{1u, 1}}, 0}},
					{KernelLinearConstraint{{{1u, -1}}, -2}},
				},
			};
			// Left branch of d[0] (`A: []`): splits d[1] (`c < 0 || c > 0`), both contradict `0 <= c <= 0`.
			KernelProofNode l_lt;
			l_lt.kind               = KernelProofNode::Kind::FarkasLeaf;
			l_lt.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode l_gt;
			l_gt.kind               = KernelProofNode::Kind::FarkasLeaf;
			l_gt.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode split_c;
			split_c.kind              = KernelProofNode::Kind::DisjunctionSplit;
			split_c.disjunction_index = 1;
			split_c.left_child        = 2;
			split_c.right_child       = 3;
			// Right branch of d[0] (`B: [elem == 1]`): splits d[2] (`elem < 1 || elem > 1`),
			// contradicting `elem <= 1` (cid 2) and `-elem <= -1` (cid 3).
			KernelProofNode r_lt;
			r_lt.kind               = KernelProofNode::Kind::FarkasLeaf;
			r_lt.farkas.multipliers = {{3u, 1}, {4u, 1}};
			KernelProofNode r_gt;
			r_gt.kind               = KernelProofNode::Kind::FarkasLeaf;
			r_gt.farkas.multipliers = {{2u, 1}, {4u, 1}};
			KernelProofNode split_e;
			split_e.kind              = KernelProofNode::Kind::DisjunctionSplit;
			split_e.disjunction_index = 2;
			split_e.left_child        = 5;
			split_e.right_child       = 6;
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 4;
			ob.witness.farkas.nodes = {root, split_c, l_lt, l_gt, split_e, r_lt, r_gt};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "stale McCarthy write after intervening a[idx] = 2 must be rejected";
		}

		// K23. Forged float NaN & symbolic pure-function requires RUP witnesses MUST be rejected!
		{
			// (a) Unconstrained `float64 x`: `assert x == x` is FALSE for NaN!
			const VerificationModule fmod = build_ir(R"rhn(
void bad_nan_eq(float64 x)
{
    assert x == x;
}
)rhn");
			ASSERT_EQ(fmod.functions.size(), 1u);
			const auto&   ffn = fmod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < ffn.instructions.size(); ++i)
				if (ffn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = ffn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(fmod);
			ObligationCertificate ob;
			ob.function_id                 = ffn.id;
			ob.block_id                    = assert_bid;
			ob.instruction_id              = assert_iid;
			ob.kind                        = VerificationObligationKind::Assert;
			ob.witness.kind                = ProofWitnessKind::RupProof;
			ob.witness.has_ir_bindings     = true;
			ob.witness.rup.num_vars        = 1;
			ob.witness.rup.vc_hash         = 608;
			ob.witness.rup.initial_clauses = {{1u, {}}};
			ob.witness.rup.steps           = {};
			cert.obligations.push_back(ob);
			EXPECT_FALSE(VerifyProofCertificate(fmod, cert, strict).ok)
				<< "forged empty-clause RUP for NaN-possible `x == x` must be rejected";

			// (b) Symbolic call to pure function: `requires pure_double(x) <= 10` for unconstrained `x`!
			const VerificationModule cmod = build_ir(R"rhn(
u32 pure_double(u32 x)
requires x <= 100
{
    return x + x;
}

void needs_small(u32 x)
requires x <= 100
requires pure_double(x) <= 10
{
    _ = x;
}

void bad_sym_requires(u32 x)
requires x <= 100
{
    needs_small(x);
}
)rhn");
			ASSERT_EQ(cmod.functions.size(), 3u);
			const auto&   cfn = cmod.functions[2];
			InstructionId call_iid;
			BlockId       call_bid;
			for (std::uint32_t i = 0; i < cfn.instructions.size(); ++i)
				if (cfn.instructions[i].operation == VerificationOperation::Call)
				{
					call_iid = InstructionId{i};
					call_bid = cfn.instructions[i].block;
				}
			ASSERT_TRUE(call_iid.IsValid());

			ProofCertificate ccert;
			ccert.ir_hash = ComputeVerificationIRHash(cmod);
			ObligationCertificate cob;
			cob.function_id                 = cfn.id;
			cob.block_id                    = call_bid;
			cob.instruction_id              = call_iid;
			cob.kind                        = VerificationObligationKind::RequiresClause;
			cob.clause_index                = 1;  // `pure_double(x) <= 10`
			cob.witness.kind                = ProofWitnessKind::RupProof;
			cob.witness.has_ir_bindings     = true;
			cob.witness.rup.num_vars        = 1;
			cob.witness.rup.vc_hash         = 609;
			cob.witness.rup.initial_clauses = {{1u, {}}};
			cob.witness.rup.steps           = {};
			ccert.obligations.push_back(cob);
			EXPECT_FALSE(VerifyProofCertificate(cmod, ccert, strict).ok)
				<< "forged constant-eval RUP on symbolic pure-function requires must be rejected";
		}

		// K24. Positive end-to-end strict check on McCarthy Forall + pure constant requires +
		//      v5 256-bit SHA-256 round-trip + standalone strict verification!
		{
			const VerificationModule mod = build_ir(R"rhn(
u32 pure_inc(u32 x)
requires x <= 100
{
    return x + 1;
}

void use_inc(u32 x)
requires x <= 100
requires pure_inc(x) <= 10
{
    _ = x;
}

void good_strict_bundle(u32 n)
requires n <= 4
{
    use_inc(5);
    u32[n + 1] a;
    a[0] = 1;
    assert forall (u32 c in 0 ..= n) a[c] == (c <= 0 ? 1 : 0);
}
)rhn");
			ProofOptions popts;
			popts.strict_kernel = true;
			const VerificationProofResult pr = ProveVerificationIR(mod, popts);
			ASSERT_TRUE(pr.complete);
			ASSERT_TRUE(pr.kernel_result.ok);
			ASSERT_GT(pr.certificate.obligations.size(), 0u);
			EXPECT_EQ(pr.kernel_result.domain_step_accepted, 0u);
			EXPECT_EQ(pr.kernel_result.constant_verified, 0u);

			const auto bytes = SerializeProofCertificate(pr.certificate);
			std::string err;
			const auto  loaded = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
			ASSERT_TRUE(loaded.has_value()) << err;
			EXPECT_EQ(loaded->format_version, kProofCertificateVersion);
			EXPECT_EQ(loaded->ir_hash, ComputeVerificationIRHash(mod));
			KernelVerifyOptions full_strict = strict;
			full_strict.check_ir_coverage   = true;
			EXPECT_TRUE(VerifyProofCertificate(mod, *loaded, full_strict).ok);
			EXPECT_TRUE(VerifyStandaloneCertificate(*loaded, full_strict).ok);
		}

		// K25. Audit P0 #1: singleton-range quantified equality `forall (c in 0..=0) a[1] == 1`
		//      MUST NOT emit `(c == 0) => a[c] == 1` and turn a true fact about `a[1]` into a false
		//      fact about `a[0]`!
		{
			const VerificationModule mod = build_ir(R"rhn(
void bad_singleton_a1_to_a0(const u32[] a)
requires a.len == 2
requires forall (u32 c in 0 ..= 0) a[1] == 1
{
    assert forall (u32 c in 0 ..= 0) a[c] == 1;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 1u);
			const auto&   fn = mod.functions[0];
			InstructionId assert_iid;
			BlockId       assert_bid;
			std::uint32_t c_place = ~0u;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Forall)
					c_place = fn.instructions[i].place.value;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_NE(c_place, ~0u);

			// Forge `A: [] || B: [elem == 1]` trying to fire the singleton `c == 0 => a[c] == 1` rule!
			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, c_place},
                {1u, KernelIrVarKind::Aux, 0u},
            };
			ob.witness.farkas.vc_hash = 625;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 0},
			};
			ob.witness.farkas.disjunctions = {
				{
					{},
					{
						KernelLinearConstraint{{{1u, 1}}, 1},
						KernelLinearConstraint{{{1u, -1}}, -1},
					},
				},
				{
					{KernelLinearConstraint{{{0u, 1}}, -1}},
					{KernelLinearConstraint{{{0u, -1}}, -1}},
				},
				{
					{KernelLinearConstraint{{{1u, 1}}, 0}},
					{KernelLinearConstraint{{{1u, -1}}, -2}},
				},
			};
			KernelProofNode l_lt;
			l_lt.kind               = KernelProofNode::Kind::FarkasLeaf;
			l_lt.farkas.multipliers = {{0u, 1}, {2u, 1}};
			KernelProofNode l_gt;
			l_gt.kind               = KernelProofNode::Kind::FarkasLeaf;
			l_gt.farkas.multipliers = {{1u, 1}, {2u, 1}};
			KernelProofNode split_c;
			split_c.kind              = KernelProofNode::Kind::DisjunctionSplit;
			split_c.disjunction_index = 1;
			split_c.left_child        = 2;
			split_c.right_child       = 3;
			KernelProofNode r_lt;
			r_lt.kind               = KernelProofNode::Kind::FarkasLeaf;
			r_lt.farkas.multipliers = {{3u, 1}, {4u, 1}};
			KernelProofNode r_gt;
			r_gt.kind               = KernelProofNode::Kind::FarkasLeaf;
			r_gt.farkas.multipliers = {{2u, 1}, {4u, 1}};
			KernelProofNode split_e;
			split_e.kind              = KernelProofNode::Kind::DisjunctionSplit;
			split_e.disjunction_index = 2;
			split_e.left_child        = 5;
			split_e.right_child       = 6;
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 4;
			ob.witness.farkas.nodes = {root, split_c, l_lt, l_gt, split_e, r_lt, r_gt};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "singleton forall on a[1] must never synthesize equality on a[0]";
		}

		// K26. Audit P0 #2: two separate mutating calls MUST receive distinct array versions
		//      so a `forall` fact established after call #1 NEVER survives call #2!
		{
			const VerificationModule mod = build_ir(R"rhn(
void clobber(u32[] a)
requires a.len == 4
modifies a
{
    a[0] = 99;
}

void bad_two_mut_calls(u32[] a)
requires a.len == 4
modifies a
{
    clobber(a);
    assert forall (u32 c in 0 ..= 3) a[c] == 1;
    clobber(a);
    assert forall (u32 c in 0 ..= 3) a[c] == 1;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			std::uint32_t c_place = ~0u;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
			{
				if (fn.instructions[i].operation == VerificationOperation::Forall)
					c_place = fn.instructions[i].place.value;
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					// Take the SECOND `assert forall` (after the second `clobber(a)`).
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid.IsValid());
			ASSERT_NE(c_place, ~0u);

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, c_place},
                {1u, KernelIrVarKind::Aux, 0u},
            };
			ob.witness.farkas.vc_hash = 626;
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 3},
				KernelLinearConstraint{{{1u, 1}}, 1},
				KernelLinearConstraint{{{1u, -1}}, -1},
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{1u, 1}}, 0}},
					{KernelLinearConstraint{{{1u, -1}}, -2}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{3u, 1}, {4u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{2u, 1}, {4u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "second mutating call must invalidate prior forall array version";
		}

		// K27. Audit P0 #3: two `scaled_div` calls MUST NOT share the same unbound quotient
		//      variable `v_q` (`4*v_q == r1` and `4*v_q == r2` must NOT prove `r1 == r2`)!
		{
			const VerificationModule mod = build_ir(R"rhn(
inline u32 scaled_div2(u32 x)
requires x <= 1_000_000
{
    return ((x + 2) / 3) * 4;
}

void bad_shared_quot(u32 x1, u32 x2)
requires x1 <= 1_000_000 && x2 <= 1_000_000
{
    const u32 r1 = scaled_div2(x1);
    const u32 r2 = scaled_div2(x2);
    assert r1 == r2;
}
)rhn");
			ASSERT_EQ(mod.functions.size(), 2u);
			const auto&   fn = mod.functions[1];
			InstructionId assert_iid;
			BlockId       assert_bid;
			for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
				if (fn.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid = InstructionId{i};
					assert_bid = fn.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid.IsValid());
			const std::uint32_t px1 = find_place(mod, fn, "x1");
			const std::uint32_t px2 = find_place(mod, fn, "x2");
			const std::uint32_t pr1 = find_place(mod, fn, "r1");
			const std::uint32_t pr2 = find_place(mod, fn, "r2");
			ASSERT_NE(px1, ~0u);
			ASSERT_NE(px2, ~0u);
			ASSERT_NE(pr1, ~0u);
			ASSERT_NE(pr2, ~0u);

			ProofCertificate cert;
			cert.ir_hash = ComputeVerificationIRHash(mod);
			ObligationCertificate ob;
			ob.function_id             = fn.id;
			ob.block_id                = assert_bid;
			ob.instruction_id          = assert_iid;
			ob.kind                    = VerificationObligationKind::Assert;
			ob.witness.kind            = ProofWitnessKind::FarkasTree;
			ob.witness.has_ir_bindings = true;
			ob.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, px1},
                {1u, KernelIrVarKind::Place, px2},
                {2u, KernelIrVarKind::Place, pr1},
                {3u, KernelIrVarKind::Place, pr2},
            };
			ob.witness.farkas.vc_hash = 627;
			// Both `4*v99 == r1` and `4*v99 == r2` reuse the SAME unbound `v99`!
			ob.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{99u, 4}, {2u, -1}}, 0},  // 0: 4*v99 - r1 <= 0
				KernelLinearConstraint{{{2u, 1}, {99u, -4}}, 0},  // 1: r1 - 4*v99 <= 0
				KernelLinearConstraint{{{99u, 4}, {3u, -1}}, 0},  // 2: 4*v99 - r2 <= 0
				KernelLinearConstraint{{{3u, 1}, {99u, -4}}, 0},  // 3: r2 - 4*v99 <= 0
			};
			ob.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{2u, 1}, {3u, -1}}, -1}},  // r1 - r2 <= -1
					{KernelLinearConstraint{{{3u, 1}, {2u, -1}}, -1}},  // r2 - r1 <= -1
				},
			};
			// Left branch (`r1 - r2 <= -1`): `(4*v99 - r1) + (r2 - 4*v99) + (r1 - r2) <= -1`
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{0u, 1}, {3u, 1}, {4u, 1}};
			// Right branch (`r2 - r1 <= -1`): `(r1 - 4*v99) + (4*v99 - r2) + (r2 - r1) <= -1`
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{1u, 1}, {2u, 1}, {4u, 1}};
			KernelProofNode root;
			root.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root.disjunction_index = 0;
			root.left_child        = 1;
			root.right_child       = 2;
			ob.witness.farkas.nodes = {root, l0, l1};
			cert.obligations.push_back(ob);

			EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
				<< "shared quotient variable across two scaled_div calls must be rejected";
		}

		// K28. Audit P0 #4: parameter-mutating 2-arm helper MUST NOT emit min/max summary,
		//      and `spec` function with unsatisfied `requires` MUST NOT unfold `ensures`!
		{
			// (a) `bad_mut(a, b)` mutates `a = 999` on the `a < b` return path!
			const VerificationModule mod1 = build_ir(R"rhn(
u32 bad_mut_min(u32 a, u32 b)
{
    if (a < b) {
        a = 999;
        return a;
    }
    return b;
}

void bad_caller(u32 a, u32 b)
requires a <= 10 && b <= 20
{
    const u32 m = bad_mut_min(a, b);
    assert m <= a;
}
)rhn");
			ASSERT_EQ(mod1.functions.size(), 2u);
			const auto&   fn1 = mod1.functions[1];
			InstructionId assert_iid1;
			BlockId       assert_bid1;
			for (std::uint32_t i = 0; i < fn1.instructions.size(); ++i)
				if (fn1.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid1 = InstructionId{i};
					assert_bid1 = fn1.instructions[i].block;
				}
			ASSERT_TRUE(assert_iid1.IsValid());
			const std::uint32_t pa = find_place(mod1, fn1, "a");
			const std::uint32_t pm = find_place(mod1, fn1, "m");
			ASSERT_NE(pa, ~0u);
			ASSERT_NE(pm, ~0u);

			ProofCertificate cert1;
			cert1.ir_hash = ComputeVerificationIRHash(mod1);
			ObligationCertificate ob1;
			ob1.function_id             = fn1.id;
			ob1.block_id                = assert_bid1;
			ob1.instruction_id          = assert_iid1;
			ob1.kind                    = VerificationObligationKind::Assert;
			ob1.witness.kind            = ProofWitnessKind::FarkasTree;
			ob1.witness.has_ir_bindings = true;
			ob1.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, pm},
                {1u, KernelIrVarKind::Place, pa},
            };
			ob1.witness.farkas.vc_hash = 628;
			ob1.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, 1}, {1u, -1}}, 0},   // forged `m <= a`
				KernelLinearConstraint{{{1u, 1}, {0u, -1}}, -1},  // negated goal `m > a`
			};
			KernelProofNode leaf1;
			leaf1.kind               = KernelProofNode::Kind::FarkasLeaf;
			leaf1.farkas.multipliers = {{0u, 1}, {1u, 1}};
			ob1.witness.farkas.nodes = {leaf1};
			cert1.obligations.push_back(ob1);
			EXPECT_FALSE(VerifyProofCertificate(mod1, cert1, strict).ok)
				<< "mutating 2-arm helper must not emit false min summary";

			// (b) `spec` function with unsatisfied `requires x == 0` MUST NOT unfold `ensures result == 1`
			//     inside `Forall` (`UnfoldSpecTerm` / `CollectGuardedSpecBaseCases`)!
			const VerificationModule mod2 = build_ir(R"rhn(
spec u64 req_zero_spec(u32 x)
requires x == 0
ensures result == 1
{
    return x == 0 ? 1 : 0;
}

void bad_req_spec_caller()
{
    assert forall (u32 c in 0 ..= 3) req_zero_spec(c) == 1;
}
)rhn");
			ASSERT_EQ(mod2.functions.size(), 2u);
			const auto&   fn2 = mod2.functions[1];
			InstructionId assert_iid2;
			BlockId       assert_bid2;
			std::uint32_t c_place2 = ~0u;
			for (std::uint32_t i = 0; i < fn2.instructions.size(); ++i)
			{
				if (fn2.instructions[i].operation == VerificationOperation::Forall)
					c_place2 = fn2.instructions[i].place.value;
				if (fn2.instructions[i].operation == VerificationOperation::Assert)
				{
					assert_iid2 = InstructionId{i};
					assert_bid2 = fn2.instructions[i].block;
				}
			}
			ASSERT_TRUE(assert_iid2.IsValid());
			ASSERT_NE(c_place2, ~0u);

			ProofCertificate cert2;
			cert2.ir_hash = ComputeVerificationIRHash(mod2);
			ObligationCertificate ob2;
			ob2.function_id             = fn2.id;
			ob2.block_id                = assert_bid2;
			ob2.instruction_id          = assert_iid2;
			ob2.kind                    = VerificationObligationKind::Assert;
			ob2.witness.kind            = ProofWitnessKind::FarkasTree;
			ob2.witness.has_ir_bindings = true;
			ob2.witness.ir_bindings     = {
                {0u, KernelIrVarKind::Place, c_place2},
                {1u, KernelIrVarKind::Aux, 0u},
            };
			ob2.witness.farkas.vc_hash = 629;
			ob2.witness.farkas.base_constraints = {
				KernelLinearConstraint{{{0u, -1}}, 0},
				KernelLinearConstraint{{{0u, 1}}, 3},
				KernelLinearConstraint{{{1u, 1}}, 1},
				KernelLinearConstraint{{{1u, -1}}, -1},
			};
			ob2.witness.farkas.disjunctions = {
				{
					{KernelLinearConstraint{{{1u, 1}}, 0}},
					{KernelLinearConstraint{{{1u, -1}}, -2}},
				},
			};
			KernelProofNode l0;
			l0.kind               = KernelProofNode::Kind::FarkasLeaf;
			l0.farkas.multipliers = {{3u, 1}, {4u, 1}};
			KernelProofNode l1;
			l1.kind               = KernelProofNode::Kind::FarkasLeaf;
			l1.farkas.multipliers = {{2u, 1}, {4u, 1}};
			KernelProofNode root2;
			root2.kind              = KernelProofNode::Kind::DisjunctionSplit;
			root2.disjunction_index = 0;
			root2.left_child        = 1;
			root2.right_child       = 2;
			ob2.witness.farkas.nodes = {root2, l0, l1};
			cert2.obligations.push_back(ob2);
			EXPECT_FALSE(VerifyProofCertificate(mod2, cert2, strict).ok)
				<< "spec function with unsatisfied requires must not unfold ensures or body";
		}
	}

	TEST(RheniumProofKernel, MinimalTcbThreeMinimizedRegressionsPassWithZeroDomainStepsAndSoundNegatives)
	{
		auto prove_strict = [](const std::string& src) -> SemanticModel
		{
			ParseResult parsed = Parser(src).ParseModule();
			EXPECT_FALSE(HasErrors(parsed.diagnostics));
			SemanticModel sem = TypeChecker().Check(*parsed.module);
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			ProofOptions opts;
			opts.strict_kernel = true;
			Prover().Prove(*parsed.module, sem, opts);
			return sem;
		};

		// (a) Scaled-division Farkas witness provenance: `n + (n / 16384) * 5 + 64` (and general divisors > 1024).
		{
			const SemanticModel sem = prove_strict(R"rhn(
module scaled_div_minimal_tcb;

pub usize bound(usize n)
requires n <= 33_554_432
ensures result >= n + 64
ensures result <= 67_108_864
{
    return n + (n / 16384) * 5 + 64;
}

pub usize general_div(usize n)
requires n <= 100_000_000
ensures result <= 100_005_000
{
    return n + (n / 65536) * 3 + 12;
}
)rhn");
			EXPECT_FALSE(HasErrors(sem.diagnostics));
			EXPECT_TRUE(sem.proof_complete);
			EXPECT_TRUE(sem.kernel_result.ok);
			EXPECT_EQ(sem.kernel_result.domain_step_present, 0u);
			EXPECT_EQ(sem.kernel_result.constant_verified, 0u);
		}

		// (b) Bounds-checked indexing inside `wrapping` blocks (`src[pos + 2]`):
		//     positive when `pos + 2` provably fits `usize` without wrapping,
		//     negative when `pos + 2` CAN wrap past `usize` max!
		{
			const SemanticModel ok_sem = prove_strict(R"rhn(
module wrap_index_ok;

pub u32 hash3(const u8[] src, usize pos, u32 h)
requires src.len <= 33_554_432
requires pos < src.len
requires pos + 2 < src.len
{
    u32 res = 0;
    wrapping {
        res = ((h << 5) ^ u32(src[pos + 2])) & 32767;
    }
    return res;
}
)rhn");
			EXPECT_FALSE(HasErrors(ok_sem.diagnostics));
			EXPECT_TRUE(ok_sem.proof_complete);
			EXPECT_TRUE(ok_sem.kernel_result.ok);
			EXPECT_EQ(ok_sem.kernel_result.domain_step_present, 0u);
			EXPECT_EQ(ok_sem.kernel_result.constant_verified, 0u);

			// Negative soundness check: inside `wrapping`, if `pos` is unconstrained `usize`,
			// `pos + 2` can wrap to 0 or 1, and `src[pos + 2]` MUST be rejected when `src.len` may be 0 or 1!
			const SemanticModel bad_sem = prove_strict(R"rhn(
module wrap_index_bad;

pub u8 bad_wrap_idx(const u8[] src, usize pos)
requires src.len >= 1
{
    u8 res = 0;
    wrapping {
        res = src[pos + 2];
    }
    return res;
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_sem.diagnostics));
			EXPECT_FALSE(bad_sem.proof_complete);
		}

		// (c) Negated boolean path guard `if (!has_prev) { return cur[i]; } return prev[i];`
		//     discharging `!has_prev || prev.len == cur.len` at `--minimal-tcb` without
		//     spurious unreachable counterexample `has_prev = false`.
		{
			const SemanticModel ok_sem = prove_strict(R"rhn(
module neg_bool_guard_ok;

pub u8 pick(const u8[] cur, const u8[] prev, bool has_prev, usize i)
requires i < cur.len
requires !has_prev || prev.len == cur.len
{
    if (!has_prev) {
        return cur[i];
    }
    return prev[i];
}
)rhn");
			EXPECT_FALSE(HasErrors(ok_sem.diagnostics));
			EXPECT_TRUE(ok_sem.proof_complete);
			EXPECT_TRUE(ok_sem.kernel_result.ok);
			EXPECT_EQ(ok_sem.kernel_result.domain_step_present, 0u);
			EXPECT_EQ(ok_sem.kernel_result.constant_verified, 0u);

			// Negative soundness check: without `!has_prev || prev.len == cur.len`, `prev[i]`
			// MUST still be rejected, and any counterexample MUST NOT report `has_prev = false`!
			const SemanticModel bad_sem = prove_strict(R"rhn(
module neg_bool_guard_bad;

pub u8 pick_bad(const u8[] cur, const u8[] prev, bool has_prev, usize i)
requires i < cur.len
{
    if (!has_prev) {
        return cur[i];
    }
    return prev[i];
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_sem.diagnostics));
			EXPECT_FALSE(bad_sem.proof_complete);
			for (const Diagnostic& d: bad_sem.diagnostics)
				EXPECT_EQ(d.detail.find("has_prev = false"), std::string::npos) << d.detail;
		}

		// (d) Soundness regression (B2): `Convert` to/from `bool` MUST NEVER be stripped in
		//     `EvalCalleeBool`, `EvalCalleeExprIv`, `WrappingInstIsExact`, or small-domain `Eval`
		//     — BOTH fresh prover AND standalone strict `VerifyProofCertificate` with a forged
		//     transplanted certificate MUST reject `usize(bool(2)) == 2`!
		{
			const SemanticModel bad_bool_cast = prove_strict(R"rhn(
module bool_convert_soundness;

void need_match(const u8[] data, usize n)
requires usize(bool(n)) == data.len
{}

pub void bad_caller(const u8[] data, usize n)
requires n == data.len
{
    need_match(data, n);
}
)rhn");
			EXPECT_TRUE(HasErrors(bad_bool_cast.diagnostics));
			EXPECT_FALSE(bad_bool_cast.proof_complete);

			// Direct kernel replay forgery test (Bool-to-int Convert must not be stripped):
			// Transplant valid certificate from `need(1)` onto `need(0..3)` — kernel MUST
			// accept ONLY `n == 0` and `n == 1`, and REJECT `n == 2` and `n == 3`!
			auto build_need_ir = [](int n) -> VerificationModule
			{
				const std::string src =
					"void need(usize n) requires usize(bool(n)) == n {}\n"
					"pub void test() { need(" + std::to_string(n) + "); }\n";
				ParseResult p = Parser(src).ParseModule();
				EXPECT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				EXPECT_FALSE(HasErrors(s.diagnostics));
				return BuildVerificationIR(*p.module, s).module;
			};
			ProofOptions po;
			po.strict_kernel = true;
			KernelVerifyOptions ko;
			ko.strict_kernel     = true;
			ko.check_ir_coverage = true;

			const VerificationModule      m1   = build_need_ir(1);
			const VerificationProofResult pr1  = ProveVerificationIR(m1, po);
			ASSERT_TRUE(pr1.complete);
			ASSERT_TRUE(pr1.kernel_result.ok);

			for (int n = 0; n < 4; ++n)
			{
				const VerificationModule      mn   = build_need_ir(n);
				const VerificationProofResult fr   = ProveVerificationIR(mn, po);
				ProofCertificate              cert = pr1.certificate;
				cert.ir_hash                       = ComputeVerificationIRHash(mn);
				const KernelVerifyResult kr = VerifyProofCertificate(mn, cert, ko);
				const bool               ok = (static_cast<std::size_t>(n != 0) == static_cast<std::size_t>(n));
				EXPECT_EQ(fr.complete, ok) << "fresh prover mismatch for n=" << n;
				EXPECT_EQ(kr.ok, ok) << "strict kernel replay mismatch for n=" << n;
			}

			// Direct strict replay test for `ApplyCalleeEnsuresCond::is_ret`:
			// `ensures usize(bool(result)) <= 1` MUST NOT constrain integer `result` to `[0, 1]`!
			{
				const std::string bad_post_src = R"rhn(
module bool_ensures_soundness;
u32 ret_big()
ensures usize(bool(result)) <= 1
{
    return 100;
}
pub u32 bad_caller() {
    const u32 r = ret_big();
    assert r <= 1;
    return r;
}
)rhn";
				const SemanticModel sem_bad = prove_strict(bad_post_src);
				EXPECT_TRUE(HasErrors(sem_bad.diagnostics));
				EXPECT_FALSE(sem_bad.proof_complete);

				// Also test direct strict kernel replay with a REAL valid `FarkasTree`
				// witness asserting `r <= 1` (with `check_ir_coverage = false` so rejection
				// specifically proves `ApplyCalleeEnsuresCond` did NOT entail `r <= 1`!).
				ParseResult p = Parser(bad_post_src).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics));
				const VerificationModule mod = BuildVerificationIR(*p.module, s).module;
				ProofCertificate         forged;
				forged.ir_hash = ComputeVerificationIRHash(mod);
				for (const VerificationFunction& fn: mod.functions)
				{
					if (mod.String(fn.name) != "bad_caller")
						continue;
					std::uint32_t r_place = ~0u;
					for (std::uint32_t pi = 0; pi < fn.places.size(); ++pi)
						if (fn.places[pi].symbol.IsValid()
						    && fn.places[pi].symbol.value < fn.symbols.size()
						    && mod.String(fn.symbols[fn.places[pi].symbol.value].name) == "r")
							r_place = pi;
					ASSERT_NE(r_place, ~0u);
					for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
					{
						if (fn.instructions[i].operation == VerificationOperation::Assert)
						{
							ObligationCertificate ob;
							ob.function_id             = fn.id;
							ob.block_id                = fn.instructions[i].block;
							ob.instruction_id          = InstructionId{i};
							ob.kind                    = VerificationObligationKind::Assert;
							ob.witness.kind            = ProofWitnessKind::FarkasTree;
							ob.witness.has_ir_bindings = true;
							ob.witness.ir_bindings     = {
                                {0u, KernelIrVarKind::Place, r_place},
                            };
							ob.witness.farkas.vc_hash = 9001;
							// Constraint 0: r <= 1 (claimed from `ensures`);
							// Constraint 1: -r <= -2 (negated `assert r <= 1`).
							ob.witness.farkas.base_constraints = {
								KernelLinearConstraint{{{0u, 1}}, 1},
								KernelLinearConstraint{{{0u, -1}}, -2},
							};
							KernelProofNode leaf;
							leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
							leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
							ob.witness.farkas.nodes = {leaf};
							forged.obligations.push_back(ob);
						}
					}
				}
				ASSERT_EQ(forged.obligations.size(), 1u);
				KernelVerifyOptions no_cov_strict;
				no_cov_strict.strict_kernel     = true;
				no_cov_strict.check_ir_coverage = false;
				const KernelVerifyResult kr_post =
					VerifyProofCertificate(mod, forged, no_cov_strict);
				EXPECT_FALSE(kr_post.ok)
					<< "ensures usize(bool(result)) <= 1 must not allow kernel to prove r <= 1";
				bool saw_not_entailed = false;
				for (const Diagnostic& d: kr_post.diagnostics)
					if (d.detail.find("not entailed") != std::string::npos)
						saw_not_entailed = true;
				EXPECT_TRUE(saw_not_entailed);
			}

			// Direct regression for `ForallBodyReadsRegionOnlyAtVar`:
			// Writing `a[1] = 0` MUST invalidate `forall (usize i in 2..4) a[usize(bool(i))] == 7`
			// in BOTH default (non-strict) and strict modes!
			{
				const std::string bad_fa_src = R"rhn(
module bool_forall_idx_soundness;
pub void bad_invalidation(u8[] a)
requires a.len >= 4
requires forall (usize i in 2..4) a[usize(bool(i))] == 7
{
    a[1] = 0;
    assert forall (usize i in 2..4) a[usize(bool(i))] == 7;
}
)rhn";
				for (bool strict_mode: {false, true})
				{
					ParseResult p = Parser(bad_fa_src).ParseModule();
					ASSERT_FALSE(HasErrors(p.diagnostics));
					SemanticModel s = TypeChecker().Check(*p.module);
					ASSERT_FALSE(HasErrors(s.diagnostics));
					ProofOptions po_mode;
					po_mode.strict_kernel = strict_mode;
					Prover().Prove(*p.module, s, po_mode);
					EXPECT_TRUE(HasErrors(s.diagnostics)) << "strict=" << strict_mode;
					EXPECT_FALSE(s.proof_complete) << "strict=" << strict_mode;
				}
			}

			// Direct regression for `ParseScaledQuotient`:
			// All three bool/wrapping Convert cases MUST be rejected in default (non-strict) mode!
			{
				auto expect_default_rejected = [](const char* label, const std::string& src)
				{
					ParseResult p = Parser(src).ParseModule();
					ASSERT_FALSE(HasErrors(p.diagnostics)) << label;
					SemanticModel s = TypeChecker().Check(*p.module);
					ASSERT_FALSE(HasErrors(s.diagnostics)) << label;
					ProofOptions def_opts;
					def_opts.strict_kernel = false;
					Prover().Prove(*p.module, s, def_opts);
					EXPECT_TRUE(HasErrors(s.diagnostics)) << label << " unexpectedly proved!";
					EXPECT_FALSE(s.proof_complete) << label << " unexpectedly proved!";
				};
				expect_default_rejected(
					"scaled_quot_bool",
					"pub void f(u32 x) { assert x / 4 <= u32(bool(x / 4)); }\n"
				);
				expect_default_rejected(
					"scaled_quot_wrapping",
					"pub void f(u32 x) { u8 y = 0; wrapping { y = u8(x / 4); } "
					"assert x / 4 <= u32(y); }\n"
				);
				expect_default_rejected(
					"scaled_quot_oob",
					"pub u8 f(const u8[] d, u32 x) requires d.len == 2 {\n"
					"    const u32 q = x / 4; const u32 r = u32(bool(q));\n"
					"    assert q <= r; return d[usize(q)];\n"
					"}\n"
				);
			}
		}
	}

	TEST(RheniumProofKernel, Wide128EnumConversionSoundnessAndForgedWitnesses)
	{
			constexpr KernelInt128 kU64Max128 =
				static_cast<KernelInt128>(std::numeric_limits<std::uint64_t>::max());
			constexpr KernelInt128 kTwoPow64 = kU64Max128 + 1;

			auto check_must_fail_and_forged_kernel = [](const char*        label,
			                                            const std::string& src,
			                                            KernelInt128       forged_val,
			                                            std::uint32_t      forged_bits,
			                                            bool               forged_signed,
			                                            bool               forged_wrapping,
			                                            std::vector<std::uint64_t> forged_cases)
			{
				ParseResult p = Parser(src).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics)) << label;
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics)) << label;
				VerificationBuildResult ir = BuildVerificationIR(*p.module, s);
				ASSERT_FALSE(HasErrors(ir.diagnostics)) << label;

				ProofOptions po;
				po.strict_kernel = false;
				VerificationProofResult pr = ProveVerificationIR(ir.module, po);
				EXPECT_FALSE(pr.complete) << label << " unexpectedly proved!";
				EXPECT_TRUE(HasErrors(pr.diagnostics)) << label << " missing proof error!";

				// Locate the enum Convert instruction in VerificationIR and try forging BOTH
				// EnumMembership and ConstantEval certificates against VerifyProofCertificate.
				FunctionId         fn_id;
				BlockId            bb_id;
				InstructionId      inst_id;
				VerificationTypeId enum_tid;
				for (std::size_t fi = 0; fi < ir.module.functions.size(); ++fi)
				{
					const VerificationFunction& fn = ir.module.functions[fi];
					for (std::size_t bi = 0; bi < fn.blocks.size(); ++bi)
					{
						const VerificationBlock& bb = fn.blocks[bi];
						if (!bb.first_instruction.IsValid() || !bb.last_instruction.IsValid())
							continue;
						for (std::uint32_t ii = bb.first_instruction.value;
						     ii <= bb.last_instruction.value && ii < fn.instructions.size();
						     ++ii)
						{
							const VerificationInstruction& ins = fn.instructions[ii];
							if (ins.operation == VerificationOperation::Convert
							    && ins.type.IsValid() && ins.type.value < ir.module.types.size()
							    && ir.module.types[ins.type.value].kind
							           == VerificationTypeKind::Enum)
							{
								fn_id    = FunctionId::FromIndex(static_cast<std::uint32_t>(fi));
								bb_id    = BlockId::FromIndex(static_cast<std::uint32_t>(bi));
								inst_id  = InstructionId::FromIndex(ii);
								enum_tid = ins.type;
							}
						}
					}
				}
				ASSERT_TRUE(inst_id.IsValid()) << label;

				// 1. Forged EnumMembership witness on VerificationModule -> MUST be rejected!
				{
					ProofCertificate forged;
					forged.ir_hash     = ComputeVerificationIRHash(ir.module);
					forged.module_name = std::string(ir.module.String(ir.module.name));
					ObligationCertificate ob;
					ob.function_id              = fn_id;
					ob.block_id                 = bb_id;
					ob.instruction_id           = inst_id;
					ob.kind                     = VerificationObligationKind::ConversionProducesValidEnum;
					ob.witness.kind             = ProofWitnessKind::EnumMembership;
					ob.witness.enum_type        = enum_tid;
					ob.witness.enum_interval    = {forged_val, forged_val};
					ob.witness.target_bit_width = forged_bits;
					ob.witness.target_is_signed = forged_signed;
					ob.witness.enum_wrapping    = forged_wrapping;
					ob.witness.enum_cases       = forged_cases;
					forged.obligations.push_back(ob);

					KernelVerifyOptions kopt;
					kopt.strict_kernel     = true;
					kopt.check_ir_coverage = false;
					EXPECT_FALSE(VerifyProofCertificate(ir.module, forged, kopt).ok)
						<< label << " forged EnumMembership accepted by module kernel!";
					EXPECT_FALSE(VerifyStandaloneCertificate(forged, kopt).ok)
						<< label << " forged EnumMembership accepted by standalone kernel!";

					// Also reject after binary `.rhcert` serialization round-trip!
					const auto bytes = SerializeProofCertificate(forged);
					std::string derr;
					auto decoded = DeserializeProofCertificate(bytes.data(), bytes.size(), derr);
					ASSERT_TRUE(decoded.has_value()) << label << ": " << derr;
					EXPECT_FALSE(VerifyStandaloneCertificate(*decoded, kopt).ok)
						<< label << " forged EnumMembership accepted after .rhcert round-trip!";
				}

				// 2. Forged ConstantEval witness on VerificationModule -> MUST be rejected!
				{
					ProofCertificate forged;
					forged.ir_hash     = ComputeVerificationIRHash(ir.module);
					forged.module_name = std::string(ir.module.String(ir.module.name));
					ObligationCertificate ob;
					ob.function_id            = fn_id;
					ob.block_id               = bb_id;
					ob.instruction_id         = inst_id;
					ob.kind                   = VerificationObligationKind::ConversionProducesValidEnum;
					ob.witness.kind           = ProofWitnessKind::ConstantEval;
					ob.witness.constant_holds = true;
					forged.obligations.push_back(ob);

					KernelVerifyOptions kopt;
					kopt.strict_kernel     = true;
					kopt.check_ir_coverage = false;
					EXPECT_FALSE(VerifyProofCertificate(ir.module, forged, kopt).ok)
						<< label << " forged ConstantEval accepted by module kernel!";
				}
			};

			// Must-fail A1: signed i128 enum, UINT64_MAX must NOT collide with Neg = -1 (non-wrapping).
			check_must_fail_and_forged_kernel(
				"i128_u64max_nonwrapping",
				R"rhn(
module enum128_a1;
pub enum E : i128 { Neg = -1, Zero = 0 }
pub E f(i128 x) requires x == 18446744073709551615 { return E(x); }
)rhn",
				kU64Max128,
				128,
				true,
				false,
				{static_cast<std::uint64_t>(-1), 0u}
			);

			// Must-fail A2: signed i128 enum, UINT64_MAX must NOT collide with Neg = -1 (wrapping).
			check_must_fail_and_forged_kernel(
				"i128_u64max_wrapping",
				R"rhn(
module enum128_a2;
pub enum E : i128 { Neg = -1, Zero = 0 }
pub E f(i128 x) requires x == 18446744073709551615 { wrapping { return E(x); } }
)rhn",
				kU64Max128,
				128,
				true,
				true,
				{static_cast<std::uint64_t>(-1), 0u}
			);

			// Must-fail B: u128 enum inside wrapping, 2^64 must NOT truncate to 0 and match Zero.
			check_must_fail_and_forged_kernel(
				"u128_2pow64_wrapping",
				R"rhn(
module enum128_b;
pub enum W : u128 { Zero = 0, One = 1 }
pub W f() {
    const u128 big = u128(18446744073709551615u64) + 1;
    wrapping { return W(big); }
}
)rhn",
				kTwoPow64,
				128,
				false,
				true,
				{0u, 1u}
			);

			// Must-fail standalone: negative value wrapping into u128 enum (`2^128 - 1`) cannot match.
			{
				ProofCertificate forged;
				ObligationCertificate ob;
				ob.kind                     = VerificationObligationKind::ConversionProducesValidEnum;
				ob.witness.kind             = ProofWitnessKind::EnumMembership;
				ob.witness.enum_interval    = {-1, -1};
				ob.witness.target_bit_width = 128;
				ob.witness.target_is_signed = false;
				ob.witness.enum_wrapping    = true;
				ob.witness.enum_cases       = {0u, 1u, std::numeric_limits<std::uint64_t>::max()};
				forged.obligations.push_back(ob);
				KernelVerifyOptions kopt;
				kopt.strict_kernel = true;
				EXPECT_FALSE(VerifyStandaloneCertificate(forged, kopt).ok);
			}

			// Valid variable conversions MUST succeed and round-trip cleanly through `.rhcert`!
			auto check_valid_enum_conv = [](const char*        label,
			                                const std::string& src,
			                                bool               strict_mode)
			{
				ParseResult p = Parser(src).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics)) << label;
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics)) << label;
				VerificationBuildResult ir = BuildVerificationIR(*p.module, s);
				ASSERT_FALSE(HasErrors(ir.diagnostics)) << label;

				ProofOptions po;
				po.strict_kernel = strict_mode;
				VerificationProofResult pr = ProveVerificationIR(ir.module, po);
				for (const Diagnostic& d: pr.diagnostics)
					EXPECT_NE(d.severity, DiagnosticSeverity::Error)
						<< label << ": " << d.message << ": " << d.detail;
				ASSERT_TRUE(pr.complete) << label;
				ASSERT_TRUE(pr.kernel_result.ok) << label;
				EXPECT_GT(pr.kernel_result.enum_verified, 0u) << label;

				const auto bytes = SerializeProofCertificate(pr.certificate);
				std::string derr;
				auto decoded = DeserializeProofCertificate(bytes.data(), bytes.size(), derr);
				ASSERT_TRUE(decoded.has_value()) << label << ": " << derr;

				KernelVerifyOptions kopt;
				kopt.strict_kernel = strict_mode;
				EXPECT_TRUE(VerifyProofCertificate(ir.module, *decoded, kopt).ok) << label;
				EXPECT_TRUE(VerifyStandaloneCertificate(*decoded, kopt).ok) << label;

				// Mutating target_is_signed, target_bit_width, or enum_wrapping in the
				// certificate MUST be rejected by VerifyProofCertificate!
				for (int field = 0; field < 3; ++field)
				{
					ProofCertificate tampered = *decoded;
					bool             mutated  = false;
					for (ObligationCertificate& ob: tampered.obligations)
					{
						if (ob.witness.kind != ProofWitnessKind::EnumMembership)
							continue;
						if (field == 0)
							ob.witness.target_is_signed = !ob.witness.target_is_signed;
						else if (field == 1)
							ob.witness.target_bit_width =
								ob.witness.target_bit_width == 64 ? 32 : 64;
						else
							ob.witness.enum_wrapping = !ob.witness.enum_wrapping;
						mutated = true;
					}
					ASSERT_TRUE(mutated) << label;
					EXPECT_FALSE(VerifyProofCertificate(ir.module, tampered, kopt).ok)
						<< label << " tampered field=" << field << " unexpectedly accepted!";
				}
			};

			// Valid signed i128 variable conversion `E(-1)` and unsigned u128 `W(1)`.
			check_valid_enum_conv(
				"valid_i128_neg1",
				R"rhn(
module enum128_ok1;
pub enum E : i128 { Neg = -1, Zero = 0 }
pub E f(i128 x) requires x == -1 { return E(x); }
)rhn",
				false
			);
			check_valid_enum_conv(
				"valid_u128_one",
				R"rhn(
module enum128_ok2;
pub enum W : u128 { Zero = 0, One = 1 }
pub W f(u128 x) requires x == 1 { return W(x); }
)rhn",
				false
			);
			// Valid signed i8 non-wrapping `E8(-1)` and wrapping `E8(255u32)` under `--minimal-tcb`!
			check_valid_enum_conv(
				"valid_i8_neg1_strict",
				R"rhn(
module enum8_ok1;
pub enum E8 : i8 { Neg = -1, Zero = 0 }
pub E8 f(i8 x) requires x == -1 { return E8(x); }
)rhn",
				true
			);
			check_valid_enum_conv(
				"valid_i8_wrap255_strict",
				R"rhn(
module enum8_ok2;
pub enum E8 : i8 { Neg = -1, Zero = 0 }
pub E8 f(u32 x) requires x == 255 { wrapping { return E8(x); } }
)rhn",
				true
			);
			// Must-fail signed i8 wrapping `254 -> -2` (not a declared case).
			{
				const std::string bad_wrap = R"rhn(
module enum8_bad_wrap;
pub enum E8 : i8 { Neg = -1, Zero = 0 }
pub E8 f(u32 x) requires x == 254 { wrapping { return E8(x); } }
)rhn";
				ParseResult p = Parser(bad_wrap).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics));
				ProofOptions po;
				po.strict_kernel = false;
				Prover().Prove(*p.module, s, po);
				EXPECT_TRUE(HasErrors(s.diagnostics));
				EXPECT_FALSE(s.proof_complete);
			}

			// Legacy Boolean enum_flags (`0x00`/`0x01`), reserved flag bits (`0x04`/`0x84`/`0xff`),
			// and truncated enum flags MUST all be unconditionally rejected on deserialization!
			{
				ProofCertificate cert;
				ObligationCertificate ob;
				ob.kind                     = VerificationObligationKind::ConversionProducesValidEnum;
				ob.witness.kind             = ProofWitnessKind::EnumMembership;
				ob.witness.enum_interval    = {0, 0};
				ob.witness.target_bit_width = 128;
				ob.witness.target_is_signed = true;
				ob.witness.enum_wrapping    = false;
				ob.witness.enum_cases       = {static_cast<std::uint64_t>(-1), 0u};
				cert.obligations.push_back(ob);

				const std::vector<std::uint8_t> good = SerializeProofCertificate(cert);
				ASSERT_GT(good.size(), 64u);
				// Locate the `enum_flags` byte right before `case_count` (2) + 2*8-byte cases + 32-byte digest.
				const std::size_t flags_off = good.size() - 32u - 16u - 4u - 1u;
				ASSERT_EQ(good[flags_off], std::uint8_t{0x82u});

				for (std::uint8_t bad_flag:
				     {std::uint8_t{0x00u}, std::uint8_t{0x01u}, std::uint8_t{0x02u},
				      std::uint8_t{0x04u}, std::uint8_t{0x84u}, std::uint8_t{0xffu}})
				{
					std::vector<std::uint8_t> mutated = good;
					mutated[flags_off]                = bad_flag;
					// Recompute trailing SHA-256 digest so deserialization reaches the flags check.
					const auto digest = Sha256(mutated.data(), mutated.size() - 32u);
					std::memcpy(mutated.data() + mutated.size() - 32u, digest.data(), 32u);
					std::string err;
					EXPECT_FALSE(
						DeserializeProofCertificate(mutated.data(), mutated.size(), err).has_value()
					) << "bad_flag=" << static_cast<unsigned>(bad_flag);
				}

				// Truncated before enum_flags -> rejected!
				{
					std::vector<std::uint8_t> trunc(good.begin(), good.begin() + flags_off);
					trunc.resize(trunc.size() + 32u, 0u);
					const auto digest = Sha256(trunc.data(), trunc.size() - 32u);
					std::memcpy(trunc.data() + trunc.size() - 32u, digest.data(), 32u);
					std::string err;
					EXPECT_FALSE(
						DeserializeProofCertificate(trunc.data(), trunc.size(), err).has_value()
					);
				}
			}

			// Signed/unsigned boundary declarations & contextual literal checks:
			// - `enum E : i128 { Big = 9223372036854775808 }` (> INT64_MAX) MUST be rejected!
			// - Boundary valid declarations (`INT64_MIN`, `INT64_MAX`, `UINT64_MAX`) & contextual
			//   literal checks MUST match exactly without sign/truncation collisions!
			{
				const std::string bad_i128_decl = R"rhn(
module enum128_bad_decl;
pub enum E : i128 { Big = 9223372036854775808 }
)rhn";
				ParseResult p = Parser(bad_i128_decl).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				EXPECT_TRUE(HasErrors(s.diagnostics));
			}
			{
				const std::string bad_ctx_lit_both = R"rhn(
module enum128_ctx_lit;
pub enum E : i128 { Neg = -1, MaxPos = 9223372036854775807 }
pub E direct_bad() { return 18446744073709551615; }
pub E ternary_bad(bool b) { return b ? E.Neg : 18446744073709551615; }
)rhn";
				ParseResult p = Parser(bad_ctx_lit_both).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				EXPECT_TRUE(HasErrors(s.diagnostics));
				std::size_t err_count = 0;
				for (const Diagnostic& d: s.diagnostics)
					if (d.severity == DiagnosticSeverity::Error)
						++err_count;
				EXPECT_GE(err_count, 2u);
			}
			{
				const std::string boundary_ok = R"rhn(
module enum128_boundary_ok;
pub enum ES : i128 { Min = -9223372036854775808, Max = 9223372036854775807 }
pub enum EU : u128 { Zero = 0, Max64 = 18446744073709551615 }
pub ES f1(i128 x) requires x == 9223372036854775807 { return ES(x); }
pub ES f2(i128 x) requires x == -9223372036854775808 { return ES(x); }
pub EU f3(u128 x) requires x == 18446744073709551615 { return EU(x); }
pub EU f4() { return 18446744073709551615; }
)rhn";
				check_valid_enum_conv("boundary_i128_u128_ok", boundary_ok, false);
			}
	}

	TEST(RheniumProofKernel, Sha256DeserScratchReuseFlatKeySetAndNegativeGates)
		{
			// 1. KernelSha256 bit-exact equivalence with Rhenium::Sha256 across all SHA-256
			//    block-padding boundaries (55, 56, 63, 64, 65, 119, 120, 127, 128, 129 bytes)
			//    and multi-block payloads, plus 1-bit tamper rejection at every offset class.
			for (std::size_t name_len:
			     {0u, 1u, 15u, 16u, 17u, 23u, 24u, 25u, 55u, 56u, 63u, 64u, 65u, 119u, 120u,
			      127u, 128u, 129u, 513u, 4097u})
			{
				ProofCertificate cert;
				cert.module_name.assign(name_len, static_cast<char>('a' + (name_len % 26u)));
				ObligationCertificate ob;
				ob.function_id            = FunctionId{0u};
				ob.block_id               = BlockId{0u};
				ob.instruction_id         = InstructionId{0u};
				ob.kind                   = VerificationObligationKind::Assert;
				ob.witness.kind           = ProofWitnessKind::FarkasTree;
				ob.witness.farkas.vc_hash = 0x123456789ABCDEF0ULL ^ name_len;
				ob.witness.farkas.base_constraints = {
					KernelLinearConstraint{{{0u, 1}}, 5},
					KernelLinearConstraint{{{0u, -1}}, -6},
				};
				KernelProofNode leaf;
				leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
				ob.witness.farkas.nodes = {leaf};
				cert.obligations.push_back(ob);

				const std::vector<std::uint8_t> bytes = SerializeProofCertificate(cert);
				ASSERT_GE(bytes.size(), 40u);
				// Independent SHA-256 trailer check against Rhenium::Sha256!
				const auto ref_digest = Sha256(bytes.data(), bytes.size() - 32u);
				EXPECT_EQ(
					std::memcmp(ref_digest.data(), bytes.data() + bytes.size() - 32u, 32u), 0
				) << "KernelSha256 diverged from Rhenium::Sha256 at name_len=" << name_len;

				// Round-trip + determinism.
				std::string err;
				const auto  dec = DeserializeProofCertificate(bytes.data(), bytes.size(), err);
				ASSERT_TRUE(dec.has_value()) << err;
				EXPECT_EQ(SerializeProofCertificate(*dec), bytes);

				// 1-bit flip in header, payload, and digest trailer MUST all be rejected.
				for (std::size_t flip_pos:
				     {std::size_t{0u}, bytes.size() / 2u, bytes.size() - 33u, bytes.size() - 1u})
				{
					std::vector<std::uint8_t> tampered = bytes;
					tampered[flip_pos] ^= 0x01u;
					std::string terr;
					EXPECT_FALSE(
						DeserializeProofCertificate(tampered.data(), tampered.size(), terr)
							.has_value()
					) << "1-bit flip at " << flip_pos << " unexpectedly accepted";
				}
			}

			// 2. Truncated wire payloads with freshly recomputed SHA-256 MUST fail cleanly
			//    across ReadTermPairs, ReadU32Vec, ReadU64Vec, and trailing-byte gates.
			{
				ProofCertificate cert;
				cert.module_name = "trunc_test";
				// Obligation 0: FarkasTree (exercises ReadTermPairs & Constraint)
				ObligationCertificate ob0;
				ob0.function_id            = FunctionId{0u};
				ob0.instruction_id         = InstructionId{0u};
				ob0.kind                   = VerificationObligationKind::Assert;
				ob0.witness.kind           = ProofWitnessKind::FarkasTree;
				ob0.witness.farkas.vc_hash = 42u;
				ob0.witness.farkas.base_constraints = {
					KernelLinearConstraint{{{0u, 1}}, 0},
					KernelLinearConstraint{{{0u, -1}}, -1},
				};
				KernelProofNode leaf;
				leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
				leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
				ob0.witness.farkas.nodes = {leaf};
				cert.obligations.push_back(ob0);
				// Obligation 1: RupProof (exercises ReadU32Vec)
				ObligationCertificate ob1;
				ob1.function_id                 = FunctionId{0u};
				ob1.instruction_id              = InstructionId{1u};
				ob1.kind                        = VerificationObligationKind::Assert;
				ob1.witness.kind                = ProofWitnessKind::RupProof;
				ob1.witness.rup.num_vars        = 1u;
				ob1.witness.rup.vc_hash         = 43u;
				ob1.witness.rup.initial_clauses = {{1u, {0u}}, {2u, {1u}}};
				ob1.witness.rup.steps           = {{false, 3u, {}, {1u, 2u}}};
				cert.obligations.push_back(ob1);
				// Obligation 2: EnumMembership (exercises ReadU64Vec)
				ObligationCertificate ob2;
				ob2.function_id              = FunctionId{0u};
				ob2.instruction_id           = InstructionId{2u};
				ob2.kind                     = VerificationObligationKind::ConversionProducesValidEnum;
				ob2.witness.kind             = ProofWitnessKind::EnumMembership;
				ob2.witness.enum_interval    = {0, 2};
				ob2.witness.target_bit_width = 32u;
				ob2.witness.enum_cases       = {0u, 1u, 2u};
				cert.obligations.push_back(ob2);

				const std::vector<std::uint8_t> full = SerializeProofCertificate(cert);
				ASSERT_GT(full.size(), 44u);
				// Re-sign every truncated prefix with a valid SHA-256 trailer to test parser gates.
				for (std::size_t cut = 4u; cut < full.size() - 32u; cut += 7u)
				{
					std::vector<std::uint8_t> trunc(full.begin(), full.begin() + cut);
					const auto                dig = Sha256(trunc.data(), trunc.size());
					trunc.insert(trunc.end(), dig.begin(), dig.end());
					std::string err;
					EXPECT_FALSE(
						DeserializeProofCertificate(trunc.data(), trunc.size(), err).has_value()
					) << "truncated cert of payload len " << cut << " was accepted";
				}
				// Extra trailing byte with valid SHA-256 MUST also be rejected.
				{
					std::vector<std::uint8_t> extra(full.begin(), full.end() - 32u);
					extra.push_back(0x00u);
					const auto dig = Sha256(extra.data(), extra.size());
					extra.insert(extra.end(), dig.begin(), dig.end());
					std::string err;
					EXPECT_FALSE(
						DeserializeProofCertificate(extra.data(), extra.size(), err).has_value()
					);
				}
			}

			// 3. FlatObligationKeySet rehash (> 300 distinct obligations) + duplicate rejection
			//    + FarkasVerifyScratch reuse across dense, sparse (var >= 65536), valid, and
			//    forged obligations (zero cross-obligation scratch contamination!).
			{
				ProofCertificate cert;
				cert.module_name = "scratch_and_keyset";
				constexpr std::uint32_t kN = 320u;
				for (std::uint32_t i = 0u; i < kN; ++i)
				{
					ObligationCertificate ob;
					ob.function_id            = FunctionId{i / 64u};
					ob.instruction_id         = InstructionId{i % 64u};
					ob.kind                   = VerificationObligationKind::Assert;
					ob.clause_index           = 0u;
					ob.witness.kind           = ProofWitnessKind::FarkasTree;
					ob.witness.farkas.vc_hash = 1000u + i;
					// Alternate dense variables and sparse variables (>= 65536).
					const std::uint32_t v = (i % 2u == 0u) ? (i % 17u) : (100000u + i * 37u);
					ob.witness.farkas.base_constraints = {
						KernelLinearConstraint{{{v, 1}}, static_cast<KernelInt128>(i)},
						KernelLinearConstraint{{{v, -1}}, -static_cast<KernelInt128>(i) - 1},
					};
					KernelProofNode leaf;
					leaf.kind               = KernelProofNode::Kind::FarkasLeaf;
					leaf.farkas.multipliers = {{0u, 1}, {1u, 1}};
					ob.witness.farkas.nodes = {leaf};
					cert.obligations.push_back(std::move(ob));
				}

				KernelVerifyOptions strict;
				strict.strict_kernel = true;
				const KernelVerifyResult ok_res = VerifyStandaloneCertificate(cert, strict);
				EXPECT_TRUE(ok_res.ok);
				EXPECT_EQ(ok_res.farkas_verified, kN);
				EXPECT_EQ(ok_res.domain_step_present, 0u);

				// Duplicate obligation key after rehash MUST be rejected!
				ProofCertificate dup_cert = cert;
				dup_cert.obligations.push_back(cert.obligations[17u]);
				EXPECT_FALSE(VerifyStandaloneCertificate(dup_cert, strict).ok);

				// Inject a forged sparse leaf (non-cancelling variable) right after 320 valid
				// leaves sharing the same `FarkasVerifyScratch` -> MUST reject!
				ProofCertificate bad_cert = cert;
				ObligationCertificate forged = cert.obligations.back();
				forged.instruction_id = InstructionId{999u};
				forged.witness.farkas.base_constraints[1].terms[0].second = -2;
				bad_cert.obligations.push_back(std::move(forged));
				const KernelVerifyResult bad_res = VerifyStandaloneCertificate(bad_cert, strict);
				EXPECT_FALSE(bad_res.ok);
				EXPECT_EQ(bad_res.rejected_obligations, 1u);

				// DomainStep MUST remain strictly rejected under `--minimal-tcb`.
				ProofCertificate dom_cert = cert;
				ObligationCertificate dom;
				dom.function_id       = FunctionId{9u};
				dom.instruction_id    = InstructionId{0u};
				dom.kind              = VerificationObligationKind::Assert;
				dom.witness.kind      = ProofWitnessKind::DomainStep;
				dom.witness.rule_name = "untrusted_rule";
				dom_cert.obligations.push_back(std::move(dom));
				EXPECT_FALSE(VerifyStandaloneCertificate(dom_cert, strict).ok);
			}

			// 4. AtomEntailmentCtx + PropagateLinearBounds negative soundness:
			//    equality chains and tight off-by-one bounds MUST NOT over-entail!
			{
				const std::string tight_neg = R"rhn(
module kernel_tight_neg;
pub void off_by_one(u32 a, u32 b, u32 c)
requires a <= 1000 && b <= 1000 && c <= 1000
requires a == b && b <= c + 1
{
    assert a <= c;
}
)rhn";
				ParseResult p = Parser(tight_neg).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics));
				ProofOptions po;
				po.strict_kernel = true;
				Prover().Prove(*p.module, s, po);
				EXPECT_TRUE(HasErrors(s.diagnostics));
				EXPECT_FALSE(s.proof_complete);
			}

			// 5. EvalPureIrFunction `wrap_int` 128-bit unsigned / signed wrapping soundness:
			//    (a) `u128` (`bw=128, is_signed=false`) wrapping underflow `0 -% 1` MUST fail
			//        closed rather than aliasing signed `-1` and folding `0 -% 1 < 0` to true!
			//    (b) Valid signed `i8` wrapping (`127 +% 1 == -128`) still evaluates accurately.
			{
				const std::string src = R"rhn(
module kernel_wrap_int_test;
u64 pure_underflow_is_neg() {
    wrapping {
        const u64 z = 0;
        const u64 o = 1;
        const u64 d = z - o;
        if (d < z) {
            return 1;
        }
        return 0;
    }
}
void bad_u128_wrap_check() {
    assert pure_underflow_is_neg() == 1;
}
)rhn";
				ParseResult p = Parser(src).ParseModule();
				ASSERT_FALSE(HasErrors(p.diagnostics));
				SemanticModel s = TypeChecker().Check(*p.module);
				ASSERT_FALSE(HasErrors(s.diagnostics));
				VerificationBuildResult built = BuildVerificationIR(*p.module, s);
				ASSERT_FALSE(HasErrors(built.diagnostics));
				VerificationModule mod = std::move(built.module);
				ASSERT_EQ(mod.functions.size(), 2u);
				// Promote `u64` type to `u128` (`bw=128, is_signed=false`) in the IR.
				bool promoted = false;
				for (auto& ty: mod.types)
					if (ty.kind == VerificationTypeKind::Integer && ty.bit_width == 64u
					    && !ty.is_signed)
					{
						ty.bit_width = 128u;
						promoted     = true;
					}
				ASSERT_TRUE(promoted);

				const auto&   fn = mod.functions[1];
				InstructionId assert_iid;
				BlockId       assert_bid;
				for (std::uint32_t i = 0; i < fn.instructions.size(); ++i)
					if (fn.instructions[i].operation == VerificationOperation::Assert)
					{
						assert_iid = InstructionId{i};
						assert_bid = fn.instructions[i].block;
					}
				ASSERT_TRUE(assert_iid.IsValid());

				ProofCertificate cert;
				cert.ir_hash = ComputeVerificationIRHash(mod);
				ObligationCertificate ob;
				ob.function_id                 = fn.id;
				ob.block_id                    = assert_bid;
				ob.instruction_id              = assert_iid;
				ob.kind                        = VerificationObligationKind::Assert;
				ob.witness.kind                = ProofWitnessKind::RupProof;
				ob.witness.has_ir_bindings     = true;
				ob.witness.rup.num_vars        = 1;
				ob.witness.rup.vc_hash         = 777;
				ob.witness.rup.initial_clauses = {{1u, {}}};
				ob.witness.rup.steps           = {};
				cert.obligations.push_back(ob);

				KernelVerifyOptions strict;
				strict.strict_kernel     = true;
				strict.check_ir_coverage = false;
				EXPECT_FALSE(VerifyProofCertificate(mod, cert, strict).ok)
					<< "u128 wrapping underflow 0 -% 1 MUST fail closed, never alias -1 < 0";

				// (b) Signed `i8` wrapping (`127 +% 1 == -128`) and signed `i128` wrapping
				//     (`0 -% 1 == -1`) evaluate accurately in `EvalPureIrFunction::wrap_int`,
				//     while a wrong signed-wrap claim (`127 +% 1 == 127`) is rejected!
				auto check_pure_const_assert = [](const std::string& rhn_src,
				                                  bool               promote_i64_to_i128) -> bool
				{
					ParseResult sp = Parser(rhn_src).ParseModule();
					EXPECT_FALSE(HasErrors(sp.diagnostics));
					SemanticModel ss = TypeChecker().Check(*sp.module);
					EXPECT_FALSE(HasErrors(ss.diagnostics));
					VerificationBuildResult sb = BuildVerificationIR(*sp.module, ss);
					EXPECT_FALSE(HasErrors(sb.diagnostics));
					VerificationModule smod = std::move(sb.module);
					if (promote_i64_to_i128)
					{
						for (auto& ty: smod.types)
							if (ty.kind == VerificationTypeKind::Integer && ty.bit_width == 64u
							    && ty.is_signed)
								ty.bit_width = 128u;
					}
					const auto&   sfn = smod.functions.back();
					InstructionId sai;
					BlockId       sab;
					for (std::uint32_t i = 0; i < sfn.instructions.size(); ++i)
						if (sfn.instructions[i].operation == VerificationOperation::Assert)
						{
							sai = InstructionId{i};
							sab = sfn.instructions[i].block;
						}
					EXPECT_TRUE(sai.IsValid());
					ProofCertificate scert;
					scert.ir_hash = ComputeVerificationIRHash(smod);
					ObligationCertificate sob;
					sob.function_id                 = sfn.id;
					sob.block_id                    = sab;
					sob.instruction_id              = sai;
					sob.kind                        = VerificationObligationKind::Assert;
					sob.witness.kind                = ProofWitnessKind::RupProof;
					sob.witness.has_ir_bindings     = true;
					sob.witness.rup.num_vars        = 1;
					sob.witness.rup.vc_hash         = 778;
					sob.witness.rup.initial_clauses = {{1u, {}}};
					sob.witness.rup.steps           = {};
					scert.obligations.push_back(sob);
					KernelVerifyOptions sstrict;
					sstrict.strict_kernel     = true;
					sstrict.check_ir_coverage = false;
					return VerifyProofCertificate(smod, scert, sstrict).ok;
				};
				EXPECT_TRUE(check_pure_const_assert(R"rhn(
module kernel_signed_wrap_ok;
i8 pure_i8_wrap() {
    wrapping {
        const i8 a = 127;
        const i8 b = 1;
        return a + b;
    }
}
void ok_signed_wrap() {
    assert pure_i8_wrap() == -128;
}
)rhn",
				                                    false));
				EXPECT_FALSE(check_pure_const_assert(R"rhn(
module kernel_signed_wrap_bad;
i8 pure_i8_wrap() {
    wrapping {
        const i8 a = 127;
        const i8 b = 1;
        return a + b;
    }
}
void bad_signed_wrap() {
    assert pure_i8_wrap() == 127;
}
)rhn",
				                                     false));
				EXPECT_TRUE(check_pure_const_assert(R"rhn(
module kernel_i128_wrap_ok;
i64 pure_i128_sub() {
    wrapping {
        const i64 a = 0;
        const i64 b = 1;
        return a - b;
    }
}
void ok_i128_wrap() {
    assert pure_i128_sub() == -1;
}
)rhn",
				                                    true));
			}
		}
}  // namespace
