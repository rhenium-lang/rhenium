#pragma once

#include "ProofKernel.h"
#include "SmtSolver.h"
#include "SmtWire.h"

#include <cstdint>
#include <string>
#include <vector>

namespace Rhenium
{
	// =========================================================================
	// Solver-Independent, Query-Bound SMT Proof Checker (TCB Component)
	//
	// Verifies that a solver-produced RUP or Farkas UNSAT certificate genuinely
	// refutes the original typed `SmtQuery` (`Premises => Goal`), rather than
	// merely checking internal arithmetic/propagation consistency of solver-
	// supplied initial clauses or base constraints.
	//
	// Zero dependency on `librhenium_smt`, `VerificationProver`, or LLVM.
	// =========================================================================

	// Verify any solver reply UNSAT proof (Bool Tseitin RUP, QF_BV AIG RUP,
	// QF_LIA/QF_NIA Farkas, Bounded-Int-via-BV RUP, or UF/Array/ForallRange
	// lowered proof) directly against the original typed `SmtQuery`.
	bool VerifySmtProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const DecodedSmtReply&       reply,
		std::string&                 error_out
	);

	// Independently verify a pure propositional RUP certificate against `query`.
	bool VerifyBoolRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		std::string&                 error_out
	);

	// Independently verify a QF_BV AIG RUP certificate against `query`.
	bool VerifyBvRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		const SmtProofBinding&       binding,
		std::string&                 error_out
	);

	// Independently verify a Bounded-Int-via-BV RUP certificate against `query`.
	bool VerifyIntViaBvRupProofAgainstQuery(
		const SmtQuery&              query,
		const std::vector<SmtVarId>& canonical_vars,
		std::uint64_t                expected_vc_hash,
		const KernelRupCertificate&  rup_cert,
		const SmtProofBinding&       binding,
		std::string&                 error_out
	);

	// Independently verify a QF_LIA / restricted QF_NIA Farkas certificate against `query`.
	bool VerifyLiaFarkasProofAgainstQuery(
		const SmtQuery&                query,
		const std::vector<SmtVarId>&   canonical_vars,
		std::uint64_t                  expected_vc_hash,
		const KernelFarkasCertificate& farkas_cert,
		const SmtProofBinding&         binding,
		std::string&                   error_out
	);
}  // namespace Rhenium
