#pragma once

#include "Source.h"
#include "VerificationIR.h"

#include <array>
#include <cstddef>
#include <cstdint>
#include <iosfwd>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace Rhenium
{
	__extension__ using KernelInt128  = __int128;
	__extension__ using KernelUInt128 = unsigned __int128;

	enum class VerificationObligationKind : std::uint8_t
	{
		ArithmeticFits,
		DivisorNonzero,
		SignedDivisionFits,
		ShiftCountInRange,
		ConversionPreservesValue,
		ConversionProducesValidEnum,
		FloatToIntFits,
		IndexInBounds,
		SubSliceInBounds,
		RawPointerSafety,
		RequiresClause,
		EnsuresClause,
		Assert,
		TerminationDecreases,
		LoopInvariant,
		StructInvariant,
		RefinementHolds,
		PossibleCondition,
		NonredundantRequires,
		AutomaticExtentFits,
		AutomaticAllocationFits,
	};

	const char* VerificationObligationKindName(VerificationObligationKind kind);

	struct KernelInterval
	{
		KernelInt128 lo = 0;
		KernelInt128 hi = 0;
	};

	// Linear integer inequality: sum_i (terms[i].second * x_{terms[i].first}) <= rhs
	struct KernelLinearConstraint
	{
		std::vector<std::pair<std::uint32_t, KernelInt128>> terms;
		KernelInt128                                        rhs = 0;
	};

	// Farkas' Lemma certificate of infeasibility:
	//   sum_k (lambda_k * active[idx_k]) yields 0 <= negative_rhs (contradiction).
	// Every lambda_k must be strictly positive.
	struct KernelFarkasLeaf
	{
		std::vector<std::pair<std::uint32_t, KernelInt128>> multipliers;
	};

	struct KernelProofNode
	{
		enum class Kind : std::uint8_t
		{
			FarkasLeaf,
			IntBoundSplit,
			DisjunctionSplit,
			SmallDomainCheck,
		};

		Kind kind = Kind::FarkasLeaf;

		// FarkasLeaf:
		KernelFarkasLeaf farkas;

		// IntBoundSplit: left adds (split_var <= split_floor), right adds (-split_var <= -(split_floor + 1)).
		std::uint32_t split_var   = 0;
		KernelInt128  split_floor = 0;

		// DisjunctionSplit: references certificate.disjunctions[disjunction_index].
		std::uint32_t disjunction_index = 0;

		// Children for IntBoundSplit / DisjunctionSplit.
		std::uint32_t left_child  = 0;
		std::uint32_t right_child = 0;

		// SmallDomainCheck: finite variable box (var_id, [lo, hi]) exhaustively checked against active constraints.
		std::vector<std::pair<std::uint32_t, KernelInterval>> small_domain_boxes;
	};

	struct KernelFarkasCertificate
	{
		std::vector<KernelLinearConstraint> base_constraints;
		std::vector<std::pair<
			std::vector<KernelLinearConstraint>,
			std::vector<KernelLinearConstraint>>>
		                             disjunctions;
		std::vector<KernelProofNode> nodes;
		std::uint32_t                root    = 0;
		std::uint64_t                vc_hash = 0;
	};

	// Reverse Unit Propagation (RUP / LRAT-style) SAT proof certificate.
	// Literals are encoded as `lit = 2 * var_id + polarity` (0 = positive, 1 = negated;
	// negation is `lit ^ 1`). Every initial clause has a unique clause_id; each step
	// either adds a RUP-implied clause (optionally with ordered unit-propagation hints)
	// or deletes a previously active clause. A valid UNSAT certificate must derive the
	// empty clause (`lits.empty()`).
	struct KernelRupClause
	{
		std::uint32_t              id = 0;
		std::vector<std::uint32_t> lits;
	};

	struct KernelRupStep
	{
		bool                       is_delete = false;
		std::uint32_t              clause_id = 0;
		std::vector<std::uint32_t> lits;
		std::vector<std::uint32_t> hints;
	};

	struct KernelRupCertificate
	{
		std::uint32_t                num_vars = 0;
		std::uint64_t                vc_hash  = 0;
		std::vector<KernelRupClause> initial_clauses;
		std::vector<KernelRupStep>   steps;
	};

	enum class ProofWitnessKind : std::uint8_t
	{
		DomainStep,
		ConstantEval,
		IntervalArithmetic,
		FarkasTree,
		FloatInterval,
		EnumMembership,
		RupProof,
	};

	enum class KernelFloatRoundMode : std::uint8_t
	{
		Trunc,
		Floor,
		Ceil,
		Round,
	};

	enum class KernelIrVarKind : std::uint8_t
	{
		Aux         = 0,
		Value       = 1,
		Place       = 2,
		ValueLength = 3,
		PlaceLength = 4,
	};

	struct KernelIrVarBinding
	{
		std::uint32_t   var_id = 0;
		KernelIrVarKind kind   = KernelIrVarKind::Aux;
		std::uint32_t   ir_id  = 0;
	};

	struct ProofWitness
	{
		ProofWitnessKind kind = ProofWitnessKind::DomainStep;

		// DomainStep: transparent name of the higher-level prover domain rule.
		std::string rule_name;

		// ConstantEval: exact boolean verdict / constant witness.
		bool constant_holds = false;

		// IntervalArithmetic: operand intervals & operation context independently replayed by kernel.
		VerificationOperation operation        = VerificationOperation::Invalid;
		KernelInterval        lhs              = {};
		KernelInterval        rhs              = {};
		KernelInterval        third            = {};
		std::uint32_t         target_bit_width = 0;
		bool                  target_is_signed = false;
		bool                  has_rhs          = false;
		bool                  has_third        = false;
		std::uint64_t         element_size     = 0;

		// FarkasTree: complete independently verifiable Farkas / B&B / DPLL(T) certificate.
		KernelFarkasCertificate farkas;

		// RupProof: complete independently verifiable RUP / LRAT SAT refutation certificate.
		KernelRupCertificate rup;

		// IR variable provenance bindings for FarkasTree / RupProof.
		bool                            has_ir_bindings = false;
		std::vector<KernelIrVarBinding> ir_bindings;

		// FloatInterval: IEEE-754 interval witness for FloatToIntFits.
		double               float_lo         = 0.0;
		double               float_hi         = 0.0;
		bool                 float_is_finite  = false;
		std::uint32_t        float_bit_width  = 64;
		KernelFloatRoundMode float_round_mode = KernelFloatRoundMode::Trunc;

		// EnumMembership: exact value interval and declared enum cases.
		VerificationTypeId         enum_type;
		KernelInterval             enum_interval = {};
		std::vector<std::uint64_t> enum_cases;
		bool                       enum_wrapping = false;
	};

	struct ObligationCertificate
	{
		FunctionId                 function_id;
		BlockId                    block_id;
		InstructionId              instruction_id;
		VerificationObligationKind kind         = VerificationObligationKind::ArithmeticFits;
		std::uint32_t              clause_index = 0;
		SourceSpan                 span;
		ProofWitness               witness;
	};

	constexpr std::uint32_t kProofCertificateVersion = 5;

	struct ProofCertificate
	{
		std::uint32_t                      format_version = kProofCertificateVersion;
		std::array<std::uint8_t, 32>       ir_hash{};
		std::string                        module_name;
		std::vector<ObligationCertificate> obligations;
	};

	struct KernelVerifyOptions
	{
		// When true, reject `ProofWitnessKind::DomainStep` fallbacks and require every
		// obligation to be discharged by an elementary mathematical witness.
		bool strict_kernel = false;
		// When true, independently enumerate every instruction-level obligation from
		// VerificationModule and require a matching verified certificate entry.
		bool check_ir_coverage = true;
	};

	struct KernelVerifyResult
	{
		bool                    ok                   = false;
		std::size_t             total_obligations    = 0;
		std::size_t             elementary_verified  = 0;
		std::size_t             constant_verified    = 0;
		std::size_t             interval_verified    = 0;
		std::size_t             farkas_verified      = 0;
		std::size_t             rup_verified         = 0;
		std::size_t             float_verified       = 0;
		std::size_t             enum_verified        = 0;
		std::size_t             domain_step_accepted = 0;
		std::size_t             domain_step_present  = 0;
		std::size_t             rejected_obligations = 0;
		std::vector<Diagnostic> diagnostics;
	};

	// Canonical full 256-bit SHA-256 structural hash binding a ProofCertificate
	// to a VerificationModule (FIPS 180-4 SHA-256, zero truncation).
	std::array<std::uint8_t, 32> ComputeVerificationIRHash(const VerificationModule& module);

	// Independently verify a single Farkas / Branch-and-Bound / Disjunction proof tree.
	bool VerifyFarkasCertificate(
		const KernelFarkasCertificate& certificate,
		std::string&                   error_out
	);

	// Independently verify a Farkas certificate bound to an expected canonical VC hash.
	bool VerifyFarkasCertificateBound(
		const KernelFarkasCertificate& certificate,
		std::uint64_t                  expected_vc_hash,
		std::string&                   error_out
	);

	// Independently verify a RUP / LRAT SAT refutation certificate via unit propagation.
	bool VerifyRupCertificate(
		const KernelRupCertificate& certificate,
		std::string&                error_out
	);

	// Independently verify a RUP certificate bound to an expected canonical VC hash.
	bool VerifyRupCertificateBound(
		const KernelRupCertificate& certificate,
		std::uint64_t               expected_vc_hash,
		std::string&                error_out
	);

	// Independently verify a ProofCertificate against its VerificationModule.
	// Zero dependency on VerificationProver, SmtSolver, Parser, Semantics, or LLVM.
	KernelVerifyResult VerifyProofCertificate(
		const VerificationModule&  module,
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options = {}
	);

	// Independently replay all serialized mathematical witnesses inside a standalone
	// `.rhcert` ProofCertificate (without VerificationModule). Note: standalone replay
	// validates witness integrity (rejecting `DomainStep`, `ConstantEval`, and empty
	// certificates in `--strict` mode), whereas IR obligation coverage and IR-to-witness
	// provenance checks require module-bound `VerifyProofCertificate(module, cert, opts)`.
	KernelVerifyResult VerifyStandaloneCertificate(
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options = {}
	);

	// Binary `.rhcert` serialization (`"RCRT"` v5 + 32-byte SHA-256 `ir_hash`
	// + trailing 32-byte SHA-256 file digest).
	std::vector<std::uint8_t> SerializeProofCertificate(const ProofCertificate& certificate);

	std::optional<ProofCertificate> DeserializeProofCertificate(
		const std::uint8_t* data,
		std::size_t         size,
		std::string&        error_out
	);

	bool WriteProofCertificateFile(
		const std::string&      path,
		const ProofCertificate& certificate,
		std::string&            error_out
	);

	std::optional<ProofCertificate> ReadProofCertificateFile(
		const std::string& path,
		std::string&       error_out
	);

	std::string FormatProofCertificateSummary(
		const ProofCertificate&   certificate,
		const KernelVerifyResult& result
	);

	int RunVerifyCertCLI(
		const std::vector<std::string>& arguments,
		std::ostream&                   standard_output,
		std::ostream&                   standard_error
	);
}  // namespace Rhenium
