#pragma once

#include "Source.h"
#include "VerificationIR.h"

#include <cstddef>
#include <cstdint>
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

	enum class ProofWitnessKind : std::uint8_t
	{
		DomainStep,
		ConstantEval,
		IntervalArithmetic,
		FarkasTree,
		FloatInterval,
		EnumMembership,
	};

	enum class KernelFloatRoundMode : std::uint8_t
	{
		Trunc,
		Floor,
		Ceil,
		Round,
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
		VerificationObligationKind kind = VerificationObligationKind::ArithmeticFits;
		SourceSpan                 span;
		ProofWitness               witness;
	};

	constexpr std::uint32_t kProofCertificateVersion = 2;

	struct ProofCertificate
	{
		std::uint32_t                      format_version = kProofCertificateVersion;
		std::uint64_t                      ir_hash        = 0;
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
		std::size_t             float_verified       = 0;
		std::size_t             enum_verified        = 0;
		std::size_t             domain_step_accepted = 0;
		std::size_t             domain_step_present  = 0;
		std::size_t             rejected_obligations = 0;
		std::vector<Diagnostic> diagnostics;
	};

	// Canonical structural hash binding a ProofCertificate to a VerificationModule.
	std::uint64_t ComputeVerificationIRHash(const VerificationModule& module);

	// Independently verify a single Farkas / Branch-and-Bound / Disjunction proof tree.
	bool VerifyFarkasCertificate(
		const KernelFarkasCertificate& certificate,
		std::string&                   error_out
	);

	// Independently verify a ProofCertificate against its VerificationModule.
	// Zero dependency on VerificationProver, SmtSolver, Parser, Semantics, or LLVM.
	KernelVerifyResult VerifyProofCertificate(
		const VerificationModule&  module,
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options = {}
	);

	// Independently verify all mathematical witnesses inside a standalone deserialized
	// `.rhcert` ProofCertificate (without requiring the source or compiler).
	KernelVerifyResult VerifyStandaloneCertificate(
		const ProofCertificate&    certificate,
		const KernelVerifyOptions& options = {}
	);

	// Binary `.rhcert` serialization (`"RCRT"` v2 + trailing 32-byte SHA-256 digest).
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
}  // namespace Rhenium
