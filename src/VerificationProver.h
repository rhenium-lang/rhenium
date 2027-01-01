#pragma once

#include "ProofCache.h"
#include "ProofKernel.h"
#include "SmtSolver.h"
#include "Source.h"
#include "VerificationIR.h"

#include <atomic>
#include <cstddef>
#include <cstdint>
#include <mutex>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace Rhenium
{
	struct VerificationObligationOutcome
	{
		VerificationObligationKind kind = VerificationObligationKind::ArithmeticFits;
		SourceSpan                 span;
		bool                       proved = false;
	};

	struct CachedFunctionProof
	{
		std::uint64_t                              fingerprint      = 0;
		std::uint32_t                              origin_offset    = 0;
		std::size_t                                unresolved_count = 0;
		std::vector<Diagnostic>                    diagnostics;
		std::vector<VerificationObligationOutcome> outcomes;
		std::vector<ObligationCertificate>         certificates;
	};

	// Thread-safe per-function incremental proof cache keyed by function name and
	// structural IR + opaque-contract fingerprint.
	class FunctionProofCache
	{
	public:
		std::optional<CachedFunctionProof> Lookup(
			const std::string& name,
			std::uint64_t      fingerprint,
			std::uint32_t      origin_offset
		) const;

		void        Store(const std::string& name, CachedFunctionProof entry);
		void        Clear();
		std::size_t Size() const;

	private:
		mutable std::mutex                                   m_mutex;
		std::unordered_map<std::string, CachedFunctionProof> m_entries;
	};

	enum class FunctionCacheHitKind : std::uint8_t
	{
		Miss,
		Memory,
		Disk,
	};

	struct FunctionProofExplain
	{
		std::string          name;
		bool                 is_global_initializer = false;
		bool                 uses_secret_types     = false;
		FunctionCacheHitKind cache_hit             = FunctionCacheHitKind::Miss;

		std::size_t proved_obligations     = 0;
		std::size_t candidate_obligations  = 0;
		std::size_t rejected_obligations   = 0;
		std::size_t unresolved_obligations = 0;

		// Breakdown by obligation category:
		std::size_t kind_bounds       = 0;  // IndexInBounds, SubSliceInBounds, RawPointerSafety
		std::size_t kind_overflow     = 0;  // ArithmeticFits, SignedDivisionFits, ConversionPreservesValue, AutomaticExtentFits, AutomaticAllocationFits
		std::size_t kind_shift        = 0;  // ShiftCountInRange
		std::size_t kind_div_zero     = 0;  // DivisorNonzero
		std::size_t kind_float_to_int = 0;  // FloatToIntFits
		std::size_t kind_enum         = 0;  // ConversionProducesValidEnum
		std::size_t kind_requires     = 0;  // RequiresClause
		std::size_t kind_ensures      = 0;  // EnsuresClause
		std::size_t kind_assert       = 0;  // Assert
		std::size_t kind_invariant    = 0;  // LoopInvariant, StructInvariant, RefinementHolds
		std::size_t kind_decreases    = 0;  // TerminationDecreases
		std::size_t kind_other        = 0;  // PossibleCondition, NonredundantRequires

		// Breakdown by witness / discharge tier (read-only from ProofCertificate):
		std::size_t witness_interval    = 0;
		std::size_t witness_farkas      = 0;
		std::size_t witness_rup         = 0;
		std::size_t witness_float       = 0;
		std::size_t witness_enum        = 0;
		std::size_t witness_const       = 0;
		std::size_t witness_domain_step = 0;

		// Tier-2 SMT activity (0 on warm function-cache hits):
		std::size_t smt_queries    = 0;
		std::size_t smt_proved     = 0;
		std::size_t smt_cache_hits = 0;
	};

	struct ProofExplainReport
	{
		std::string                       module_name;
		bool                              proved                      = false;
		bool                              codegen_eligible            = false;
		bool                              codegen_attempted           = false;
		bool                              codegen_succeeded           = false;
		bool                              checked_exports             = false;
		bool                              minimal_tcb_requested       = false;
		bool                              minimal_tcb_passed          = false;
		bool                              kernel_verified             = false;
		std::size_t                       kernel_total_obligations    = 0;
		std::size_t                       kernel_elementary_verified  = 0;
		std::size_t                       kernel_domain_step_accepted = 0;
		std::size_t                       prover_trusted_steps        = 0;
		std::size_t                       rejected_obligations        = 0;
		std::vector<FunctionProofExplain> functions;
	};

	std::string FormatProofExplainText(const ProofExplainReport& report);
	std::string FormatProofExplainJson(const ProofExplainReport& report);

	struct VerificationProofResult
	{
		struct Statistics
		{
			std::size_t functions_analyzed                = 0;
			std::size_t functions_cached                  = 0;
			std::size_t functions_reproved                = 0;
			std::size_t function_summaries_computed       = 0;
			std::size_t guarded_summaries_computed        = 0;
			std::size_t guarded_summary_cases             = 0;
			std::size_t guarded_summary_budget_fallbacks  = 0;
			std::size_t block_transfers                   = 0;
			std::size_t call_transfers                    = 0;
			std::size_t call_contracts_checked            = 0;
			std::size_t fixed_point_budget_exhaustions    = 0;
			std::size_t narrowing_rounds                  = 0;
			std::size_t region_range_updates              = 0;
			std::size_t terms_interned                    = 0;
			std::size_t peak_fact_chunks                  = 0;
			std::size_t fact_arena_pages                  = 0;
			std::size_t worker_threads_used               = 1;
			std::size_t smt_queries                       = 0;
			std::size_t smt_proved                        = 0;
			std::size_t smt_counterexamples               = 0;
			std::size_t smt_cache_hits                    = 0;
			std::size_t smt_unknowns                      = 0;
		};

		std::vector<Diagnostic>                     diagnostics;
		std::vector<VerificationObligationOutcome> outcomes;
		ProofCertificate                            certificate;
		KernelVerifyResult                          kernel_result;
		std::vector<FunctionProofExplain>           function_reports;
		Statistics                                  statistics;
		std::size_t                                 unresolved_count = 0;
		bool                                        checked           = false;
		bool                                        complete          = false;
		bool                                        supported         = true;
		bool                                        cancelled         = false;
	};

	struct ProofOptions
	{
		// 0 = auto parallel (>= 4 functions), 1 = sequential, >1 = explicit thread count.
		unsigned                  max_threads   = 0;
		SmtOptions                smt;
		std::string               cache_path;
		std::string               function_cache_dir;
		std::string               target_triple;
		ProofCache*               shared_cache   = nullptr;
		FunctionProofCache*       function_cache = nullptr;
		const std::atomic<bool>*  cancel_flag     = nullptr;
		bool                      strict_kernel   = false;
		bool                      collect_explain = false;
	};

	// Proves the safety operations encoded in VerificationIR.  It has no AST
	// access; every fact, control-flow edge, effect, and diagnostic location must
	// come from the compact IR and its source provenance.  Obligations unresolved
	// by Tier-1 abstract interpretation fall back to the configured Tier-2 SMT
	// backend (with backward fact slicing and optional persistent VC caching).
	VerificationProofResult ProveVerificationIR(
		const VerificationModule& module,
		const ProofOptions&       options
	);

	VerificationProofResult ProveVerificationIR(
		const VerificationModule& module,
		unsigned                  max_threads = 0
	);
}  // namespace Rhenium
