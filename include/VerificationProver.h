#pragma once

#include "ProofCache.h"
#include "SmtSolver.h"
#include "Source.h"
#include "VerificationIR.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace Rhenium
{
	enum class VerificationObligationKind : std::uint8_t
	{
		ArithmeticFits,
		DivisorNonzero,
		SignedDivisionFits,
		ShiftCountInRange,
		ConversionPreservesValue,
		ConversionProducesValidEnum,
		IndexInBounds,
		SubSliceInBounds,
		RawPointerSafety,
		RequiresClause,
		EnsuresClause,
		Assert,
		TerminationDecreases,
		LoopInvariant,
		StructInvariant,
		PossibleCondition,
		NonredundantRequires,
		AutomaticExtentFits,
		AutomaticAllocationFits,
	};

	struct VerificationObligationOutcome
	{
		VerificationObligationKind kind = VerificationObligationKind::ArithmeticFits;
		SourceSpan                 span;
		bool                       proved = false;
	};

	struct VerificationProofResult
	{
		struct Statistics
		{
			std::size_t functions_analyzed                = 0;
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
		Statistics                                  statistics;
		std::size_t                                 unresolved_count = 0;
		bool                                        checked           = false;
		bool                                        complete          = false;
		bool                                        supported         = true;
	};

	struct ProofOptions
	{
		// 0 = auto parallel (>= 4 functions), 1 = sequential, >1 = explicit thread count.
		unsigned    max_threads = 0;
		SmtOptions  smt;
		std::string cache_path;
		ProofCache* shared_cache = nullptr;
	};

	const char* VerificationObligationKindName(VerificationObligationKind kind);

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
