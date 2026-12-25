#pragma once

#include "Source.h"
#include "VerificationIR.h"

#include <cstddef>
#include <cstdint>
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
		};

		std::vector<Diagnostic>                     diagnostics;
		std::vector<VerificationObligationOutcome> outcomes;
		Statistics                                  statistics;
		std::size_t                                 unresolved_count = 0;
		bool                                        checked           = false;
		bool                                        complete          = false;
		bool                                        supported         = true;
	};

	// Proves the safety operations encoded in VerificationIR.  It has no AST
	// access; every fact, control-flow edge, effect, and diagnostic location must
	// come from the compact IR and its source provenance.  When `max_threads` is
	// 0 (default), independent non-imported functions are proved in parallel when
	// there are at least four functions; `max_threads == 1` forces sequential
	// execution.
	VerificationProofResult ProveVerificationIR(
		const VerificationModule& module,
		unsigned                  max_threads = 0
	);
}  // namespace Rhenium
