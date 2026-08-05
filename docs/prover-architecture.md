# Prover audit and target architecture

Status: design plan based on the Rhenium 0.2 implementation audited on
2026-08-04.

## Executive assessment

The current `Prover` is a small unsigned interval and path-fact checker. It is
useful for simple bounds, nonzero-divisor, shift-width, and `requires`
obligations, but it is not yet a theorem prover and it is not currently sound
for every control-flow and effect construct accepted by the language.

Soundness repairs must precede more ambitious inference. A powerful solver
cannot compensate for a control-flow model that omits a control-flow or write
edge.

The target is a layered verifier:

```text
typed AST and symbol IDs
          |
          v
verification IR: CFG + SSA + memory SSA + source provenance
          |
          v
obligations and function summaries
          |
          +--> abstract interpretation and invariant inference
          |
          +--> symbolic simplification and rewriting
          |
          +--> incremental SMT queries for unresolved obligations
          v
proved, or a source-level counterexample and compilation error
```

"Whole AST" must mean that every declaration can contribute a checked summary,
equation, effect, or lemma. It must not mean inlining a million-line program
into one solver query.

## Current implementation

The current fact state contains:

- inclusive unsigned `u64` intervals keyed by source-name strings;
- string-encoded `index < slice.len` relations;
- minimum slice lengths and slice-length intervals;
- condition and `requires` refinements;
- a special summary for a call-free function whose body is exactly one return.

The recursive AST walk emits obligations for indexes, zero divisors, shift
counts, raw pointer operations, and called-function preconditions. Branches
copy the complete fact state and join selected maps. Loops forget names found
by a syntactic assignment-and-`out`-call scan, assume an optional user
invariant, and analyze one arbitrary body iteration. The condition is assumed
false after a loop only when no `break` can provide an alternate exit.

This design explains the current proof-only branches in Base64 and binary
search. It cannot represent facts such as:

- `destination_pos * 3 == source_pos * 4`;
- `source_pos % 4 == 0`;
- `first + count <= values.len`;
- `masked & 0x3f <= 63`;
- a relation preserved across two induction variables;
- a useful postcondition of a multi-statement helper.

## Soundness and trust-boundary audit

The original audit found four concrete control-flow/effect defects. The
`break`-exit and loop-`out` cases are now fixed and retained as rejecting
regression tests. Short-circuit/conditional effects and `continue` back edges
remain release blockers for a compiler claiming that every successful proof
implies memory safety.

### Resolved: loop exit through `break`

The old implementation refined every `while` exit with the negation of the
loop condition, even when execution could leave through `break`:

```rhenium
u8 bad(const u8[] input, usize position) {
    while (position >= input.len) {
        break;
    }
    return input[position];
}
```

The access is now rejected. The interim AST prover detects `break` edges for
the current loop and conservatively withholds the negated condition from the
merged post-loop state. A `break` in a nested loop does not suppress the outer
loop's normal-exit fact. The verification IR still needs distinct exit states
to recover precision when both normal and `break` exits exist.

### Lost effects in short-circuit and conditional expressions

The right side of `&&` or `||`, and both values of `?:`, are analyzed on copied
facts. Their writes are not joined back into the continuation:

```rhenium
extern bool mutate(out usize value);

u8 bad(const u8[] input)
requires input.len > 0usize
{
    var usize position = 0usize;
    true && mutate(position);
    return input[position];
}
```

The stale `position == 0` fact proves the access after `mutate` may have
changed it.

### Resolved: incomplete loop write set

The old loop write scan saw only assignment statements to plain names and
missed writes through `out` calls. A loop condition could consequently be
proved with a value from before the first iteration:

```rhenium
extern void mutate(out usize value);

u8 bad(const u8[] input)
requires input.len > 0usize
{
    var usize position = 0usize;
    while (input[position] != 0u8) {
        mutate(position);
    }
    return 0u8;
}
```

The second condition evaluation may index with an arbitrary value, and this
program is now rejected. The interim scan recursively recognizes scalar names
passed to declared `out` parameters and invalidates dependent interval and
length facts before analyzing an arbitrary iteration. The verification IR
should eventually replace this syntax walk with precise place/region effects.

### Lost `continue` back edges

`continue` is treated as syntactic termination of the current statement path,
but its state is not checked and merged as a loop back edge. A program can
violate an invariant on `continue`, then use the assumed invariant in the next
iteration. This was confirmed with a fixed-size array and a two-iteration
loop.

The next two items are broader specification/trust-boundary gaps. They are
documented limitations today, but must become checked obligations or explicit
unsafe boundaries before the safe subset can make a closed memory-safety claim.

### Trusted alias promises

`noalias` is currently emitted as an LLVM optimization promise without a
call-site disjointness proof. This matches the documented unsafe promise, but
it means the safe-language memory guarantee depends on programmer discipline.
The target safe subset should prove non-overlap from origins, offsets, and
lengths. Unprovable foreign/raw-pointer cases should require an explicit unsafe
boundary.

### Contract definedness and effects

A `requires` expression is type-checked and assumed, but its operations are not
separately proved total and it has no purity/effect restriction. Contracts need
a pure specification expression class and definedness obligations for indexing,
division, shifts, and called specification functions.

## Completeness and scalability gaps

### Fact domain

- Unsigned intervals only; signed values are mostly unknown.
- Magnitudes and facts stop at `u64`, despite wider source integer types.
- No wrap-aware bit-vector intervals.
- No known-bit or mask reasoning for bitwise operators and shifts.
- No congruence or divisibility reasoning.
- No affine equalities, difference constraints, or general linear inequalities.
- Almost no disequality reasoning beyond `value != 0`.
- No bounded disjunctions or path predicates.
- No array-content, pointer-origin, provenance, lifetime, or alias model.

### Control flow

- The AST recursion is not a complete control-flow graph.
- Loops have no fixed-point computation, widening/narrowing, or invariant
  synthesis.
- `break` exits are conservative but lose precision when normal and explicit
  exits coexist; `continue` and short-circuit expression edges remain
  incomplete.
- Targeted labels are conservative joins that discard local/mutable facts;
  arbitrary `goto` predecessors need CFG fixed-point analysis for precision.
- A `match` with multiple live arms drops the entire fact state rather than
  joining it and does not accumulate exclusions from earlier patterns.
- Ternary and short-circuit side effects are not merged.
- Unreachable states are not represented explicitly.

### Names and expressions

- Facts use source strings instead of declaration and SSA value identities.
- Shadowing is rejected solely to protect that representation.
- Arithmetic paths are encoded by concatenating strings such as `index+3`,
  then reparsed with substring allocation and `stoull`.
- A branch copies several `unordered_map<string, ...>` objects. This is both
  allocation-heavy and unsuitable for very large functions or million-line
  workspaces.

### Functions

- General postconditions do not exist.
- The only inferred result summary is a call-free, single-return expression.
- There is no effect, frame, alias, or modified-region summary.
- There is no call-graph SCC analysis for recursion or mutually recursive
  summaries.
- Caller information cannot be used through a multi-statement pure helper.

### Proof search and diagnostics

- There is no normalized logical term representation.
- There is no congruence closure, rewrite engine, SAT/SMT backend, induction,
  or lemma mechanism.
- Failure reports the unmet obligation but no counterexample, relevant path,
  derived fact chain, or smallest missing precondition.
- Existing semantic tests cover successful simple cases, but not the soundness
  defects above.

## Source-language policy

### Ordinary `if` carries facts

There is no separate `guard` statement. It duplicated an ordinary conditional
with a terminating branch and has been removed. These two concerns remain
distinct:

- `requires` is a zero-runtime caller obligation and a callee entry fact;
- `if` is executable control flow, and its true and false edges carry facts.

For example:

```rhenium
if (position >= input.len) {
    return ParseError.end_of_input;
}
return input[position];
```

The verifier must derive `position < input.len` on the only reaching edge.

### Loop conditions are already facts

The loop condition is automatically true on every body-entry edge and false
only on the normal condition-false exit. It must never be repeated merely to
communicate it to the prover.

Explicit `invariant` remains an escape hatch for a genuinely additional
inductive relation. The compiler should infer common invariants and may report
a redundant annotation when an invariant is implied by the header facts.

### Explicit jumps are joins

`goto` introduces no proof fact. Every referenced label is an alternate-entry
join. The interim AST prover safely resets local and mutable facts there while
retaining immutable function-entry contracts; this handles both forward and
backward jumps without reusing lexical fallthrough facts. The target CFG
prover should instead join all predecessor states and iterate backward edges to
a fixed point, recovering precision without weakening safety.

### Future specification surface

Powerful modular verification needs a small specification language in addition
to `requires`:

- `ensures` for result and `out` postconditions;
- `modifies`/`reads` frame summaries for memory effects;
- `pure` or `spec` functions usable as mathematical definitions;
- `decreases` for recursive termination arguments;
- proof-only `lemma` declarations and bounded/controlled quantification.

These constructs add mathematical information; they do not add hidden runtime
checks or an ownership system. There should be no source-level unchecked
`assume` in safe code.

## Verification IR

The typed AST should be elaborated once into a compact per-function
verification IR before proof begins.

### Identity and storage

- Assign dense `FunctionId`, `SymbolId`, `ValueId`, `BlockId`, `PlaceId`, and
  `RegionId` integers.
- Allocate blocks, instructions, terms, and source-provenance records in
  per-function arenas and contiguous vectors.
- Hash-cons normalized logical terms so repeated expressions share storage.
- Use dense or sparse ID-indexed fact tables and delta states instead of copied
  string hash maps.
- Preserve source spans and an origin chain on every lowered instruction and
  proof term.

This removes the shadowing restriction and avoids path-string parsing.

### Control flow and effects

The IR must make all behavior explicit:

- basic blocks, conditional edges, phi values, return edges;
- distinct normal, `break`, and `continue` loop edges;
- `goto` edges and label blocks with all predecessors represented;
- left-to-right short-circuit and conditional-expression blocks;
- calls with read/write region effects;
- loads, stores, slice origins/lengths, and memory SSA versions;
- exact-width bit-vector operations matching LLVM lowering.

Internal edge assumptions are generated from `if`, loop conditions, `match`,
and `requires`. Internal assertions represent safety obligations. These are IR
operations, not new source statements.

## Layered proof engine

No single algorithm is best for all Rhenium programs. Use an ordered portfolio
that proves common code cheaply and reserves expensive search for the remainder.

### Normalization and rewriting

- Constant fold with arbitrary-precision host integers.
- Normalize comparisons, casts, `len`, offsets, and exact-width operations.
- Apply checked algebraic rewrites that respect modular arithmetic.
- Use congruence closure and a rewrite/e-graph layer for equal pure terms.
- Track the provenance of every rewrite for diagnostics and proof replay.

### Reduced-product abstract domains

Run a CFG worklist to a fixed point with cooperating domains:

- signed and unsigned wrap-aware intervals for arbitrary bit widths;
- known-zero/known-one bit masks;
- congruences such as `position == 0 (mod 4)`;
- finite constants and disequalities;
- difference constraints such as `x - y <= c`;
- affine equalities between induction variables;
- selected linear inequalities and symbolic sequence lengths;
- a bounded number of disjunctive states before conservative joining.

Domains exchange facts. For example, a known-bit result tightens an interval,
and an interval can discharge a shift or array bound without invoking a solver.

### Loop invariant inference

At each loop header:

1. Join every entry and back edge, including each `continue`.
2. Iterate abstract transfer functions to a fixed point.
3. Use widening for termination, followed by narrowing for precision.
4. Derive recurrences from phi values and assignments.
5. Generate candidate invariants from loop conditions, entry contracts,
   bounds obligations, sequence lengths, affine recurrences, and congruences.
6. Eliminate non-inductive candidates and prove survivors on every back edge.
7. Treat each `break` state as a separate exit; apply the negated condition
   only to the normal exit.

This should infer Base64 cursor ratios and congruences, and the binary-search
relation `first + count <= values.len`, without proof-only runtime branches.

### Solver fallback

Unresolved verification conditions go through a backend-neutral incremental
solver interface supporting, in stages:

- quantifier-free fixed-width bit vectors;
- linear integer arithmetic used for non-wrapping range views;
- arrays and memory-select/store terms;
- uninterpreted pure function summaries;
- controlled nonlinear and quantified queries only when explicitly needed.

Reuse one incremental context per function or call-graph component, cache
canonical queries, and pass only the relevant backward slice of facts. A
timeout or unknown result is an unproved obligation and therefore a compile
error, never permission to emit unchecked LLVM.

Longer term, solver proofs should be translated into certificates checked by a
small verifier kernel. Until then, the solver is explicitly part of the trusted
computing base.

## Interprocedural and whole-program reasoning

Build a dependency graph over functions, globals, enums, specification
functions, and lemmas. Analyze call-graph strongly connected components to a
summary fixed point.

A function summary should contain:

- preconditions and definedness requirements;
- return and `out` postconditions;
- read, write, allocation, and escape effects;
- modified memory regions and frame conditions;
- pointer/slice origin and non-overlap relations;
- purity and termination information;
- dependencies used to invalidate incremental caches.

Private functions may receive inferred summaries and suggested preconditions.
Exported functions should have explicit stable contracts; the compiler must not
silently strengthen their public API based only on current callers.

Pure function bodies may be used as equations. Impure bodies contribute only
their checked summaries, preventing accidental reasoning across hidden writes.
Recursive pure definitions require a termination measure before they can be
unfolded as mathematical functions.

## Memory model without a borrow checker

Memory safety does not require Rust-style ownership syntax, but it does require
an explicit model:

- each object has a region, extent, lifetime, and provenance;
- a slice is `(region, byte/element offset, length, mutability)`;
- indexing proves offset arithmetic and extent containment;
- calls apply effect and frame summaries through memory SSA;
- `out` is a write to a place, not ad hoc deletion of a name fact;
- local escape checking proves that returned/stored views outlive their uses;
- `noalias` creates a call-site non-overlap obligation for the dynamic call;
- raw/foreign memory that cannot be proved belongs behind an explicit unsafe
  boundary.

This is local contract checking and region analysis, not a general ownership or
borrow discipline.

## Predictable performance

The prover must scale independently of how clever its most expensive backend
can be:

- analyze and cache summaries per function;
- invalidate by dependency and body hash for the LSP;
- keep CFG, SSA, terms, and ordinary facts arena-backed and ID-indexed;
- use sparse deltas/copy-on-write chunks for branch states;
- run cheap domains before constructing solver terms;
- send only obligation-relevant slices to the solver;
- cap disjunctions, unfolding, induction depth, and solver time explicitly;
- parallelize independent function/SCC analyses;
- record per-function proof time and peak memory for regression tests.

Proof search must be deterministic under a fixed compiler configuration.
Budgets may change whether a hard theorem is proved, but never whether an
unproved program is emitted.

## Diagnostics

Every obligation should retain:

- its source operation and exact safety rule;
- the reaching CFG path or compact path condition;
- the facts and summaries used;
- the first missing relation;
- a solver countermodel when one exists.

For a failed index proof, diagnostics should show concrete candidate values
such as `position = 8, input.len = 4`, or explain that a loop back edge erased
the needed relation. For a valid but difficult theorem, the compiler should
suggest an `invariant`, `ensures`, or lemma derived from the failed verification
condition rather than a runtime proof-only branch.

## Test strategy

Add several independent layers:

- unit tests for each transfer function, join, widening, and abstract domain;
- CFG tests for every normal/return/break/continue/goto/short-circuit edge;
- regression tests for every confirmed unsound program in this audit;
- exhaustive differential checking of tiny `u1` through `u4` programs against
  an interpreter, ensuring that every accepted obligation holds in every state;
- generated/fuzzed typed ASTs with shrinking for prover/interpreter mismatches;
- solver tests that check both proofs and countermodels;
- end-to-end tests proving that unresolved obligations never reach LLVM;
- million-line and large-function memory/time benchmarks;
- incremental LSP tests that reprove only affected summaries.

Key acceptance programs are:

- Base64 encode/decode with no proof-only bounds branches in its inner loops;
- binary search with inferred `first + count <= values.len`;
- UTF-8 validation using normal short-circuit `if` conditions;
- CRC without a restated loop-condition invariant;
- bit-mask proofs such as `(byte & 0x3fu8) < 64u8`;
- multi-statement helpers summarized across calls;
- overlapping `noalias` arguments rejected in safe code;
- the unsafe `break` and loop-`out` examples above remain rejected;
- equivalent `continue`, `goto`, and short-circuit-effect cases are rejected
  unless every reaching state proves the obligation.

## Delivery sequence

### Phase 0: close soundness holes

- Introduce explicit control-flow edge states, at least as an interim internal
  CFG.
- Preserve separate `break` exit semantics. The interim AST implementation is
  sound but deliberately drops the normal-exit condition when a loop can
  `break`; the CFG will recover a precise join.
- Model every `continue`, return, `goto`, `&&`, `||`, and `?:` effect.
- Replace the interim call-aware assigned-name scan with IR-level place and
  region effects.
- Require contracts to be pure and prove their definedness.
- Add the audit regressions before enabling more source features.
- Either prove `noalias` calls or classify the promise as an explicit unsafe
  boundary in the type system.

Exit criterion: no known accepted program can violate a discharged memory
safety obligation.

### Phase 1: verification IR and parity

- Add dense semantic IDs, CFG, SSA, memory-effect placeholders, and provenance.
- Port the current interval and length checks to the new IR.
- Remove source-name path maps and the shadowing restriction.
- Differentially compare old and new results only on the old sound subset.

### Phase 2: relational inference and loops

- Add arbitrary-width intervals, known bits, congruences, difference
  constraints, and affine equalities.
- Add worklist fixed points, widening/narrowing, recurrence analysis, and
  automatic invariant candidates.
- Remove the temporary proof-only `if` branches from Base64 and binary search.

### Phase 3: solver-backed verification

- Add normalized verification conditions and incremental bit-vector/linear
  arithmetic queries.
- Add relevant-fact slicing, caching, budgets, countermodels, and proof traces.

### Phase 4: modular whole-AST summaries

- Add `ensures`, effects/frame conditions, purity, SCC summary inference, and
  recursion measures.
- Infer summaries for private helpers while keeping exported contracts stable.

### Phase 5: memory and alias proofs

- Add regions, provenance, memory SSA, slice subranges, local escape proofs,
  and checked `noalias` obligations.
- Define the explicit unsafe/foreign boundary for facts that cannot be proved.

### Phase 6: theorem-prover layer

- Add specification functions, lemmas, controlled quantifiers, induction,
  rewrite rules, and proof certificates.
- Keep ordinary compilation automatic-first, deterministic, and fail-closed.

## Fundamental limit

No verifier can automatically infer every true, obscure fact about arbitrary
programs: program verification and sufficiently expressive theorem proving are
undecidable. The practical goal is therefore:

1. infer routine bounds, bit, affine, modular, loop, and summary facts without
   annotations;
2. search aggressively but predictably for harder facts;
3. accept explicit contracts, invariants, and lemmas for the irreducible cases;
4. never confuse failure to prove with permission to generate unsafe code.
