# Prover audit and target architecture

Status: Phase 0 soundness closure implemented and audited on 2026-08-05;
Phases 1 through 6 remain the forward architecture plan.

## Executive assessment

The current `Prover` is a typed-term relational interval checker over the AST
with explicit proof states for control-flow edges and an internal place/region
effect representation. It is useful for bounds, nonzero-divisor, shift-width,
`requires`, and structured scalar helper-result obligations, but it is not yet
a theorem prover or a full SSA verification IR. The confirmed stale-fact,
contract-purity, and safe-call `noalias` defects now fail closed.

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

The current frontend resolves every name expression to its AST declaration.
The prover hash-conses proof-relevant typed AST expressions into a term DAG:
symbol nodes contain that declaration identity, operation nodes contain an
enum plus child IDs and checked-versus-wrapping semantics, and constants and
conversions retain type information. It does not print, concatenate, or
reparse expressions to identify facts.

The current fact state contains:

- inclusive unsigned `u64` intervals keyed by normalized term IDs;
- structural `index < slice.len` relations;
- transitive structural `left <= right` relations with constant-offset
  comparison;
- a reduced-product closure that propagates interval endpoints over retained
  `left <= right` relations;
- minimum slice lengths and slice-length intervals;
- captured runtime-array length intervals and scalar sources;
- explicit nonzero scalar-term facts;
- condition and `requires` refinements;
- conservative result inference through acyclic structured helper bodies,
  including blocks, locals, assignments, branches, matches, and every return;
- symbolic result upper bounds intersected across all reachable helper returns
  and rebound to stable, unwritten actual argument terms at calls.

When multiple domains describe the same value, evaluation intersects them.
Thus a broad relational refinement cannot overwrite a stronger static array
length or captured runtime extent. For unsigned subtraction, a proved
`right <= left` relation supplies the correlated interval
`0 <= left - right <= left`; the evaluator does not incorrectly take the
Cartesian product of two independent operand intervals.

Calls bind actual facts to formal declaration-term IDs. The same evaluator is
then used for `requires` and body inference; contract substitution is not a
parallel string/path evaluator.

The recursive AST walk emits obligations for indexes, non-wrapping arithmetic,
value-preserving conversions, closed-enum validity, zero divisors, signed
division overflow, shift counts, raw pointer operations, and called-function
preconditions. A lexical
`wrapping { ... }` block suppresses only overflow/conversion-preservation
obligations; division-by-zero, shift-count, bounds, and memory obligations stay
active. The type checker rejects every actual function call in that region.

Branches carry and join complete edge states. Loops lower resolved assignments
and calls to place/region effects, forget affected declaration identities,
assume an optional user invariant, and analyze one arbitrary body iteration.
Normal condition-false, `break`, and `continue` states remain distinct until
their proper joins. Labels are keyed by resolved label AST identity; `goto`
edges are iterated to a fixed point with delayed widening and a fail-closed
budget fallback.

Runtime-sized local arrays now carry a captured length interval. The prover
checks their byte-size multiplication, and the LLVM backend gives them
structural lexical cleanup. This is a safe ownership mechanism, but it is not
yet the general region/provenance/lifetime domain needed for arbitrary views or
raw pointers.

This design explains the current proof-only branches in Base64 and binary
search. It cannot represent facts such as:

- `destination_pos * 3 == source_pos * 4`;
- `source_pos % 4 == 0`;
- `first + count <= values.len`;
- `masked & 0x3f <= 63`;
- a relation preserved across two induction variables;
- a relational postcondition of a helper that contains a loop, `goto`, or
  recursive call.

## Soundness and trust-boundary audit

The original audit found four concrete control-flow/effect defects. All four
now have explicit edge/effect repairs and rejecting regression tests. The
eventual CFG/SSA verification IR is still required for scale and stronger
inference, but none of these confirmed stale-fact paths is accepted today.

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

The access is now rejected. The prover records each `break` state for its
innermost loop, keeps it separate from the condition-false state, and joins
only the actual exits. A `break` in a nested loop does not affect the outer
loop. This also preserves facts that genuinely hold on both normal and
explicit exits.

### Resolved: effects in short-circuit and conditional expressions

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

The prover now evaluates the bypass and evaluated states separately. Only an
actually selected short-circuit or conditional arm contributes effects, and
the continuation receives the join of the reaching states. An `out` write is
a resolved place effect, so the stale `position == 0` fact cannot survive a
path that calls `mutate`.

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
program is now rejected. Calls and stores lower to typed effects: scalar `out`
arguments write a resolved place, indexed stores and writable slice/pointer
arguments write a region, hosted I/O is observable, and an unresolved
destination is an unknown write. Loop invalidation consumes those effect
records rather than recognizing particular source spellings.

### Resolved: `continue` back edges

Every `continue` records the facts on that exact edge and checks the invariant
of its own innermost loop. A C-style loop joins those states before executing
the iteration clause; a `while` checks them as direct header backedges. An
inner-loop `continue` does not spuriously check an outer invariant.

### Resolved for the current subset: alias promises

Every safe-language call proves each `noalias` memory argument disjoint from
the other memory arguments. The current origin domain proves distinct local
owners, distinct globals, and non-overlap propagated from an enclosing
`noalias` parameter; unknown views and repeated origins are rejected before
LLVM. Every `out` destination is likewise proved disjoint from every other
memory argument, with the fact propagated through enclosing `out` formals.
Non-exported functions have internal linkage. An `export` or `extern`
declaration is the explicit foreign ABI boundary whose non-Rhenium caller must
honor the published contract. General sub-slice offset/extent proofs remain a
Phase 5 extension because sub-slice construction is not in the accepted safe
subset.

### Resolved: contract definedness and purity

The prover checks indexing, arithmetic overflow, conversions, division, and
shifts in every `requires` expression before assuming it, including contracts
on uncalled `extern` declarations. Short-circuit paths are respected. The type
checker permits calls in contracts only to defined, transitively pure helpers;
external calls, hosted I/O, recursion or loop/jump control flow without a
totality proof, caller-visible writes, runtime allocation, and memory stores
are rejected.

## Completeness and scalability gaps

### Fact domain

- Unsigned intervals only; signed values are mostly unknown.
- Magnitudes and facts stop at `u64`, despite wider source integer types.
- No wrap-aware bit-vector intervals; a wrapping result that exceeds the
  nonnegative host interval is conservatively forgotten.
- A wrapping affine operation is treated as its mathematical counterpart only
  when operand intervals prove that the concrete operation does not wrap.
- No known-bit or mask reasoning for bitwise operators and shifts.
- No congruence or divisibility reasoning.
- No affine equalities, difference constraints, or general linear inequalities.
- Almost no disequality reasoning beyond `value != 0`.
- No bounded disjunctions or path predicates.
- No array-content, pointer-origin, provenance, or general alias model. Runtime
  automatic-array lifetime is handled structurally by type restrictions and
  codegen scope cleanup rather than represented in proof facts.

### Control flow

- The AST recursion is not a complete control-flow graph.
- Loops have no fixed-point computation, widening/narrowing, or invariant
  synthesis.
- Control-flow states are still attached to the recursive AST walk rather than
  stored as compact basic blocks and SSA values.
- Backward `goto` edges use delayed interval widening and then a conservative
  all-target fallback when the proof budget is exhausted; narrowing is not yet
  implemented.
- A `match` with multiple live arms drops the entire fact state rather than
  joining it and does not accumulate exclusions from earlier patterns.
- Unreachable states are not represented explicitly.

### Names and expressions

- AST declaration identity and hash-consed typed term IDs have replaced source
  strings as proof keys; lexical shadowing is supported and covered by a stale-
  fact regression.
- The term DAG is currently scoped to one prover run and uses AST addresses as
  symbol identity rather than dense, persistent semantic IDs.
- Terms preserve tree shape but do not yet canonicalize commutative operations,
  reassociate affine expressions, or apply algebraic congruence.
- A branch still copies several `unordered_map<TermId, ...>` objects. This is
  allocation-heavy and unsuitable for very large functions or million-line
  workspaces; dense per-function states and deltas remain necessary.

### Functions

- General declared postconditions do not exist.
- Acyclic structured scalar helpers are reinterpreted for caller argument
  ranges and parameter upper bounds. Numeric ranges are joined and relational
  bounds are intersected across all reachable returns. Loops, `goto`,
  recursion, and unsupported constructs conservatively discard the inferred
  result bound. Parameters assigned by the helper and actual terms invalidated
  by an `out` effect are excluded from caller-relative bounds.
- Helper-result bounds are currently independent. For example, interpreting
  `min(k, n - k)` records `result <= k` and `result <= n - k`, but
  cannot combine those facts with `k + (n - k) == n` to derive
  `result <= floor(n / 2)`. This is a known precision gap, not a reason to add
  a `min`-specific AST rule.
- Inferred summaries are not cached or represented as reusable symbolic
  formulas, so repeated call sites repeat the AST abstract interpretation.
- There are local place/region effect records, but no cached interprocedural
  frame or modified-region summary.
- There is no call-graph SCC analysis for recursion or mutually recursive
  summaries.

### Proof search and diagnostics

- The normalized typed term DAG supplies identity, structural dependency, and
  simple constant-offset traversal, but it is not yet a complete verification
  IR or logical normalization system.
- There is no congruence closure, rewrite engine, SAT/SMT backend, general
  induction, or lemma mechanism. A narrow abstract transfer currently
  synthesizes stable upper bounds for resolved unsigned variables whose loop
  writes are all non-increasing.
- Failure reports the unmet obligation but no counterexample, relevant path,
  derived fact chain, or smallest missing precondition.
- Regression tests cover every audited control-flow/effect defect,
  checked/wrapping arithmetic, contract safety, and call-site disjointness.
  Any newly found soundness defect must gain a rejecting regression before its
  repair.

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

The interim AST prover now retains entry upper-bound and captured-length facts
for an unsigned variable when every write on the loop AST is a recognized
non-increasing transfer. It rejects the candidate on increasing, opaque,
`out`, or potentially wrapping writes. Both `while` and C-style `for` use this
rule; the latter sends `continue` through its iteration transfer before the
next header. The future CFG prover should express the same behavior as ordinary
abstract-interpretation fixed-point discovery rather than a special loop walk.

### Explicit jumps are joins

`goto` introduces no proof fact. Every reference is resolved to a label AST
identity. The prover joins fallthrough and all explicit predecessor states;
backward edges iterate to a fixed point with delayed widening. If the fixed
point budget is exhausted, every label target is analyzed as reachable with no
path-specific facts. The target verification IR retains this behavior with
compact basic blocks and SSA values.

### Checked arithmetic is the default

Ordinary integer arithmetic denotes a mathematical result that must fit the
declared width. Overflow is an internal assertion in the verifier, not a hidden
runtime branch. A contract or an ordinary control-flow edge may prove the
assertion. The LLVM backend emits `nsw`/`nuw` only after this proof gate.

`wrapping { ... }` is the sole source-level opt-in to modulo arithmetic. It is
lexically inherited by nested statements and does not weaken unrelated safety
obligations. Function calls are forbidden inside it so arithmetic mode cannot
silently cross a summary or effect boundary; conversion syntax remains because
its modular destination width is explicit at the operation.

The verification IR must preserve this distinction with separate checked and
wrapping operation kinds, rather than a mutable global option. Checked nodes
generate fit assertions; wrapping nodes generate exact-width bit-vector terms.
Call instructions can therefore be structurally rejected from a wrapping
region during elaboration as a second defense behind type checking.

### Automatic storage and stack safety

`var T[count] value;` promises automatic lexical lifetime, not a particular
storage segment. The implemented conservative lowering is heap-backed:

1. prove the call-free unsigned extent expression and prove
   `extent * sizeof(T) <= usize.max`;
2. evaluate and capture the extent once;
3. allocate zeroed storage, aborting on failure for a nonzero extent;
4. emit reverse-order cleanup on normal scope exit and every `return`, `break`,
   `continue`, or lifetime-ending `goto` edge.

This baseline never feeds an input-sized value to LLVM `alloca`. A stack
promotion is valid only when proof computes a small target-specific maximum.
It should reserve one fixed entry-block slot, even when the declaration is in a
loop, so repeated iterations cannot grow the stack. Promotion must preserve
the same captured length and cleanup-visible lifetime semantics.

Do not conflate memory safety with a guarantee that a finite resource is
inexhaustible. A full stack-availability proof needs target ABI frame sizes,
compiler spill/prologue costs, a call-graph maximum, recursion or termination
depth measures, thread stack-size contracts, and stack probing. Until those
summaries exist, allocation or stack exhaustion is a fail-stop resource
failure, while bounds, lifetime, and byte-size arithmetic remain mandatory
compile-time proofs.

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

The current term DAG has already removed the shadowing restriction and
path-string parsing. The verification IR must retain that property while
replacing transient AST addresses and hash maps with dense, per-function IDs
and states.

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
- Apply algebraic rewrites only under the operation's explicit checked or
  wrapping semantics.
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
- relational return and `out` postconditions over parameters, including
  bounded conditional or disjunctive results;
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
  an interpreter, covering both proved non-wrapping and explicit wrapping
  operations and ensuring every accepted obligation holds in every state;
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
- FNV/CRC-style modulo arithmetic confined to call-free `wrapping` regions;
- bit-mask proofs such as `(byte & 0x3fu8) < 64u8`;
- multi-statement helpers summarized across calls;
- overlapping `noalias` arguments rejected in safe code;
- the unsafe `break` and loop-`out` examples above remain rejected;
- equivalent `continue`, `goto`, and short-circuit-effect cases are rejected
  unless every reaching state proves the obligation.

## Delivery sequence

### Phase 0: close soundness holes — complete

- Explicit edge states cover branches, normal loop exits, `break`, `continue`,
  resolved `goto`, short-circuit operators, and conditional expressions.
- Calls and stores lower to internal place/region effect records; proof facts
  are invalidated by resolved declaration identity.
- Contract operations are proved defined and contract calls are transitively
  pure.
- Safe-language `noalias` call sites and `out` destinations prove disjoint
  origins; `export`/`extern` is the documented foreign ABI boundary.
- Rejecting and precision regressions cover every audited path.

Exit criterion met for the currently accepted safe subset: no known accepted
program can violate a discharged memory-safety obligation. Raw pointers,
general local views, and other operations whose provenance/lifetime proof is
not implemented remain rejected before LLVM.

### Phase 1: verification IR and parity

- Add dense semantic IDs, CFG, SSA, memory-effect placeholders, and provenance.
- Lower checked and wrapping arithmetic to distinct verification operations;
  reject calls structurally within wrapping regions.
- Port the current interval and length checks to the new IR.
- Preserve the implemented typed term identities and lexical shadowing while
  replacing transient AST-address symbol IDs with dense semantic IDs.
- Differentially compare old and new results only on the old sound subset.

### Phase 2: relational inference and loops

- Add arbitrary-width intervals, known bits, congruences, difference
  constraints, and affine equalities.
- Combine relational return facts with normalized checked-arithmetic
  equalities. The acceptance regression is `selected = min(k, n - k)` followed
  by `selected + 1u32`, proved from `k <= n` alone for `u32`; the implementation
  must be helper-agnostic and operate on typed proof terms.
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
- Infer and cache relational summaries for private helpers while keeping
  exported contracts stable. Phase 2 may initially obtain the complementary-
  minimum proof by call-site interpretation; this phase must preserve it
  without reinterpreting the callee.

### Phase 5: memory and alias proofs

- Add regions, provenance, memory SSA, slice subranges, local escape proofs,
  and offset/extent-aware `noalias` obligations beyond whole-object origins.
- Add target frame summaries, bounded automatic-array stack promotion, stack
  probing requirements, and recursion-depth/resource contracts.
- Extend the existing `extern`/`export` boundary with an explicit unsafe
  boundary for raw-memory facts that cannot be proved.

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
