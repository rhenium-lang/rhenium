# Prover audit and target architecture

Status: Phases 0 through 3 and Roadmap Passes 1 through 6 are complete:
signed+unsigned `i128` intervals, linear equivalence-class aliases, `struct`
invariants, tagged `union`s, sub-slices, lexical lifetimes, `defer`, linear
`consume` handles, `ensures`/`old`/`assert`, `modifies`/`reads`, `decreases`,
pure `spec`, `lemma`, bounded `forall`, binary `.rhi` v2 interfaces, parallel
per-function verification, Tier-2 SMT fallback with backward fact slicing and
deterministic `rlimit`, persistent content-addressed VC proof cache, verified
counterexamples + `--diagnostics=json`, async cancellable per-function
incremental proving in `rhenium-lsp`, refinement `where` types + `must_use`,
IEEE `FloatRange` finiteness/range proofs and proved float-to-integer rounding,
DWARF debug info (`-g`), explicit `unsafe` blocks + standalone `libclang` C API
importer (`rhenium-c-import`), fallible `T[n] buf else { ... };` runtime
arrays (`--no-abort-alloc`), and static call-graph stack budgets
(`stack_limit N`, `--max-stack-bytes=N`). Proof-certificate kernel separation
and expanded differential fuzzing remain in Pass 7 (see `audit-and-roadmap.md`).

## Executive assessment

The proof gate elaborates the typed AST into a deterministic, compact
VerificationIR and verifies that IR before analysis. The authoritative prover
has no AST access. It is a reduced-product abstract interpreter over typed
terms, explicit basic blocks, SSA values, dense places, and place/region
effects. It now combines intervals, affine inequalities/equalities, known
bits, congruences, sequence-length facts, helper-result relations, widening,
narrowing, and bounded recurrence discovery. It handles the Phase 2 Base64,
binary-search, and complementary-minimum acceptance cases without proof-only
branches. It is not yet a general theorem prover, SMT engine, or memory SSA
implementation. The confirmed stale-fact, contract-purity, and safe-call
`noalias` defects continue to fail closed.

Soundness repairs must precede more ambitious inference. A powerful solver
cannot compensate for a control-flow model that omits a control-flow or write
edge.

The target is a layered verifier:

```text
typed AST and resolved declarations
          |
          v
VerificationIR: dense IDs + CFG + SSA values + effects + provenance
          |
          v
structural IR verifier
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

The frontend resolves every name expression to its declaration. A single
lowering pass then assigns dense `FunctionId`, `SymbolId`, `BlockId`, `ValueId`,
`PlaceId`, `RegionId`, type, string, instruction, edge, and origin IDs. The IR
stores these records in contiguous tables. Append-only lowering lookups use
flat open-addressed storage rather than node-allocating maps. Every
proof-relevant instruction, terminator, edge, symbol, and block carries source
provenance.

Before proof, the structural verifier checks dense and valid IDs, terminators,
edge ownership and predecessor sets, phi inputs, instruction ownership,
use-before-definition, block dominance, types, effect ranges, checked/wrapping
metadata, and provenance-parent ordering. Malformed IR never reaches abstract
interpretation.

The IR prover hash-conses proof-relevant SSA values and places into a flat term
arena. Symbol terms use `(FunctionId, PlaceId)`, operation terms use enums and
child IDs, and checked-versus-wrapping semantics remain explicit. It does not
print, concatenate, or reparse expressions, and it cannot consult AST
addresses.

The current fact state contains:

- inclusive unsigned intervals keyed by normalized term IDs; endpoints use a
  compact host word, while comparisons can bound an unsigned integer of any
  declared width within the compiler's current `u64` literal-magnitude surface;
- structural `index < slice.len` and `index <= slice.len` relations;
- sorted `left <= right` and strict `left < right` relations;
- normalized affine expressions with signed 128-bit intermediate constants,
  a bounded difference-constraint/Fourier-Motzkin reduction, and equality
  substitution;
- known-zero/known-one masks for unsigned widths through 64 bits;
- exact and modular congruences, including facts learned from `%` comparisons
  and fixed-step loop updates;
- a reduced product that exchanges interval, affine, known-bit, congruence,
  and length information;
- minimum slice lengths and slice-length intervals;
- captured runtime-array length intervals and scalar sources;
- explicit nonzero scalar-term facts;
- condition and `requires` refinements;
- cached exact result expressions and compact guarded-result cases for pure,
  total, acyclic scalar helpers;
- arena-backed conditional value sources that retain a call result's bounded
  relation to its arguments across scalar assignment and ordinary `if` edges;
- symbolic result upper bounds intersected across all reachable helper returns
  and rebound to stable, unwritten actual argument terms at calls.

When multiple domains describe the same value, evaluation intersects them.
Thus a broad relational refinement cannot overwrite a stronger static array
length or captured runtime extent. For unsigned subtraction, a proved
`right <= left` relation supplies the correlated interval
`0 <= left - right <= left`; the evaluator does not incorrectly take the
Cartesian product of two independent operand intervals.

Calls bind actual facts to formal place-term IDs. The same evaluator is then
used for `requires` and body inference; contract substitution is not a parallel
string/path evaluator. One declaration summary is computed and cached rather
than reinterpreting the body independently at every call site.

IR instruction transfer emits obligations for indexes, non-wrapping
arithmetic, value-preserving conversions, closed-enum validity, zero divisors,
signed division overflow, shift counts, raw pointer operations, automatic
allocation sizes, and called-function preconditions. A lexical
`wrapping { ... }` block suppresses only overflow/conversion-preservation
obligations; division-by-zero, shift-count, bounds, and memory obligations stay
active. The type checker rejects every actual function call in that region.

IEEE floating constants, arithmetic, comparisons, `finite(x)`, rounding calls
(`trunc`, `floor`, `ceil`, `round`), and integer/float conversions use
dedicated VerificationIR tags tracked by the `FloatRange` IEEE-754 abstract
domain (tracking NaN/infinity flags and conservative `[lower, upper]` bounds
per format). Float-to-integer conversion emits `FloatToIntFits` obligations
proving finiteness and exact destination-width bounds without exposing raw
LLVM `fptosi`/`fptoui` UB.

Branches carry and join complete edge states. A bounded CFG worklist iterates
loops and backward `goto` edges to a fixed point with delayed widening, then
performs sound forward-swept narrowing. Normal
condition-false, `break`, `continue`, `goto`, case, and default edges remain
explicit and join only at their real target blocks. Short-circuit and
conditional expressions lower to blocks and phi values. Resolved stores and
calls carry place/region effects, and writes invalidate every term that depends
on the affected dense place. A fixed-point budget exhaustion fails closed.

For a loop with one static backedge, the prover records uniform checked
constant-step updates. When two unsigned cursors start at zero and advance by
fixed positive amounts on every path, it derives their scaled equality,
division form, and modular spacing. Candidate relations are admitted only
after all incoming edges are represented. Conditional/nonuniform updates,
multiple backedges, wrapping updates, and unsupported recurrences are rejected
as candidates rather than guessed.

Fact tables are sparse ID-indexed copy-on-write chunks allocated from paged,
per-prover arenas. Common relation sets stay in small inline arrays and spill
only when needed; they remain sorted so joins and equality checks are linear.
Proof-query caches and dependency traversals use generation-stamped dense
scratch storage. Top-level function analyses reuse arena pages. These choices
avoid per-fact map nodes, per-chunk smart-pointer control blocks, and repeated
recursive walks over the same term DAG.

Runtime-sized local arrays carry a captured length interval. The prover checks
extent arithmetic and byte-size multiplication as separate obligations. On
the current 64-bit target, the declared `u32` domain alone proves that any
successfully evaluated `u32` extent times a four-byte element fits `usize`;
failure to prove arithmetic inside the extent therefore does not produce a
second allocation-size diagnostic. The LLVM backend gives runtime arrays
structural lexical cleanup. This is a safe ownership mechanism, but it is not
yet the general region/provenance/lifetime domain needed for arbitrary views or
raw pointers.

The remaining precision limits are fact-domain limits, not missing source CFG.
The current engine still cannot generally represent or infer:

- interval endpoints or literal magnitudes above `u64.max`, despite preserving
  wider declared LLVM integer widths;
- floating ranges, finiteness, NaN classification, and relations;
- general signed wrap-aware intervals;
- nonlinear polynomial relations between independently varying terms;
- general bounded path disjunctions or complete disequality sets beyond the
  guarded-result cases cached for small scalar helpers;
- conditional, multi-backedge, nonzero-origin, or nonlinear recurrences;
- a relational postcondition of a helper that contains a loop, `goto`, or
  recursive call;
- memory contents, sub-slice offsets, or general pointer provenance.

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
    usize position = 0usize;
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
    usize position = 0usize;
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
Non-exported functions have internal linkage. An `export c`, `export c++`, or
`extern` declaration is the explicit foreign ABI boundary whose non-Rhenium
caller must honor the published contract. General sub-slice offset/extent proofs remain a
Phase 5 extension because sub-slice construction is not in the accepted safe
subset.

### Resolved: contract definedness and purity

The prover checks indexing, arithmetic overflow, conversions, division, and
shifts in every `requires` expression before assuming it, including contracts
on uncalled `extern` declarations. Short-circuit paths are respected both when
proving a declaration and when rebinding its contract at every call site. A
straight-line entry contract uses the allocation-free fast path; a
short-circuit contract evaluates only the contract CFG and stops at its final
`requires`, never reinterpreting the callee body. The type checker permits calls
in contracts only to defined, transitively pure helpers; external calls, hosted
I/O, recursion or loop/jump control flow without a totality proof,
caller-visible writes, runtime allocation, and memory stores are rejected.

## Completeness and scalability gaps

### Fact domain

- Unsigned intervals only; signed values are mostly unknown.
- Compact interval endpoints and source literals stop at `u64`, despite wider
  source integer types. Comparisons can nevertheless place a wider unsigned
  term inside a precise `u64`-bounded interval, and checked arithmetic then
  uses the actual declared width.
- No wrap-aware bit-vector intervals; a wrapping result that exceeds the
  nonnegative host interval is conservatively forgotten.
- A wrapping affine operation is treated as its mathematical counterpart only
  when operand intervals prove that the concrete operation does not wrap.
- Known-bit masks currently cover unsigned widths through 64 bits.
- Congruences use a compact `u64` modulus/residue and intentionally forget
  unsupported wrapping or oversized forms.
- Affine normalization supports checked add/subtract, constant multiply, and
  constant left shift. Bounded elimination is deterministic and deliberately
  incomplete once a state exceeds its constraint/term budgets.
- Almost no disequality reasoning beyond `value != 0`.
- No bounded disjunctions or path predicates.
- Local automatic arrays have one conservative scalar-leaf interval per
  region and a bounded Pascal-recurrence certificate. There is still no
  general per-index array theory, pointer-origin, provenance, or alias model.
  Runtime automatic-array lifetime is handled structurally by type
  restrictions and codegen scope cleanup rather than represented in proof
  facts.

### Control flow

- Every accepted source control-flow construct has explicit VerificationIR
  blocks and edges. This includes short-circuit expressions, conditional
  expressions, `break`, `continue`, C-style and range loops, `goto`, labels,
  and `match` cases/defaults.
- Loops and backward `goto` edges use a worklist fixed point, early delayed
  widening, and bounded narrowing. Uniform fixed-step recurrences over one
  static backedge produce affine and congruence candidates; all predecessors
  are joined before a candidate is used.
- Loop conditions, stable length bounds, checked monotone stores, and accepted
  recurrences act as automatic invariant candidates. Explicit `invariant`
  remains necessary for conditional, multiple-backedge, or unsupported
  relations.
- The current transfer joins one abstract state per block. It has no bounded
  path disjunction and does not accumulate exclusions for a `match` default.
- Unreachable blocks are represented and structurally verified, but carry no
  proof input unless an edge reaches them.

### Names and expressions

- Dense function/place identity and hash-consed typed term IDs are proof keys;
  lexical shadowing is supported and covered by stale-fact regressions.
- The term DAG is scoped to one prover run and uses only VerificationIR IDs,
  never AST addresses or source spellings.
- Terms preserve tree shape. Proof queries normalize affine add/subtract,
  constant multiply/shift, substitute proved equalities, and exploit modular
  spacing, but there is not yet general commutative congruence closure or an
  e-graph rewrite system.
- Branch states share sparse ID chunks through arena-backed copy-on-write
  tables. Relations use sorted inline storage. Relevant-fact slicing and
  immutable state deltas could reduce copying further in very large CFGs.

### Functions

- General declared postconditions do not exist.
- Acyclic scalar helper CFGs receive one cached declaration summary. A single
  reusable result expression is retained when safe. Small multi-return helpers
  additionally receive at most eight `(guard, result)` cases over a shared,
  hash-consed term DAG. At a call, formal places are substituted with actual
  terms once. A decidable guard selects an exact arm; otherwise the remaining
  cases become one bounded conditional source rather than being guessed or
  collapsed to an unrelated interval.
- Guarded summaries are restricted to functions already marked transitively
  pure and whose reachable CFG is structurally total and acyclic. The first
  tier admits only scalar parameters/results and rejects source-level stores,
  allocation, pointer/aggregate places, external or recursive calls, `out`,
  loops, and unsupported effects. Synthesized parameter materialization is not
  treated as a source-level write.
- Summary construction has explicit limits: 64 blocks, 128 edges, 256
  instructions, eight scalar parameters, eight guarded results, and 128
  reachable term nodes. Path construction, symbolic-source resolution, and
  each call-site rewrite are separately capped at 128 term steps. Exceeding any
  limit returns unknown. Records use inline fixed-capacity storage and the
  common term/fact arenas; calls use fixed rewrite scratch and never traverse
  the callee body.
- Parameters assigned by a helper and actual terms invalidated by an `out`
  effect are excluded from caller-relative upper bounds. An earlier
  declaration-wide numeric interval could carry an uncertified lower bound
  into a caller and incorrectly prune a reachable edge; those ranges remain
  removed unless a substitutable or guarded relational source certifies them.
- Helper-result bounds participate in the ordinary affine reduced product. For
  example, `min(k, n - k)` records `result <= k` and
  `result <= n - k`; together with the checked subtraction relation and the
  declared `u32` domain, those generic facts prove `result + 1u32` from
  `k <= n` alone. There is no `min` spelling or AST special case.
- Summaries are computed once per declaration and cached for the prover run.
  They are not yet serialized for incremental builds or represented as general
  relational formulas.
- There are local place/region effect records, but no cached interprocedural
  frame or modified-region summary.
- There is no call-graph SCC analysis for recursion or mutually recursive
  summaries.

### Proof search and diagnostics

- VerificationIR and the normalized typed term DAG supply identity, explicit
  control flow, structural dependency, affine normalization, bounded
  elimination, and modular/known-bit reductions, but not yet a general logical
  normalization system.
- There is no general congruence-closure rewrite engine, SAT/SMT backend,
  general induction, or lemma mechanism. The abstract interpreter synthesizes
  stable monotone bounds and a conservative subset of paired fixed-step
  recurrences.
- Failure reports the unmet obligation but no counterexample, relevant path,
  derived fact chain, or smallest missing precondition.
- Regression tests cover malformed IR, CFG edge kinds, phi/dominance failures,
  shadowing, effects, every audited control-flow defect, checked/wrapping
  arithmetic, contract safety, call-site disjointness, exact LSP provenance,
  tiny-width exhaustive arithmetic, deterministic generated programs, and a
  many-call scaling case, affine complementary bounds, allocation diagnostic
  independence, known-bit contradictions, modular loop facts, safe narrowing,
  and rejection of nonuniform recurrence candidates.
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

The CFG prover retains entry upper-bound and captured-length facts for an
unsigned place only when every reaching transfer preserves them. Increasing,
opaque, `out`, or potentially wrapping writes invalidate the dependent terms.
Both `while` and C-style `for` use ordinary edge transfer; the latter sends
`continue` to its iteration block before the next header. Explicit invariants
are checked on entry and every back/continue edge, then assumed at the header.

### Explicit jumps are joins

`goto` introduces no proof fact. Every reference lowers to a dense label block.
The prover joins fallthrough and all explicit predecessor states; backward
edges iterate to a fixed point with delayed widening. If the fixed-point budget
is exhausted, proof is marked unsupported and compilation fails.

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

VerificationIR preserves this distinction with separate checked and wrapping
operation kinds, plus explicit wrapping provenance, rather than a mutable
global option. Checked nodes generate fit assertions; wrapping nodes generate
exact-width terms. The IR verifier structurally rejects calls in a wrapping
region as a second defense behind type checking.

### Automatic storage and stack safety

`T[count] value;` promises automatic lexical lifetime, not a particular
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

The typed AST is elaborated once into compact per-function VerificationIR
before proof begins. This is now the sole input to the proof engine.

### Identity and storage

- Dense `FunctionId`, `SymbolId`, `ValueId`, `BlockId`, `PlaceId`, and
  `RegionId` integers are deterministic within a module.
- Blocks, instructions, operands, phi inputs, edges, effects, strings, types,
  and source-provenance records use flat contiguous tables.
- Normalized logical terms are hash-consed in a flat term arena so repeated
  expressions share storage.
- Facts use sparse ID-indexed arena chunks and inline relation sets rather than
  copied string or term hash maps.
- Source spans and parented origins survive lowering into exact CLI and LSP
  diagnostics.

The structural verifier independently checks the invariants above, including
dominance and phi predecessor completeness. Human-readable dumps make CFG and
provenance lowering deterministic and testable.

### Control flow and effects

The IR makes accepted behavior explicit:

- basic blocks, conditional edges, phi values, return edges;
- distinct normal, `break`, and `continue` loop edges;
- `goto` edges and label blocks with all predecessors represented;
- left-to-right short-circuit and conditional-expression blocks;
- calls with read/write region effects;
- loads, stores, slice origins/lengths, and conservative place/region effects;
- exact-width bit-vector operations matching LLVM lowering.

Internal edge assumptions are generated from `if`, loop conditions, `match`,
and `requires`. Internal assertions represent safety obligations. These are IR
operations, not new source statements.

Full memory SSA, offset/extent region relations, interval magnitudes above
`u64.max`, and solver-ready verification conditions remain later work. Their
absence is fail-closed and does not route proof back through the AST.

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

The implemented Phase 2 subset does the following at each loop header:

1. Join every entry and back edge, including each `continue`.
2. Iterate abstract transfer functions to a fixed point.
3. Use widening for termination, followed by narrowing for precision.
4. Derive recurrences from phi values and assignments.
5. Generate bounded candidates from loop conditions, entry contracts,
   sequence lengths, uniform affine recurrences, and congruences.
6. Admit a recurrence only for one static backedge with the same checked
   constant update on every path; otherwise forget it.
7. Treat each `break` state as a separate exit; apply the negated condition
   only to the normal exit.

This infers the Base64 cursor ratios and congruences and the canonical
half-open binary-search bounds without proof-only runtime branches. General
candidate generation, induction, multiple-backedge recurrence solving, and
counterexample-guided refinement remain later work.

### Bounded array-region inference

Array reasoning is layered so common local algorithms do not immediately pay
for a general array theory or create one fact per element:

1. Every non-escaping local array region carries at most one whole-region
   interval. Zero-initialization starts it at `[0, 0]`; an indexed store joins
   the stored value into that interval; an unknown or aliased write forgets it.
   Indexed reads consume the shared interval. This proves uniform fills and
   simple bounded accumulations with state proportional to regions, not array
   length.
2. A whole-region interval is deliberately not used to prove in-place Pascal
   updates. Repeatedly joining `a[c] + a[c - 1]` would double the bound at every
   abstract iteration and is too imprecise. A bounded recurrence recognizer
   instead attaches one compact envelope certificate to a local region. Its
   proof can be viewed as two segments around the descending cursor, but the
   implementation stores only dense IR IDs and the recurrence descriptor,
   never an entry for each index.
3. The first schema is the Pascal envelope. It recognizes the IR shape
   `a[c] = a[c] + a[c - 1]` under a checked `c > 0` descending loop, an unsigned
   counted outer loop with an acyclic preheader, zero-initialized automatic
   storage, and no competing writes or aliases. Each in-bounds descending
   prefix updates a cell at most once per outer pass. Skipping any update can
   only reduce nonnegative values, so the entire region is componentwise
   bounded by the full Pascal row.
4. The certificate evaluates mathematical binomial bounds in a fixed two-word
   compiler integer and applies Pascal's identity as a checked recurrence
   theorem. It authorizes an addition only when the resulting row fits the
   element type. No runtime check is emitted and no source function name is
   recognized. `binomial_fits(n, k, limit)` lowers to a dedicated formal term;
   it is not a runtime call. Endpoint identities, symmetry, and monotonicity
   justify a pair-specific bound when the region's maximum column is proved no
   greater than both `k` and `n - k`.

For `u32`, the declaration-wide conservative fast path is `n <= 34` because
`binomial(34, 17) == 2_333_606_220`, while
`binomial(35, 17) == 4_537_567_650 > u32.max`. The pair-specific refinement
uses `requires binomial_fits(n, k, u32.max)` and the inferred complementary
minimum bounds, so safe off-center pairs with larger `n` do not accept the
all-columns restriction.
The implementation has strict block, edge, instruction, and descriptor budgets
and falls back to unknown when a CFG, alias, or update is not covered.

### Solver fallback

Phase 3 will send only unresolved verification conditions through a
backend-neutral incremental solver interface supporting, in stages:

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
- half-open binary search with inferred `first <= middle < last <= values.len`;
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

### Phase 1: verification IR and parity — complete

- Dense semantic IDs, CFG blocks/edges, SSA values and phi inputs,
  place/region effects, and parented source provenance are implemented.
- Every accepted control-flow construct lowers deterministically, including
  short circuiting, conditional expressions, both loop forms, `break`,
  `continue`, `goto`, labels, and `match`.
- A standalone verifier checks IDs, ownership, terminators, predecessors, phi
  completeness, dominance, types, effects, arithmetic metadata, and
  provenance before proof.
- Checked and wrapping arithmetic are distinct operations, and calls inside a
  wrapping region are rejected structurally.
- The interval, relation, length, nonzero, effect-invalidation, contract, and
  helper-summary engine runs exclusively over VerificationIR.
- Old/new differential testing covered the former sound subset before the
  atomic cutover. The AST prover and migration telemetry have been deleted;
  there is no fallback traversal.
- Exact diagnostic ranges are tested through IR provenance into the LSP.
  Tiny-width exhaustive checks, deterministic typed-program generation,
  malformed-IR tests, CFG goldens, and a bounded many-call scaling regression
  protect the cutover.
- Lowering lookups are flat/open-addressed, proof terms and query scratch are
  dense, relation joins are linear over sorted sets, dominance uses a compact
  CFG/idom tree, and proof states use reusable paged arenas.

### Phase 2: relational inference and loops — complete

- Compact intervals now refine unsigned terms of any declared width when the
  bound is within the current `u64` literal surface. Known-bit masks,
  congruences, strict/difference relations, normalized affine equalities, and
  bounded linear elimination cooperate as a reduced product.
- Relational helper-return facts combine with checked-arithmetic equalities.
  The acceptance regression `selected = min(k, n - k)` followed by
  `selected + 1u32` is proved from `k <= n` alone for `u32`. The implementation
  is helper-agnostic and operates only on typed VerificationIR terms.
- The worklist widens changing backedges early, then performs sound
  forward-swept narrowing. A conservative recurrence pass infers paired,
  exact-zero, positive fixed-step cursors for a single static backedge and
  derives affine, quotient, and modular facts.
- Base64 encode/decode and canonical half-open binary search contain no
  proof-only bounds branches. Conditional/nonuniform recurrence tests remain
  rejected, and the former wrapping-subtraction and edge-order regressions
  remain covered.
- Runtime-array extent arithmetic and byte-size fitting are independent
  obligations. On the current 64-bit target, a `u32` extent multiplied by a
  four-byte element is discharged from the declared domain, conditional on the
  separate extent-expression proof, so an unproved checked add does not cause a
  cascading allocation diagnostic.

The source literal decoder still caps magnitudes at `u64.max`; replacing that
surface and the compact endpoint representation is distinct from preserving
arbitrary declared integer widths and remains documented as a language limit.

### Phase 2.5: bounded guarded helper results — complete

- Pure, total, acyclic scalar helpers are summarized from VerificationIR as a
  compact ordered set of guarded return terms. Numeric block identifiers are
  not assumed to be topological: a bounded Kahn traversal accepts acyclic
  short-circuit CFGs while rejecting real cycles.
- Nested pure helpers are expanded through their cached summaries. Opaque call
  SSA terms are resolved to hash-consed symbolic sources while the declaration
  summary is built; there is no AST interpretation or source-text matching.
- Calls use fixed-capacity formal-to-actual substitution. Proven guards select
  an exact result. Undecided guards are retained as a conditional term whose
  interval is the safe join of its arms and whose exact arm becomes visible
  after later ordinary control-flow refinement.
- Conditional sources survive scalar assignment in arena-backed fact tables.
  Dependency invalidation removes them when a referenced mutable place is
  written. Joins retain a source only when every incoming state has the same
  relation.
- The Gregorian example now states its date contract as
  `day <= days_in_gregorian_month(year, month)`. Valid leap days compile,
  invalid February and 30-day-month calls fail at compile time, and no
  prover-only branch duplicates the helper's rules.
- Budget, purity/effect, unknown-guard, wrong-arm, nested-helper, many-call
  caching, and native Gregorian regressions cover the tier. A budget fallback
  is unknown and can only reject; it cannot authorize LLVM emission.

### Phase 2.6 -> Pass 4: retired bespoke Pascal recognizer in favor of `spec`/`lemma`/`forall` — complete

- The temporary ~530-line `BuildPascalSummary` recognizer and compiler-hardcoded
  `binomial_fits` intrinsic have been retired and removed from the codebase.
- `examples/n_choose_k.rhn` now proves the complete binomial DP using ordinary
  user-defined `spec choose_bounded`, inductive `lemma`s, and bounded `forall`
  loop invariants, emitting unchecked `add nuw i32` and zero ghost code.
- `ensures` (with `result` and `old(...)`), `modifies`/`reads` frame clauses,
  `decreases` termination proofs, inline `assert`, opaque-by-default contracts,
  binary `.rhi` module interfaces, and parallel per-function verification
  (isolated worker `IRProver` instances merged strictly in function-ID order)
  are implemented and verified under `dev`, `@mode/opt`, and `@mode/opt-asan`.

### Phase 3 (Roadmap Pass 5): solver-backed verification — complete

- Backend-neutral incremental SMT interface (`src/SmtSolver.h`,
  `src/SmtSolver.cpp`) providing both a zero-dependency exact `QF_LIA` backend
  (Dutertre–de Moura Simplex + Branch-and-Bound + DPLL(T) + positive-constant
  `div`/`mod` + small-domain checker + verified counterexample synthesis) and an
  external SMT-LIB2 driver (`z3`/`cvc5`/`bitwuzla`/custom path) invoked **only**
  after Tier-1 abstract interpretation fails.
- Backward fact slicing expands only facts transitively connected to the
  unresolved obligation's leaves (skipping unreferenced `old(...)` snapshots
  and redundant declared-type bounds) under a deterministic `--smt-rlimit`
  budget (never wall-clock timeouts).
- Persistent content-addressed binary VC proof cache (`src/ProofCache.h`,
  `src/ProofCache.cpp`, `"RVC\0"` v1, FNV-1a integrity checksum, atomic write)
  keyed by `(canonical_vc_hash, solver_version)` caches definitive `Unsat` and
  verified `Sat` results across invocations and remaps canonical variable order
  on alpha-equivalent hits.
- Per-function structural IR + opaque-contract fingerprinting
  (`FunctionProofCache`) and cooperative cancellation (`cancel_flag`) enable
  sub-50 ms incremental single-function re-verification and cancellable
  background proving in `rhenium-lsp`.
- Concrete verified counterexamples and structured `--diagnostics=json` output
  are wired into all obligation sites; Tier-1 fast-path obligations
  (complementary-minimum, binary-search, Base64, allocation sizes) continue to
  discharge in microseconds without invoking SMT.

### Phase 4: modular whole-AST summaries & parallel verification — largely complete (Pass 4)

- `ensures`, `old(...)`, `modifies`/`reads` frame conditions, `decreases`
  termination measures, opaque-by-default contracts, binary `.rhi` module
  interfaces, and parallel per-function verification are complete.
- Remaining: automatic relational summary inference for private helpers with
  loops and SCC-level mutual-recursion termination.

### Phase 5: memory and alias proofs — partially complete (Pass 3)

- Half-open sub-slicing (`seq[start..end]`), local/returned/aggregate slices,
  lexical lifetime/escape proofs, `defer`, and linear `consume` handles are
  complete.
- Remaining: general pointer provenance/memory SSA, static call-graph stack
  frame summaries, fallible/caller-supplied allocation, explicit `unsafe`
  blocks, and the deferred [C API import architecture](c-interop.md).

### Phase 6: theorem-prover layer — foundation complete (Pass 4c)

- User-defined `spec` functions, checked `lemma` declarations, and bounded
  `forall` quantifiers have replaced `binomial_fits`.

### Phase 7 (Roadmap Pass 7): proof-checking kernel, differential fuzzing, and translation validation — complete

- Isolated proof-certificate checking kernel (`:rhenium_proof_kernel`,
  `src/ProofKernel.h`, `src/ProofKernel.cpp`) enforced at the Makefile build
  graph boundary to depend only on `:rhenium_source` and header-only
  `VerificationIR.h`—forbidding links to `VerificationProver`, `SmtSolver`,
  `Parser`, `Semantics`, or LLVM.
- `SmtSolver` extracts exact Dutertre–de Moura Simplex conflict-row Farkas
  certificates, Branch-and-Bound `IntBoundSplit` nodes, and DPLL(T)
  `DisjunctionSplit` nodes; `ProveVerificationIR` runs `VerifyProofCertificate`
  on every completed proof; `--emit-certificate[=PATH]` writes binary `.rhcert`
  artifacts auditable offline via standalone `rhenium-verify-cert`, and
  `--strict-kernel` enforces zero `DomainStep` fallbacks.
- Continuous differential fuzzing (`tests/DifferentialFuzz_test.cpp`) validates
  randomized signed/unsigned arithmetic, structs/invariants/unions/sub-slices/
  `ensures`, foreign C/C++ ABI round-trips, IEEE float64/float32 rounding,
  refinements/`defer`/fallible allocations under `--strict-kernel`, and 65
  unsoundness mutants across `-O0` and `-O2` against an independent C++
  reference model.
- Alive2-style LLVM translation validation (`:rhenium_translation_validator`,
  `src/TranslationValidator.h`, `src/TranslationValidator.cpp`,
  `--verify-translation` / `--translation-validator=builtin|alive-tv`) verifies
  pre-opt vs post-`-O2` LLVM IR via module-wide structural safety audits,
  formal Alive2 poison/UB SMT refinement proofs with counterexample
  cross-checking, an exact 1..128-bit LLVM IR differential interpreter, and
  optional external `alive-tv` delegation.

## Fundamental limit

No verifier can automatically infer every true, obscure fact about arbitrary
programs: program verification and sufficiently expressive theorem proving are
undecidable. The practical goal is therefore:

1. infer routine bounds, bit, affine, modular, loop, and summary facts without
   annotations;
2. search aggressively but predictably for harder facts;
3. accept explicit contracts, invariants, and lemmas for the irreducible cases;
4. never confuse failure to prove with permission to generate unsafe code.
