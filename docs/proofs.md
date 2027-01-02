# Type checking and proof analysis

Rhenium has two cooperating semantic passes with separate diagnostics and
separate responsibilities.

## Type checker

The type checker resolves declarations and answers structural questions:

- what declaration does a name denote?
- what exact signedness and width does an expression have?
- is an expression an lvalue, and may it be mutated?
- do call arguments have the declared shapes and qualifiers?
- do all reachable function paths return the declared type?
- is an array, slice, pointer, enum, or bit projection used legally?

It never widens `u8` to `u32`, promotes `float32` to `float64`, equates `bool`
with `u1`, or treats an enum as its underlying integer. An ideal unsuffixed
integer literal may instead acquire a compatible contextual type. The type
checker specializes ideal subtrees structurally on the AST, records the chosen
type on every affected expression, and rejects any ideal integer expression
that reaches a value boundary without a unique concrete type. This is
bidirectional literal fitting, not a conversion between runtime values.

Literal specialization happens before VerificationIR is built. VerificationIR
therefore contains only concrete integer operations: `value + 1` has exactly
the type of `value`, and its checked-add obligation is identical to the one for
an explicitly suffixed literal. The prover never chooses a literal type and
never falls back to a host integer type.

Semantic facts are recorded in `SemanticModel`, including a `Type`, constant
interval, resolved declaration identity, and lvalue/mutability flags for each
expression. Function, global, and enum tables are built before bodies are
checked, so recursion and forward calls have stable symbols.

## Prover

After type checking, the frontend deterministically lowers the typed AST to
VerificationIR. The IR assigns dense IDs to functions, symbols, places,
regions, blocks, SSA values, instructions, effects, edges, types, strings, and
source origins. A structural verifier checks terminators, predecessor/phi
agreement, dominance, IDs, types, effects, checked/wrapping metadata, and
provenance before proof begins. The proof engine consumes only this IR; it has
no AST fallback.

The prover normalizes proof-relevant SSA values and places into an interned
term DAG. A term contains an operation enum, typed child term IDs, or a dense
`(FunctionId, PlaceId)` identity. Facts never key expressions by reprinted
source text or AST addresses, so two shadowed declarations named `value`
remain distinct and an assignment invalidates every composite term that
structurally depends on that place. Operation terms retain checked or wrapping
arithmetic semantics. A wrapping operation participates in affine-order
reasoning only when reaching facts prove that this evaluation cannot wrap.

Its abstract state currently tracks:

- inclusive signed and unsigned 128-bit intervals (`i128`) for scalar terms,
  covering full signed and unsigned 64-bit integer ranges (`i64.min..=u64.max`)
  and exact constants from literals, `.min`/`.max`, and enum cases;
- flat depth-1 equivalence classes (`aliases`) for local copies so long alias
  chains scale linearly (`O(N)`);
- declared integer-width domains, so `u6` proves an index into `T[64]`;
- `index < slice.len`, `index <= slice.len`, and sub-slice length relations;
- sorted strict, non-strict, and constant-disequality scalar relations;
- normalized affine expressions, equality substitution, and bounded
  difference-constraint/Fourier-Motzkin elimination;
- known-zero/known-one masks for unsigned values through 64 bits;
- exact and modular congruences, including `%` refinements and fixed-step loop
  spacing;
- reduced-product propagation across interval, affine, bit, congruence, and
  length domains;
- element facts, bounded `forall` quantified predicates, and disjunctive
  postcondition facts (such as `result < 0 || values[usize(result)] == needle`);
- minimum known lengths and captured intervals/source relations for
  runtime-sized array lengths;
- nonzero scalar-path facts;
- facts introduced by `requires`, `ensures`, `old(...)`, `modifies` frame
  preservation, `struct` invariants, `lemma` calls, `assert` checkpoints, and
  control-flow conditions;
- IEEE-754 floating-point intervals and finiteness (`FloatRange`), refined by
  `finite(x)`, ordered comparisons (`<`, `<=`, `>`, `>=`, `==`, `!=`),
  arithmetic, integer/float conversions, and `trunc`/`floor`/`ceil`/`round`,
  with sound binary32/binary64 boundary rounding checks for `float_to_int_fits`;
- refinement `where` predicates (`refinement_predicate`), checked at every
  construction, assignment, call, and return boundary and assumed on parameters
  and reads;
- pure ghost `spec` summaries with symbolic unfolding and bounded constant
  evaluation.

Independent non-imported functions in a module are verified in parallel using
isolated per-worker prover instances, merging outcomes and diagnostics strictly
in ascending function-ID order for deterministic output. Functions imported via
binary `.rhi` interfaces contribute only their contracts and `pub spec`
definitions and are never re-proved by downstream consumers.

It creates obligations for indexing, sub-slicing, arithmetic overflow,
value-changing conversions, rounded float-to-integer conversions, division/
remainder, shifts, `struct` invariants, refinement `where` predicates, loop
invariants, `decreases` termination measures, `requires` call contracts,
`ensures` postconditions, and `assert` checkpoints. Diagnostics say “proof”
rather than “type” so users know whether to change a declaration or establish a
fact. A proved value-preserving conversion can carry an existing range or
length relation into the converted binding.

The prover also summarizes acyclic helper CFGs over this abstract state. A
single return expression is cached directly when it can be substituted. A
small pure, total, scalar helper with several returns is cached as guarded
results instead:

```text
month == 2 && is_leap_year(year) => result == 29
month == 2                       => result == 28
month in {4, 6, 9, 11}          => result == 30
otherwise                       => result == 31
```

At a call, formal places are replaced by actual typed terms. If a guard is
proved, its exact result is used. If guards remain undecided, the prover keeps
the bounded conditional relation; it does not select an arm or discard the
correlation. A later ordinary `if` may make that relation exact. The helper's
own `requires` clauses must be established before the summary is used.

This is generic VerificationIR analysis rather than recognition of functions
such as `min` or calendar helpers. The guarded tier requires a scalar result,
at most eight scalar parameters and eight result cases, a reachable acyclic
CFG with only returns, branches, and jumps, and a function already proven
transitively pure. Loops, `goto`, recursion, source-level stores, allocation,
external calls, `out`, pointer/aggregate places, and unsupported effects fall
back conservatively. Further limits of 64 blocks, 128 edges, 256 instructions,
and 128 reachable result-term nodes bound compile time and memory. Path
construction, source resolution, and each call-site rewrite also stop after
128 term steps.

The summary also intersects symbolic parameter upper bounds that hold on every
return. Any helper using supported constructs can convey those bounds to its
caller.
Relational bounds are rebound only for parameters that the helper does not
write and actual terms that the call does not invalidate.
At a call, actual intervals, lengths, nonzero facts, and formal relations are
bound to the callee's place-term IDs once. Contracts and body inference
then use the ordinary term evaluator; there is no second source-text or
expression-reprinting substitution mechanism.

Each declaration summary is computed once and cached. Guarded records use
inline fixed-capacity case storage and the shared term arena. Each call uses
fixed-capacity substitution/rewrite scratch and never reanalyzes the callee
body. A budget fallback is unknown and therefore may reject a program; it can
never make an unresolved obligation pass.

Relational helper facts are not treated independently. If a helper result is
bounded by both `k` and `n - k`, the affine reducer may combine those bounds
with `k <= n`, the checked subtraction relation, and the declared integer
domain. This is how the prover establishes the complementary-minimum theorem;
there is no helper-name, source-text, or `min` AST special case.

Facts from different abstract domains are combined by intersection. For
example, refining `source.len < usize.max` cannot replace the exact length
already supplied by a fixed-array argument; later contracts and helper calls
continue to see the exact, stronger fact.

For example, if both arguments of this helper are below `u32.max - 1`, every
reachable return is below that limit as well:

```rhenium
u32 smaller(u32 left, u32 right) {
    if (left > right) {
        return right;
    }
    return left;
}
```

Consequently, a caller can prove `smaller(a, b) + 1` without an annotation on
`smaller`, provided its reaching facts bound both actual arguments. It can also
prove that the result is no greater than either argument, because that relation
holds at every return.

```text
type error: integer operator requires operands of the same exact type
proof error: cannot establish that this index is in bounds
proof error: cannot establish that divisor is nonzero
proof error: cannot establish that `+` does not overflow
contract error: cannot establish contract for call to `encode`
```

## Contracts

Each `requires` expression is checked as bool. It is assumed at function entry
and formally bound to actual argument terms at call sites:

```rhenium
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0usize];
}
```

The proof discharges the index without generating code inside `first`.
Call-site failure is a diagnostic, not an implicit conditional branch.
Operations within a contract are themselves proved defined before the contract
is assumed, including on an uncalled `extern` declaration. Short-circuit
conditions contribute their normal path facts while that check is performed.
Contract calls must target defined, transitively pure and total helpers. Hosted
I/O, external calls, recursion or loop/jump control flow without a totality
proof, caller-visible writes, runtime allocation, and memory stores are
rejected because `requires` emits no runtime evaluation.

Contracts are processed in source order. A clause that already follows from
the declared parameter types and preceding clauses is a proof error. For
example, the last clause below is redundant:

```rhenium
void constrained(u32 n, u32 k)
requires k <= n
requires n < u32.max
requires k < u32.max // error: already implied
{
}
```

For ordered unsigned subtraction, `b <= a` proves both definedness and the
range `0 <= a - b <= a`. Thus `k <= n` together with `n < u32.max` is enough
to prove that `n - k + 1u32` fits `u32`.

## Integer overflow and wrapping

Outside an explicitly wrapping region, arithmetic means mathematical integer
arithmetic constrained to the declared result type. The prover must establish:

- `+`, `-`, `*`, unary `-`, and `<<` fit the result width;
- signed division cannot evaluate `MIN / -1`;
- an explicit integer/enum conversion preserves the source value (`bool(value)`
  is the always-defined nonzero test);
- conversion to an enum produces one of its declared cases, including inside a
  wrapping region;
- every divisor is nonzero and every shift count is below the left width.

An unmet condition is a proof error. There are no implicit runtime overflow
checks. Constants, `requires`, and facts from an ordinary terminating `if` can
discharge the same obligation:

```rhenium
usize encoded_len(usize count)
requires count <= 3usize * (usize.max / 4usize)
{
    return ((count + 2usize) / 3usize) * 4usize;
}
```

`wrapping { ... }` changes only overflow and value-changing-conversion rules
within its lexical block. Arithmetic then has declared-width modulo semantics.
It does not waive nonzero-divisor, shift-count, indexing, contract, or memory
obligations. Calls—including hosted calls and calls nested under a conversion—
are type errors anywhere in the block; compute a call result before entering.
Explicit type conversions remain permitted.

This call barrier keeps the arithmetic mode locally auditable and prevents a
small wrapping region from obscuring effects or arithmetic in another function.
Nested structured statements inherit the mode; leaving the block restores
ordinary checked arithmetic.

## Branches

An `if` refines its true and false paths. At a join, intervals are conservatively
widened to cover both live paths and relations survive only when both paths
establish them. When one arm terminates, facts from the remaining arm flow
directly onward:

```rhenium
if (position >= input.len) {
    return ParseError.end_of_input;
}
return input[position];
```

A boolean term that is provably always false at the point where a control
condition evaluates is an error. The check follows `&&`, `||`, and `!`, respects
short-circuit reachability, and underlines the exact impossible term rather than
the enclosing condition. For example, `value < 0` is rejected when `value` has
type `u32`; its declared range begins at zero. Contradictions with facts from an
enclosing branch are rejected in the same way.

Ordinary branch conditions introduce runtime path facts automatically; when a
proof needs an intermediate step or inductive helper, use `assert` checkpoints
and `lemma` declarations (each proved statically, emitting zero runtime code).

The same relational state proves unsigned subtraction after an early exit:

```rhenium
if (k > n) {
    return 0u32;
}
const u32 remaining = n - k;
```

The reaching edge says `k <= n`, so no separate proof-only branch is needed.
Assignments invalidate every relation that depends on the assigned value.

## Runtime-sized automatic arrays

A declaration such as `u32[count] values;` contributes a captured length
fact. The extent expression is proved before allocation, including overflow,
division, conversion, indexing, and called-contract obligations inside it. The
extent must also satisfy the allocation-size obligation
`extent * sizeof(element) <= usize.max`.

The extent is evaluated once. If `count` is later assigned, its live scalar
facts no longer describe `values.len`; the captured interval remains. For
`u8[count + 1u32] values`, the prover derives `count < values.len`
directly from the extent expression, so `values[count]` needs no communicating
guard. Runtime arrays are noncopyable owners, and only a temporary slice view
may cross a call. When an explicit `else { ... }` OOM handler is attached,
VerificationIR branches on an opaque `AllocationFailed` condition so the prover
verifies both the OOM exit path (including `ensures` and bounds inside the
handler) and the allocation-succeeded path.

### Complementary minima

The `u32` extent arithmetic below is mathematically safe with only `k <= n`:

```rhenium
u32 selected = min(k, n - k);
u32[selected + 1] values;
```

Because `k` and `n - k` are nonnegative and sum to `n`, their minimum is at
most `floor(n / 2)`. For `u32`, `selected` is therefore at most
`2_147_483_647`, even when `n == u32.max`, and `selected + 1` fits.
On a 64-bit target, the corresponding `u32` array byte extent also fits
`usize`; a narrower target must prove its separate allocation-size obligation.

Tier 1 derives this relation generically. The helper summary contributes
`selected <= k` and `selected <= n - k`; affine normalization combines them
with the checked relation for `n - k`, the contract `k <= n`, and the declared
`u32` domain. `selected + 1`, the nonzero captured array length,
`values[0]`, and `values[selected]` are therefore all proved without an
extra maximum contract.

The allocation-size check is deliberately separate from the checked-add
obligation. On the current 64-bit target every successfully evaluated `u32`
extent times a four-byte element fits `usize`. If the compiler cannot prove the
`+` inside an extent, it reports that arithmetic error but does not cascade a
second allocation-size error. A `usize`-wide or otherwise genuinely oversized
extent must still establish its byte bound.

The executable `examples/n_choose_k.rhn` regression proves the complete
dynamic-programming loop without any hardcoded Pascal recognizer or compiler
intrinsic. Instead, the source file defines a pure ghost `spec choose_bounded`
with saturating addition, proves monotonicity and symmetry via checked
inductive `lemma`s, and states the DP invariant with `forall`:

```rhenium
u32 choose(u32 n, u32 k)
requires k <= n
requires choose_bounded(n, k, u64(u32.max) + 1) <= u64(u32.max)
ensures u64(result) == choose_bounded(n, k, u64(u32.max) + 1)
{
    // ...
    for (u32 row = 0; row < n; row += 1)
    invariant row <= n
    invariant forall (u32 c in 0..=selected)
        c > row || u64(values[c]) == choose_bounded(row, c, cap)
    decreases n - row
    {
        // ...
    }
    return values[selected];
}
```

Every `spec`, `lemma`, `forall`, and `assert` is checked at compile time and
erased before LLVM emission. Safe off-center calls such as `choose(100, 2)`
compile to ordinary unchecked `add nuw i32` instructions, while oversized calls
such as `choose(35, 17)` are rejected at compile time.

## Loops

Range-`for` knows the element type. Canonical `while` and C-style `for` counter
loops receive interval refinement from their condition. A C-style `continue`
edge flows through its iteration statement before returning to the condition.
An `invariant` supplies an additional
induction fact:

```rhenium
while (remaining != 0usize)
invariant destination_pos <= destination.len
{
    // ...
}
```

The loop condition is already assumed on the body edge and should not be
restated as an invariant. VerificationIR gives the header, body, iteration,
normal exit, `break`, and `continue` paths explicit edges. The prover joins all
reaching states and iterates the CFG to a fixed point. It first checks an
explicit invariant on loop entry, assumes it at the header, and proves it on
every reaching `continue` and ordinary fallthrough back edge. It is not emitted
as a runtime assertion.

The current abstract interpreter preserves common descending-loop relations
through its ordinary store transfer. If an unsigned place has an incoming
upper-bound or array-length relation and the assigned value proves the same
bound, the relation reaches the next header fixed point. Exact subtraction,
bitwise AND, division, remainder, and right shift can establish such bounds.
Facts use dense VerificationIR function/place IDs; names, formatted source
strings, and AST addresses do not participate. Calls through `out`, wrapping
subtraction, increasing assignments, and unrecognized writes invalidate the
dependent terms conservatively.

For one static backedge, Tier 1 also records uniform checked constant-step
updates. Two unsigned cursors that both start at zero and advance by fixed
positive amounts on every path gain a scaled affine equality, exact quotient
forms, and modular spacing. This proves the `3:4` encode and `4:3` decode cursor
relations in the Base64 example. Widening is followed by bounded
forward-swept narrowing: backward edges come from the previous complete state,
forward edges use the already narrowed state, and every predecessor is joined
before a refinement is admitted. This avoids both one-block-per-round latency
and edge-order-dependent false proofs.

The recurrence recognizer is deliberately conservative. Multiple backedges,
conditional or unequal updates, wrapping updates, nonzero starting points, and
nonlinear recurrences are not inferred. The ordinary proof can still succeed
from condition/contract facts or an explicit additional `invariant`; otherwise
the obligation fails closed. Tier 2 SMT is a fallback for harder verification
conditions, not a prerequisite for the Tier 1 recurrence fast path.

A loop condition is negated only on its normal condition-false exit. Every
`break` records the facts on that exact edge, and the post-loop state joins the
normal and explicit exits. A `break` therefore cannot inherit the negated
condition or an invariant that its own path violated. Breaks belonging to
nested loops do not affect the outer loop's exit state.

## Goto and labels

Labels are function-local control-flow joins. The type checker rejects unknown
or duplicate targets, labels inside structured scopes, and forward jumps that
would bypass a local initialization. LLVM lowering uses one predeclared basic
block per label, so forward and backward jumps share the same control-flow
representation.

The parser/type checker resolves every `goto`, and lowering turns its target
into a dense VerificationIR label block. The prover joins all explicit and
fallthrough predecessor states and iterates backward edges to a fixed point
before emitting diagnostics. Delayed widening guarantees convergence for
growing cycles. Exhausting the fixed-point budget marks proof unsupported and
stops compilation; it can reject a valid program but cannot preserve a stale
proof.

## Strictness

The language requires every safe-language obligation to be proved. There is no
relaxed emission mode: unresolved obligations are compiler errors and
`Compiler::Compile` stops before LLVM. `LLVMCodeGenerator` separately requires
`type_checked`, `proof_checked`, and `proof_complete`, preventing an embedding
from bypassing the frontend gate. Neither the command-line driver nor the
embedding API exposes a relaxed proof mode.

An editor may present an incomplete obligation as a provisional diagnostic
while a file is being typed. That affects presentation only; it never grants
permission to emit IR or an object.

## No general borrow checker

Rhenium does not impose lifetime parameters or Rust-style borrow rules on
ordinary slices (linear `consume struct` handles are opt-in for resources that
must be finalized exactly once). At every safe-language call, however, each
`noalias` argument must have a statically disjoint origin from every other
memory argument. Distinct local owners, distinct globals, and disjointness
propagated from an enclosing `noalias` parameter are accepted; repeated or
unknown borrowed origins are rejected. `export` and `extern` are explicit
foreign ABI boundaries whose non-Rhenium side must honor the contract.

The current safe subset admits slice parameters, array-to-slice call views,
half-open sub-slices (`seq[start..end]`), local slices, `out T[]` parameters,
slice returns, and slices inside `struct` and tagged `union` values under
lexical lifetime/escape proofs. Raw address-of (`&x`), dereference (`*p`),
pointer indexing (`p[i]`), `raw_ptr(seq)`, and `extern unsafe` C calls are
permitted only inside explicit `unsafe { ... }` blocks, where unknown writes
conservatively invalidate affected alias/region/element facts while keeping
checked arithmetic and `const` pointee immutability active.

Each `out` destination must likewise have a distinct resolved origin from every
other memory argument. Otherwise an assignment through one formal could
invalidate scalar facts reached through another inside the callee. The rule
propagates through enclosing `out` parameters and rejects repeated or unknown
destinations. For `out` struct parameters, the prover tracks field-level
modifications so fields left untouched by a callee preserve their caller facts
across the call.

## Prover worklist, constant tables, `cfg`, and portable intrinsics

- **RPO fixed-point worklist**: `VerificationProver` iterates CFG blocks in
  Reverse Post-Order (RPO) using a min-heap keyed by RPO rank, converging
  rapidly on large C-style dispatch loops without spurious fixed-point budget
  exhaustions.
- **Constant-table range inference**: reads from `const` global or local array
  lookup tables automatically infer the exact `[min(table), max(table)]`
  interval from the table initializer (e.g. `0..18` for a permutation table or
  `1..8` for a nonzero stride divisor table), eliminating redundant runtime
  bounds and divisor guards.
- **Compile-time `cfg("NAME")` pruning**: `if` branches governed by a
  compile-time boolean expression prune the untaken arm during
  `VerificationIR` lowering so disabled configurations generate zero proof
  obligations and zero dead LLVM IR.
- **Verified wide/bit/SIMD intrinsics**: `load_le32`/`load_le64`,
  `store_le32`/`store_le64`, and `simd_mismatch_u8x16` emit `SubSliceInBounds`
  obligations proving full 4-, 8-, or 16-byte in-bounds access; `store_le*`
  enforces mutable slice types and records a `WriteRegion` effect; `ctz*`/`clz*`
  derive tight `[0, W-1]` intervals whenever the operand is proved nonzero; and
  `simd_mismatch_u8x16` derives `[0, 16]`.

## Tier-2 SMT fallback, counterexamples, and proof caching

When Tier-1 abstract interpretation cannot discharge a safety, arithmetic,
bounds, sub-slice, contract, invariant, termination, or `assert` obligation,
the prover builds a backward-sliced Verification Condition (VC) containing only
facts transitively connected to the obligation's leaves (skipping unreferenced
`old(...)` snapshots and redundant declared-type bounds) and queries the
configured Tier-2 SMT backend under a deterministic step budget (`--smt-rlimit`,
default `20000`, never wall-clock timeouts).

Supported `--smt-solver` backends:

- `auto` (default): uses `RHENIUM_SMT_SOLVER` when set, otherwise `rhenium`.
- `rhenium`: built-in zero-dependency in-process SMT solver written in verified
  Rhenium (`src/smt/*.rhn`), covering CDCL SAT, `QF_BV` (1..128-bit), `QF_LIA`,
  restricted `QF_NIA`, `QF_UF`, `QF_AUFBV`, `QF_AUFLIA`, and bounded
  `ForallRange` quantifiers—with every `UNSAT` refutation checked by
  `SmtProofChecker` and every `SAT` counterexample evaluated by
  `EvaluateSmtQueryModel`.
- `z3`, `cvc5`, `bitwuzla`, or an explicit executable path: external SMT-LIB2
  process driver enforcing `:rlimit` and parsing `(get-model)` assignments.
- `none`: disables Tier-2 fallback so only Tier-1 abstract interpretation runs.

Every candidate counterexample model is independently verified against all
sliced premises and the negated goal before being reported; unverified or
over-approximated models are never shown. Valid counterexamples appear in both
human diagnostics (`counterexample: input.len = 0, index = 0`) and
machine-readable `--diagnostics=json` output alongside the structured
`obligation` identifier and remediation `suggestion`.

VCs are alpha-normalized and hashed (`(canonical_vc_hash, solver_version)`).
Passing `--proof-cache=PATH` persists individual SMT VC verdicts in a
checksummed binary `.rvc` cache file. Passing `--proof-cache-dir=DIR` (or
setting `RHENIUM_PROOF_CACHE=DIR`; passing a directory path to
`RHENIUM_PROOF_CACHE` selects directory mode, while setting
`RHENIUM_PROOF_CACHE=` empty disables disk caching) enables the persistent
content-addressed per-function proof cache (`.rhfn` files keyed by the full
SHA-256 of canonical per-function `VerificationIR`, transitive callee
contracts, compiler version, proof options, kernel-checking mode, and target
triple). Only elementary proofs (`domain_step=0`) are persisted to `.rhfn`;
every cache hit is replayed live through `VerifyProofCertificate` against the
current module and preserves full `--emit-certificate` output (failing closed
and re-proving from scratch on any mismatch or tampering). `Unknown` results
are never cached.

## Isolated proof-certificate checking kernel

Every completed proof emits a structured certificate verified by an isolated
checking kernel (`ProofKernel.cpp` / `librhenium_proof_kernel.a`, depending
only on `Source.cpp` and header-only `VerificationIR.h` with zero dependency on `VerificationProver`,
`SmtSolver`, `Parser`, `Semantics`, or LLVM). Before code generation begins,
`VerifyProofCertificate` independently verifies:

- the canonical SHA-256 `VerificationIR` structural hash (covering types,
  enums, functions, blocks, instruction chains, operands, phi inputs, effects,
  regions/const-table bounds, alias edges, and CFG edges);
- independent CFG-reachable instruction obligation coverage (including
  `requires_clause` on calls to contracted callees and `raw_pointer_safety`
  outside `unsafe`) so the prover cannot silently omit an obligation;
- witness-to-IR operation and target-type consistency checks;
- checked 128-bit Farkas linear combinations (with exact 320-bit signed
  two's-complement `WideInt320` accumulators for small-domain checks),
  Branch-and-Bound integer splits, DPLL(T) disjunction proof trees, RUP SAT
  refutations, and active-constraint-entailed small-domain refutations
  (query-bound SMT refutations inside `SmtProofChecker` additionally use
  512-bit checked `CheckBigInt` arithmetic);
- exact 128-bit interval arithmetic, outward-rounded binary32/binary64 IEEE
  float-to-int rounding bounds, enum case membership, and constant-evaluation
  witnesses.

Any obligation discharged solely by Tier-1 abstract interpretation without an
elementary witness is recorded transparently as a named `DomainStep`. Passing `--emit-certificate[=PATH]` causes the prover to synthesize elementary
Farkas/RUP/interval witnesses and instructs the kernel to reject any remaining
`DomainStep` by default (pass `--allow-prover-steps` to allow prover-trusted
steps; `--minimal-tcb` and `--strict-kernel` remain accepted compatibility
aliases). `--emit-certificate[=PATH]` writes a SHA-256 integrity-checked binary
`.rhcert` file (`"RCRT"` v1 + 32-byte SHA-256 `ir_hash` + 32-byte unkeyed
SHA-256 trailer) that can be audited offline by the
standalone `rhenium-verify-cert FILE.rhcert` binary, which requires kernel-only
witnesses by default (`domain_step=0`, printing
`VERIFIED (kernel-only, 0 prover-trusted steps)`). Passing
`--allow-prover-steps` to `rhenium-verify-cert` permits prover-trusted
`DomainStep` witnesses and prints
`VERIFIED-PARTIAL (prover-trusted: N abstract-interpretation steps)`.

**TCB boundary note:** During kernel-only module-bound certificate verification
(`--emit-certificate` without `--allow-prover-steps`), `ProofKernel`
independently verifies IR hash integrity, reachable obligation coverage,
operand bounds, control-flow path assumptions, witness provenance, and the
mathematical validity of every emitted witness (Farkas trees, RUP proofs,
intervals, float bounds, enum cases)—removing proof search and prover premise
extraction from the TCB (plain builds and `--allow-prover-steps` runs still
accept `DomainStep` records and keep `VerificationProver` inside the TCB). Frontend parsing, type/alias/`secret` checking,
`VerificationIR` lowering, `ProofKernel` (28,467 LOC), `SmtProofChecker`
(7,961 LOC), and LLVM remain inside the TCB. Built-in `--verify-translation`
performs formal `QF_BV` and `QF_AUFBV` refinement checking (including
byte-addressed memory operations on supported loop-free functions) alongside
bounded differential execution and structural/ABI checks on loop-bearing
functions (pass `--require-formal-tv` to forbid structural-only fallback,
`--require-exact-formal-tv` to forbid differential fallback as well, or
`--translation-validator=alive-tv` for external Alive2 cross-checking).

## Current limitations

The prover remains bounded and auditable. Signed and unsigned 128-bit interval
endpoints cover the full `i64.min..=u64.max` range, while wider integer
magnitudes beyond 64-bit source literals are handled conservatively. The
built-in Tier-2 solver covers `QF_BV` (1..128-bit), `QF_LIA`, restricted
`QF_NIA`, `QF_UF`, `QF_AUFBV`, `QF_AUFLIA`, and bounded `ForallRange`
quantifiers under a deterministic step limit (`--smt-rlimit`), while general
unbounded nonlinear polynomial arithmetic or complex quantified properties
remain conservative unless decomposed via explicit `assert` checkpoints,
`lemma` calls, or an external SMT-LIB2 solver.
Failure to solve is a compile error, never permission to insert a hidden
runtime check or unchecked LLVM operation.

Floating-point values are tracked by an IEEE-754 `FloatRange` domain recording
exact `maybe_nan`, `maybe_neg_inf`, `maybe_pos_inf`, and `[lower, upper]`
bounds with conservative directed rounding (`std::nextafter` for binary64 and
exact single-precision rounding for binary32). `finite(x)` and ordered
comparisons refine the domain, while loop widening drops finiteness and
unbounded endpoints conservatively. Float-to-integer conversions require an
explicit rounding call (`trunc`, `floor`, `ceil`, `round`) and discharge a
`float_to_int_fits` obligation proving `finite(x)` and that the rounded value
lies inside the exact target integer range. General transcendental functions
and symbolic relational floating-point inequalities (e.g., `x < y` between two
unbounded floats) remain conservative.
