# Prover Architecture

This document describes the implemented verification pipeline inside `rheniumc`:
how source code lowers to `VerificationIR`, how obligations are discharged
across four verification tiers, how modular `.rhi` v7 contracts isolate
cross-module verification, and how `ProofKernel` and `SmtProofChecker` check
proofs independently of proof search.

For user-facing contract syntax and obligations, see [proofs.md](proofs.md). For
the built-in Rhenium SMT solver and bootstrap evidence, see
[smt-solver.md](smt-solver.md).

## Verification Pipeline Overview

```text
Source (.rhn) + imported .rhi v7 interfaces
  -> Lexer / Parser / Type, Lifetime, Alias & `secret` Checker (Tier 0)
  -> VerificationIR Lowering (typed SSA + CFG + explicit obligations)
  -> Tier 1: SSA Reduced-Product Abstract Interpretation
  -> Tier 2: Demand-Driven Backward-Sliced Built-In SMT (`src/smt/*.rhn`)
       - UNSAT refutations checked by `SmtProofChecker`
       - SAT models verified by `EvaluateSmtQueryModel`
  -> ProofKernel (module-bound verification; rejects DomainStep by default on `--emit-certificate`)
  -> LLVM Codegen + optional `--verify-translation` (QF_BV / QF_AUFBV)
  -> Native `.o` + C/C++ `.h` + optional `.rhcert` (replayed offline by `rhenium-verify-cert`)
```

Compilation fails if any required obligation cannot be proved. Failure to solve
is always a compile error—never permission to insert a hidden runtime bounds
check or unchecked LLVM operation.

## Source-Language Verification Policy

- **Ordinary `if` carries facts:** Control-flow branches refine reachable
  program states directly (`if (pkt.len >= 4 && off <= pkt.len - 4)` proves
  the guarded slice access without redundant annotations).
- **Loop conditions and invariants:** Loop conditions refine the loop body and
  negate only on normal condition-false exits; `break` and `continue` join
  explicitly on their exact edges. Explicit `invariant` and `decreases` clauses
  govern inductive properties and termination measures.
- **Checked arithmetic by default:** Integer `+`, `-`, `*`, `/`, `%`, unary `-`,
  and left shifts are statically overflow-checked outside explicit
  `wrapping { ... }` blocks; division by zero and shift-width bounds are always
  checked.
- **Explicit user guidance (Tier 3):** When nonlinear arithmetic or inductive
  properties exceed automatic inference, authors supply `assert` checkpoints,
  pure `spec` functions, bounded `forall` quantifiers, and `lemma` declarations.
  All lemmas and assertions are proved statically and emit zero runtime code.
- **Automatic storage and stack safety:** Lexical region containment prevents
  dangling slice escapes without lifetime syntax noise. Static call-graph stack
  budgets (`stack_limit N`, `--max-stack-bytes=N`) and fallible runtime arrays
  (`T[n] buf else { ... };`, `--no-abort-alloc`) support embedded and
  zero-abort builds.

## `VerificationIR`

Before proof search, the compiler lowers each function from the typed AST into
`VerificationIR`:

- **Dense identity:** Functions, blocks, instructions, SSA values, and storage
  places use dense integer IDs so abstract domains and certificate records
  never depend on source text formatting or AST pointer addresses.
- **Explicit obligations:** Every index, sub-slice, endian/SIMD load or store,
  checked arithmetic op, shift, division, narrowing cast, float-to-integer
  conversion, enum conversion, `requires` call precondition, `ensures`
  postcondition, `invariant`, `assert`, and `decreases` measure is represented
  as an explicit obligation attached to its IR instruction and CFG point.
- **Explicit effects:** Short-circuit expressions (`&&`, `||`, `?:`), `out`
  writes, `defer` LIFO cleanups, `break`/`continue`/`goto` edges, and memory
  aliasing metadata are explicit in the CFG so joins never miss a mutation or
  early exit.

## Tier 1: SSA Reduced-Product Abstract Interpretation

`VerificationProver` runs a Reverse Post-Order (RPO) fixpoint pass over a
reduced product of five cooperative domains:

1. **SSA Value Equivalence Classes & Affine Normalization (Union-Find):**
   Merges copy-equivalent SSA values and tracks scaled affine equalities so
   relational constraints share canonical representatives.
2. **Signed & Unsigned 128-Bit Intervals:** Tracks conservative `[min, max]`
   enclosures covering `i64.min..=u64.max` (and IEEE-754 `FloatRange` tracking
   `maybe_nan`, `maybe_neg_inf`, `maybe_pos_inf`, and outward-rounded endpoints
   for `float32`/`float64`).
3. **Congruences & Bitmasks:** Tracks `x ≡ r (mod m)` alignment/stride facts and
   known-zero/known-one bits for mask and shift idioms.
4. **Sparse Difference-Bound Matrix (DBM) / Pentagons:** Tracks relational
   inequalities `x - y <= c` and strict bounds `x < y`—discharging sliding
   windows, slice lengths, and cursor offsets in microseconds.
5. **Constant-Table Range Inference:** Infers tight `[min(T), max(T)]` bounds
   for immutable lookup tables `const T[N]`.

For loops, Tier 1 performs conservative widening followed by bounded
forward-swept narrowing and recognizes uniform checked constant-step cursor
recurrences (such as 3:4 / 4:3 codec loops).

## Tier 2: Demand-Driven Backward-Sliced SMT (`src/smt/*.rhn`)

Obligations not discharged by Tier 1 are lowered to typed verification
conditions (VCs):

1. **Backward slicing:** Computes the cone of influence touching symbols in the
   obligation, discarding unrelated function state.
2. **Canonical hashing & caching:** Alpha-normalizes the VC DAG and queries
   `--proof-cache=PATH` (per-VC `.rvc` cache) or `--proof-cache-dir=DIR`
   (per-function `.rhfn` cache storing only kernel-checked elementary proofs).
3. **In-process Rhenium SMT solver:** Serializes the query in binary `RSMT` v1
   and invokes `librhenium_smt` (written in verified Rhenium and compiled by
   the solver-free seed compiler) under deterministic `--smt-rlimit` budgets,
   covering CDCL SAT, `QF_BV` (1..128-bit), `QF_LIA`, restricted `QF_NIA`,
   `QF_UF`, `QF_AUFBV`, `QF_AUFLIA`, and `ForallRange`.
4. **Independent verdict checking:** Inside `rheniumc`, every `UNSAT` refutation
   (Farkas linear-programming trees over exact 512-bit `CheckBigInt` arithmetic
   or RUP unit-propagation proofs) is checked directly against the original
   typed `SmtQuery` by `SmtProofChecker` (7,961 LOC), and every `SAT`
   counterexample is evaluated directly against the query by
   `EvaluateSmtQueryModel` before being reported. External SMT-LIB2 solvers
   (`z3`, `cvc5`, `bitwuzla`) remain available as opt-in cross-check backends.

## Modular Verification & `.rhi` v7 Interfaces

Every function is verified modularly against its own body and the opaque
contracts (`requires`, `ensures`, `modifies`, `reads`, `target_feature`,
`stack_limit`) of its callees—never unfolding executable callee bodies across
module boundaries. Binary `.rhi` v7 interfaces record public signatures,
layouts, contracts, `spec` bodies, target triples, and SHA-256 hashes, so
editing a private implementation without changing its interface invalidates zero
callers.

## Memory & Alias Checking Without a Borrow Checker

Rhenium verifies lexical lifetime containment for slices and static origin
disjointness for `noalias` parameters at every internal call site without
imposing lifetime parameter syntax on ordinary slices. Linear `consume struct`
handles provide opt-in single-consumption resource tracking. Raw pointer
operations and `extern unsafe` C calls are quarantined inside `unsafe { ... }`
blocks, and `rhenium-c-import` generates target-stamped `.rhi` v7 C bindings.

## Isolated Proof-Checking Kernel & Translation Validation

- **Module-bound `ProofKernel` (`ProofKernel.cpp`, 28,467 LOC):** Has zero
  dependency on `VerificationProver`, the SMT solver, parser, or LLVM. On
  `--emit-certificate`, it enforces kernel-only elementary witnesses by default
  (rejecting prover-trusted `DomainStep` records unless `--allow-prover-steps`
  is explicitly passed), independently verifying `ir_hash`, CFG-reachable
  obligation coverage, operand bounds, path assumptions, witness provenance,
  and exact mathematical witness validity.
- **Standalone offline replay (`rhenium-verify-cert`):** Links only
  `ProofKernel.o` and `Source.o` and replays serialized `.rhcert` v1
  certificates offline, enforcing kernel-only witnesses by default.
- **Translation validation (`--verify-translation`):** Checks LLVM's `-O2`
  transformation via built-in `QF_BV` / `QF_AUFBV` symbolic refinement (with
  byte-addressed memory modeling on supported functions), bounded differential
  execution, and ABI/barrier structural invariants, or optional external Alive2
  (`--translation-validator=alive-tv`).

## Fundamental Limit

Static verification of arbitrary programs over machine integers and memory is
undecidable. Rhenium accepts incompleteness cleanly: every analysis tier fails
closed under deterministic step budgets, reports concrete counterexamples when
available, and relies on explicit contracts, `assert`, and `lemma` guidance
rather than ever silently weakening safety guarantees.
