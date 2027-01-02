---
title: Proof Kernel & TCB Boundaries
section: Concepts
---

# Proof Kernel & TCB Boundaries

A large verifier or SMT solver can itself contain soundness defects. Rhenium narrows its Trusted Computing Base (TCB) by separating **proof search** (Tier-1 abstract interpretation and the built-in Tier-2 SMT solver) from two isolated C++17 checkers—`ProofKernel.cpp` (~28.5k LOC) and `SmtProofChecker.cpp` (~8.0k LOC)—that are independent of LLVM, the parser, and SMT search heuristics.

Compilation fails if any required obligation remains unproved; emitting a `.rhcert` certificate (`--emit-certificate`) removes the prover from the TCB by default by requiring elementary `ProofKernel` witnesses for every obligation.

## Architecture Split: `ProofKernel` vs. `SmtProofChecker`

- **`ProofKernel` (`ProofKernel.o` + `Source.o`):** Compiled into `librhenium_proof_kernel.a` and the standalone `rhenium-verify-cert` binary, with zero LLVM, parser, prover, or SMT dependencies. `ProofKernel` runs module-bound verification against `VerificationIR` on completed proofs: plain builds accept prover-trusted `DomainStep` records, while `--emit-certificate` rejects `DomainStep` by default (pass `--allow-prover-steps` to opt in). Offline, `rhenium-verify-cert` replays serialized `.rhcert` certificates and enforces kernel-only witnesses by default.
- **`SmtProofChecker` (inside `rheniumc`):** Always active inside `rheniumc`'s SMT verification layer whenever the built-in solver returns `UNSAT`, checking every refutation directly against the original typed `SmtQuery` before the prover accepts it.

## Trusted Computing Base (TCB) Boundaries

| Component | Plain Build (No Certificate) | `--emit-certificate` + `--verify-translation` |
| --- | :---: | :---: |
| Parser, Type, Alias & `secret` Checker | Inside TCB | Inside TCB |
| `VerificationIR` Lowering | Inside TCB | Inside TCB |
| `VerificationProver` Tier-1 & `DomainStep` proofs | Inside TCB | **Outside TCB**: `DomainStep` rejected by default; `ProofKernel` independently derives IR operand bounds, path assumptions, and witness provenance |
| Built-In SMT Solver (`src/smt/*.rhn`) | **Outside TCB** for `UNSAT`/`SAT` verdicts (`SmtProofChecker` + `EvaluateSmtQueryModel` active) | **Outside TCB** (`SmtProofChecker` + `EvaluateSmtQueryModel` active) |
| `SmtProofChecker` (~8.0k LOC) | **Inside TCB** (checks built-in SMT `UNSAT` proofs) | **Inside TCB** |
| `ProofKernel` (~28.5k LOC) | Runs permissively (`DomainStep` accepted); prover remains in TCB | **Inside TCB** (mandatory kernel-only module-bound checking) |
| LLVM `-O2` Optimizer | Inside TCB | Formally validated on acyclic/supported functions; differential + structural fallback on loops unless `--require-exact-formal-tv` |
| LLVM Machine Codegen & Assembler | Inside TCB | Inside TCB |

## Query-Bound SMT Refutation Checking (`SmtProofChecker`)

The built-in SMT solver (`src/smt/`) emits two refutation witness families checked directly against the original typed `SmtQuery` by `SmtProofChecker`:

### 1. Farkas' Lemma Linear-Programming Refutation (`QF_LIA` / `QF_NIA` / `QF_AUFLIA`)

Linear bounds, slice sub-ranges, offset arithmetic, and loop measure decreases reduce to proving that a conjunction of linear inequalities $A x \le b$ is infeasible over $\mathbb{R}^n$. By **Farkas' Lemma**, $A x \le b$ is infeasible iff there exists $\lambda \in \mathbb{Q}_{\ge 0}^m$ such that:

$$\lambda^{\top} A = 0 \qquad \text{and} \qquad \lambda^{\top} b < 0$$

`SmtProofChecker` first reconstructs every allowed base constraint, disjunction, division/remainder axiom, McCarthy array lemma, and `ForallRange` instantiation directly from the original `SmtQuery`, then verifies $\lambda$ deterministically using exact 512-bit bounded multi-limb integer arithmetic with checked overflow (`CheckBigInt`, failing closed on overflow and supporting branch-and-bound split trees and disjunction nodes):

1. Every multiplier satisfies $\lambda_k \ge 0$.
2. Every variable column cancels exactly: $\sum_{k=1}^{m} \lambda_k a_{k,j} = 0$.
3. The right-hand side is strictly negative: $\sum_{k=1}^{m} \lambda_k b_k < 0$.

### 2. Reverse Unit Propagation (`RUP`) Checking (CDCL SAT / `QF_BV` / `QF_AUFBV`)

For propositional and bit-blasted `QF_BV` / `QF_AUFBV` refutations, the CDCL solver logs learned conflict clauses in reverse unit propagation order ending in the empty clause $\bot$. `SmtProofChecker` independently verifies typed bit-vector sorts/widths, checks acyclic Tseitin gate definitions and UF/Array origins against the original `SmtQuery`, confirms every initial clause comes from the verified query encoding, and replays unit propagation to $\bot$.

## Outward IEEE-754 Enclosure for Floating-Point Obligations

For floating-point finiteness and range obligations (`float32`/`float64` bounds and float-to-integer conversions), `ProofKernel` checks interval arithmetic with **conservative outward enclosure**:

$$\left[l_1, u_1\right] \oplus \left[l_2, u_2\right] \;=\; \left[\,\nabla(l_1 + l_2),\; \Delta(u_1 + u_2)\,\right]$$

where lower bounds widen toward $-\infty$ and upper bounds widen toward $+\infty$ via adjacent representable IEEE-754 values (`nextafter`), preserving mathematical enclosure across every binary32 and binary64 ulp boundary without depending on mutable FPU rounding-mode state.

## `.rhcert` Format, Determinism & Verification Modes

A `.rhcert` binary certificate is emitted **bit-deterministically** across runs and worker thread counts and records:

1. Schema version (`1`), module name, and full 256-bit SHA-256 `ir_hash` binding the canonical `VerificationIR` (covering instructions, operands, control-flow structure, and value type/definition metadata).
2. Per-function obligation records uniquely keyed by `(fn, inst, kind, clause_index)`—preventing duplicate proofs of one `requires` clause from satisfying coverage for distinct clauses.
3. Witness payloads (`Interval`, `FarkasTree`, `RupProof`, `FloatInterval`, `EnumMembership`, module-bound `ConstantEval`, or non-elementary `DomainStep`).

```bash
# Module-bound kernel-only verification (re-derives IR bounds, path assumptions, and witness provenance)
rheniumc --check --emit-certificate=build/mod.rhcert mod.rhn

# Standalone witness replay (enforces elementary kernel-only witnesses by default; pass --allow-prover-steps for partial certs)
rhenium-verify-cert build/mod.rhcert
```

> [!NOTE]
> **Module-bound verification vs. standalone replay:** During compilation with `--emit-certificate`, `ProofKernel` has full access to `VerificationIR` and independently validates operand bounds, control-flow reachability, SSA-versioned places, inductive loop invariants, witness provenance, and complete IR obligation coverage across every function. Standalone `rhenium-verify-cert` reads only the serialized `.rhcert` file (not `VerificationIR`): it checks binary integrity, schema format, unique per-key coverage within the certificate, and elementary witness replay while rejecting `DomainStep`, `ConstantEval` (which requires `VerificationIR` context), and empty certificates by default, but cannot re-derive IR-to-witness coverage without `VerificationIR`.
>
> Across the 12 built-in SMT solver modules (`10,505` obligations): the solver-free seed-compiler and fixed-point builds (`--smt-solver=none --allow-prover-steps`) produce `4,631` interval and `5,874` `DomainStep` obligations (0/12 under default replay, 12/12 with `--allow-prover-steps`), whereas the final self-verification build (`--smt-solver=rhenium --emit-certificate=... --verify-translation`) passes **12/12** module-bound kernel-only verification and **12/12** default standalone `rhenium-verify-cert` replay (`4,631` interval + `5,874` Farkas witnesses, `0` `DomainStep`).
