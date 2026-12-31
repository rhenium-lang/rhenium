---
title: Proof Kernel & TCB Boundaries
section: Concepts
---

# Proof Kernel & TCB Boundaries

A large verifier or SMT solver can itself contain soundness defects. Rhenium narrows its Trusted Computing Base (TCB) by separating **proof search** (Tier-1 abstract interpretation and the self-hosted Tier-2 SMT solver) from an isolated **proof kernel** (`rhenium_proof_kernel` / `rhenium-verify-cert`) that checks serialized `.rhcert` v4 certificates and query-bound SMT refutations with zero prover, SMT, or LLVM dependencies.

## Trusted Computing Base (TCB) Boundaries

Be explicit about what is independently verified versus what remains inside the TCB:

| Component | Standard Mode | `--strict-kernel` + `--verify-translation` |
| --- | :---: | :---: |
| Parser, Type, Alias & `secret` Checker | Inside TCB | Inside TCB |
| `VerificationIR` Lowering | Inside TCB | Inside TCB |
| `VerificationProver` Tier-1 & `DomainStep` proofs | Inside TCB | **Outside TCB**: `DomainStep` rejected; `ProofKernel` independently derives IR operand bounds, path assumptions, and witness provenance |
| Self-Hosted SMT Solver (`src/smt/*.rhn`) | Verified by Stage 0 + query-bound `SmtProofChecker` | **Outside TCB**: `SmtProofChecker` checks RUP/Farkas proofs directly against the original `SmtQuery`; `EvaluateSmtQueryModel` checks every `SAT` model |
| `ProofKernel` & `SmtProofChecker` | Optional (`rhenium-verify-cert`) | **Inside TCB** |
| LLVM `-O2` Optimizer | Inside TCB | Checked by native `QF_BV` + `QF_AUFBV` Translation Validation (or Alive2) |
| LLVM Machine Codegen & Assembler | Inside TCB | Inside TCB |

## Query-Bound SMT Refutation Checking (`SmtProofChecker`)

The self-hosted SMT solver emits two refutation witness families checked directly against the original typed `SmtQuery` by `SmtProofChecker`:

### 1. Farkas' Lemma Linear-Programming Refutation (`QF_LIA` / `QF_NIA` / `QF_AUFLIA`)

Linear bounds, slice sub-ranges, offset arithmetic, and loop measure decreases reduce to proving that a conjunction of linear inequalities $A x \le b$ is infeasible over $\mathbb{R}^n$. By **Farkas' Lemma**, $A x \le b$ is infeasible iff there exists $\lambda \in \mathbb{Q}_{\ge 0}^m$ such that:

$$\lambda^{\top} A = 0 \qquad \text{and} \qquad \lambda^{\top} b < 0$$

`SmtProofChecker` first reconstructs every allowed base constraint, disjunction, division/remainder axiom, McCarthy array lemma, and `ForallRange` instantiation directly from the original `SmtQuery`, then verifies $\lambda$ deterministically in exact `__int128` rational arithmetic (including branch-and-bound split trees and disjunction nodes):

1. Every multiplier satisfies $\lambda_k \ge 0$.
2. Every variable column cancels exactly: $\sum_{k=1}^{m} \lambda_k a_{k,j} = 0$.
3. The right-hand side is strictly negative: $\sum_{k=1}^{m} \lambda_k b_k < 0$.

### 2. Reverse Unit Propagation (`RUP`) Checking (CDCL SAT / `QF_BV` / `QF_AUFBV`)

For propositional and bit-blasted `QF_BV` / `QF_AUFBV` refutations, the CDCL solver logs learned conflict clauses in reverse unit propagation order ending in the empty clause $\bot$. `SmtProofChecker` independently verifies typed bit-vector sorts/widths, checks acyclic Tseitin gate definitions and UF/Array origins against the original `SmtQuery`, confirms every initial clause comes from the verified query encoding, and replays unit propagation to $\bot$.

## Outward IEEE-754 Rounding for Floating-Point Obligations

For floating-point finiteness and range obligations (`f32`/`f64` bounds and float-to-integer conversions), `ProofKernel` checks interval arithmetic with **directed outward rounding**:

$$\left[l_1, u_1\right] \oplus \left[l_2, u_2\right] \;=\; \left[\,\nabla(l_1 + l_2),\; \Delta(u_1 + u_2)\,\right]$$

where $\nabla(\cdot)$ rounds toward $-\infty$ (`FE_DOWNWARD`) and $\Delta(\cdot)$ rounds toward $+\infty$ (`FE_UPWARD`), preserving mathematical enclosure across every binary32 and binary64 ulp boundary.

## `.rhcert` v4 Format, Determinism & Verification Modes

A `.rhcert` v4 binary certificate is emitted **bit-deterministically** across runs and worker thread counts (`-j1 == -jN`) and records:

1. Schema version (`4`), module name, and canonical `VerificationIR` hash (covering all instructions, operands, control-flow structure, and `fn.values` type/definition metadata).
2. Per-function obligation records uniquely keyed by `(fn, inst, kind, clause_index)`—preventing duplicate proofs of one `requires` clause from satisfying coverage for distinct clauses.
3. Witness payloads (`Interval`, `FarkasTree`, `RupProof`, `FloatOutwardInterval`, `EnumExhaustive`, `ConstantEval`, or non-elementary `DomainStep`).

```bash
# Module-bound strict verification (re-derives IR bounds, path assumptions, and witness provenance)
rheniumc --check --strict-kernel --emit-certificate=build/mod.rhcert mod.rhn

# Standalone witness replay (default mode accepts DomainStep; --strict requires elementary witnesses only)
rhenium-verify-cert build/mod.rhcert
rhenium-verify-cert --strict build/mod.rhcert
```

> [!NOTE]
> **Module-bound verification vs. standalone replay:** During compilation with `--strict-kernel`, `ProofKernel` has full access to `VerificationIR` and independently validates operand bounds, control-flow reachability, SSA-versioned places, inductive loop invariants, and witness provenance across every obligation. Standalone `rhenium-verify-cert` has only the `.rhcert` file (not `VerificationIR`), so it verifies schema integrity, `ir_hash` binding, unique coverage, and elementary witness arithmetic/refutations, rejecting `DomainStep`, `ConstantEval`, and empty certificates under `--strict`.
>
> Across the 12 self-hosted SMT modules (`10,165` obligations): Stage 1 and Stage 2 (`--smt-solver=none`) pass 12/12 default and 0/12 standalone `--strict` (`5,611` `DomainStep` obligations), whereas Stage 4 (`--smt-solver=rhenium --strict-kernel --verify-translation`) passes **12/12** module-bound strict verification and **12/12** standalone `--strict` replay (`4,554` interval + `5,611` Farkas witnesses, `0` `DomainStep`).
