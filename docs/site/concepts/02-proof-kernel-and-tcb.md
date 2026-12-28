---
title: Proof Kernel & TCB Boundaries
section: Concepts
---

# Proof Kernel & TCB Boundaries

A large verifier or SMT solver can itself contain soundness defects. Rhenium narrows its Trusted Computing Base (TCB) by separating **proof search** (Tier-1 abstract interpretation and the self-hosted Tier-2 SMT solver) from a standalone **proof-certificate checker** (`rhenium_proof_kernel` / `rhenium-verify-cert`) that checks serialized `.rhcert` v3 certificates with zero prover, SMT, or LLVM dependencies.

## Trusted Computing Base (TCB) Boundaries

Be explicit about what is independently verified today versus what remains inside the TCB:

| Component | Standard Mode | `--strict-kernel` + `--verify-translation` |
| --- | :---: | :---: |
| Parser, Type, Alias & `secret` Checker | Inside TCB | Inside TCB |
| `VerificationIR` Lowering | Inside TCB | Inside TCB |
| `VerificationProver` Tier-1 & `DomainStep` proofs | Inside TCB | `DomainStep` rejected (`--strict`); operand-bound provenance for `Interval`/`ConstantEval` still trusted |
| Self-Hosted SMT Solver (`smt/*.rhn`) | Verified by Stage 0 + differential oracle sweeps | RUP & Farkas refutation arithmetic checked by `ProofKernel`; query-to-CNF/LP lowering still inside Stage-0-verified solver |
| `ProofKernel` (`rhenium-verify-cert`) | Optional | **Inside TCB** |
| LLVM `-O2` Optimizer | Inside TCB | Checked by native `QF_BV` + `QF_AUFBV` Translation Validation (or Alive2) |
| LLVM Machine Codegen & Assembler | Inside TCB | Inside TCB |

## RUP & Farkas Refutation Checking

The self-hosted SMT solver emits two refutation witness families checked directly by `ProofKernel`:

### 1. Farkas' Lemma Linear-Programming Refutation (`QF_LIA` / `QF_NIA`)

Linear bounds, slice sub-ranges, offset arithmetic, and loop measure decreases reduce to proving that a conjunction of linear inequalities $A x \le b$ is infeasible over $\mathbb{R}^n$. By **Farkas' Lemma**, $A x \le b$ is infeasible iff there exists $\lambda \in \mathbb{Q}_{\ge 0}^m$ such that:

$$\lambda^{\top} A = 0 \qquad \text{and} \qquad \lambda^{\top} b < 0$$

`ProofKernel` verifies $\lambda$ deterministically in exact `__int128` rational arithmetic (including branch-and-bound split trees and disjunction nodes):

1. Every multiplier satisfies $\lambda_k \ge 0$.
2. Every variable column cancels exactly: $\sum_{k=1}^{m} \lambda_k a_{k,j} = 0$.
3. The right-hand side is strictly negative: $\sum_{k=1}^{m} \lambda_k b_k < 0$.

### 2. Reverse Unit Propagation (`RUP`) Checking (CDCL SAT / `QF_BV` / `QF_AUFBV`)

For propositional and bit-blasted `QF_BV` / `QF_AUFBV` refutations, the CDCL solver logs learned conflict clauses in reverse unit propagation order ending in the empty clause $\bot$. `ProofKernel` replays unit propagation over the clause database, confirms every derived clause is implied by unit propagation of its negation, rejects trivial initial-empty-clause proofs on non-trivial queries, and verifies `vc_hash` binding.

## Outward IEEE-754 Rounding for Floating-Point Obligations

For floating-point finiteness and range obligations (`f32`/`f64` bounds and float-to-integer conversions), `ProofKernel` checks interval arithmetic with **directed outward rounding**:

$$\left[l_1, u_1\right] \oplus \left[l_2, u_2\right] \;=\; \left[\,\nabla(l_1 + l_2),\; \Delta(u_1 + u_2)\,\right]$$

where $\nabla(\cdot)$ rounds toward $-\infty$ (`FE_DOWNWARD`) and $\Delta(\cdot)$ rounds toward $+\infty$ (`FE_UPWARD`), preserving mathematical enclosure across every binary32 and binary64 ulp boundary.

## `.rhcert` v3 Format, Coverage & Current Limitations

A `.rhcert` v3 binary certificate records:

1. Schema version (`3`), module name, and canonical `VerificationIR` hash (including all instructions, operands, control-flow structure, and `fn.values` type/definition metadata).
2. Per-function obligation records uniquely keyed by `(fn, inst, kind, clause_index)`—preventing duplicate proofs of one `requires` clause from satisfying coverage for distinct clauses.
3. Rejection of empty 0-obligation certificates in strict mode and rejection of unconditionally reachable entry-block `assert false` obligations with no preceding `Assume`.
4. Witness payloads (`Interval`, `FarkasTree`, `RupProof`, `FloatOutwardInterval`, `EnumExhaustive`, `ConstantEval`, or non-elementary `DomainStep`).

```bash
# Emit and independently check a v3 certificate
rheniumc --check --emit-certificate=build/mod.rhcert mod.rhn
rhenium-verify-cert build/mod.rhcert

# Require elementary witnesses only (rejects any non-elementary DomainStep)
rhenium-verify-cert --strict build/mod.rhcert
```

> [!NOTE]
> **Honest current scope:** `rhenium-verify-cert --strict` rejects all non-elementary `DomainStep` witnesses—for example, across the 12 self-hosted SMT modules at Stage 4 (9,939 obligations), default mode verifies 12/12 modules, whereas `--strict` rejects 5,308 `DomainStep` obligations (53.4%). Closing the remaining TCB gaps—independent IR-to-bound provenance derivation for `Interval`/`ConstantEval` witnesses and independent `SmtQuery`-to-CNF/LP translation checking for RUP/Farkas witnesses—is active engineering work tracked separately from default verification.
