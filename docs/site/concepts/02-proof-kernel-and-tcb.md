---
title: Proof Kernel & TCB Boundaries
section: Concepts
---

# Proof Kernel & TCB Boundaries

A large, feature-rich verifier can itself contain soundness bugs. Rhenium addresses this directly by separating **untrusted proof search** (the abstract interpreter, heuristics, and SMT solver in `VerificationProver.cpp`) from a **small, self-contained proof-certificate checker** (`ProofKernel.cpp`, ~600 lines of auditable C++) that validates independently serialized `.rhcert` certificates.

## Trusted Computing Base (TCB) Architecture

When you compile with `--strict-kernel --emit-certificate=out.rhcert`, every obligation proved by `VerificationProver` must emit an explicit machine-checkable witness. The kernel checks each witness without trusting any intermediate state of the prover:

| Component | Inside TCB (Standard Mode) | Inside TCB (`--strict-kernel` + `--verify-translation`) |
| --- | :---: | :---: |
| Parser & Type/Secret Checker | Yes | Yes |
| `VerificationIR` Lowering | Yes | Yes |
| `VerificationProver` (Tier 1 + Tier 2 + SMT) | Yes | **No** (produces witnesses only) |
| `ProofKernel` (~600 LOC witness checker) | Optional | **Yes** |
| LLVM Middle-End Optimizer (`-O2`) | Yes | Checked by Translation Validation |
| LLVM Machine Codegen & Target Assembler | Yes | Yes |

## Farkas' Lemma Linear-Programming Refutation

Most safety and bounds obligations—array indexing, slice sub-ranges, offset addition, loop measure decreases—reduce to proving that a conjunction of linear inequalities over real/integer variables is unsatisfiable when combined with the negated goal $\neg \varphi$:

$$A x \le b \quad \text{has no solution } x \in \mathbb{R}^n$$

By **Farkas' Lemma**, the system $A x \le b$ is infeasible if and only if there exists a non-negative multiplier vector $\lambda \ge 0$ ($\lambda \in \mathbb{Q}_{\ge 0}^m$) such that:

$$\lambda^{\top} A = 0 \qquad \text{and} \qquad \lambda^{\top} b < 0$$

Look why this is ideal for a tiny proof kernel:

- **Finding** $\lambda$ (via simplex, Fourier-Motzkin, or SMT) is non-trivial and stays in the untrusted prover.
- **Checking** $\lambda$ inside `ProofKernel` is a single deterministic inner product in exact arithmetic (`__int128` rational checking):
  1. Verify every $\lambda_k \ge 0$.
  2. Verify $\sum_{k=1}^{m} \lambda_k a_{k,j} = 0$ for every variable column $j$.
  3. Verify $\sum_{k=1}^{m} \lambda_k b_k < 0$.

If all three conditions hold, then any hypothetical counterexample $x$ would satisfy:

$$0 = (\lambda^{\top} A) x = \lambda^{\top} (A x) \le \lambda^{\top} b < 0$$

which is an unconditional contradiction—independent of how the prover found $\lambda$.

## Outward IEEE-754 Rounding for Floating-Point Obligations

For floating-point finiteness and range obligations (used by `f32`/`f64` bounds checks and safe float-to-integer conversions), `ProofKernel` validates interval arithmetic using **directed outward rounding**:

$$\left[l_1, u_1\right] \oplus \left[l_2, u_2\right] \;=\; \left[\,\nabla(l_1 + l_2),\; \Delta(u_1 + u_2)\,\right]$$

where $\nabla(\cdot)$ rounds toward $-\infty$ (`FE_DOWNWARD`) and $\Delta(\cdot)$ rounds toward $+\infty$ (`FE_UPWARD`), preserving mathematical soundness across every binary32 and binary64 ulp boundary.

## `.rhcert` Certificate Format and `--strict-kernel`

A `.rhcert` file records:

1. Module name, canonical source hash, and compiler certificate schema version.
2. Per-function list of all emitted verification obligations (kind, source span, normalized premise/goal atoms).
3. Elementary witness tag (`INTERVAL_BOUNDS`, `CONGRUENCE`, `DBM_CYCLE`, `FARKAS_LP`, `BITMASK`, `ENUM_EXHAUSTIVE`, `FP_OUTWARD_INTERVAL`, etc.) and its serialized proof payload.

```bash
# Require 100% kernel-verified elementary witnesses (fails if any VC falls back to uncertified trust)
rheniumc --check --strict-kernel --emit-certificate=build/mod.rhcert mod.rhn
```

> [!NOTE]
> Even when an obligation uses nonlinear arithmetic or external SMT during normal development, running `--strict-kernel` immediately pinpoints which obligations still lack an elementary witness so you can add an explicit `assert` checkpoint or `lemma` to close the gap.
