---
title: Verification Pipeline & Prover
section: Concepts
---

# Verification Pipeline & Prover

Rhenium achieves both **compile-time safety verification** and **fast incremental builds** by discharging proof obligations across a four-tier architecture rather than pushing every check to an external SMT solver.

## Strict Modularity at Function Boundaries

Every executable function $f$ is verified against its own body and the opaque contracts $(\text{Req}_g, \text{Ens}_g, \text{Mod}_g)$ of its callees $g$ (pure `spec` functions may be unfolded in supported contexts). Modular checking is sound (and intentionally incomplete): $f$ is accepted only when the prover establishes, for every obligation $\varphi$ reachable along any execution path $\pi$ starting from $\text{Req}_f$, that:

$$\text{Req}_f \land \text{Path}(\pi) \land \bigwedge_{c \in \text{Calls}(\pi)} \text{Ens}_c \;\models\; \varphi$$

Because executable callees are not unfolded across module or function boundaries:

- Functions are verified against their contracts, supporting modular and parallel checking.
- Editing a function's implementation without changing its signature or contracts invalidates **zero callers**.
- Binary `.rhi` interfaces carry only signatures, layouts, and contracts—never source ASTs or proof scripts.

## The Four Verification Tiers

<svg viewBox="0 0 800 170" width="100%" role="img" aria-label="Four-tier verification funnel" style="max-width:800px;display:block;margin:1.25rem 0;font-family:var(--font-mono);font-size:12px;">
  <rect x="10" y="14" width="780" height="32" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)"/>
  <text x="24" y="34" fill="var(--rhn-ink)" font-weight="600">Tier 0 — Type System &amp; Qualifiers</text>
  <text x="776" y="34" text-anchor="end" fill="var(--rhn-muted)">exact widths, const, secret, consume, target_feature</text>

  <rect x="44" y="54" width="712" height="32" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)"/>
  <text x="58" y="74" fill="var(--rhn-ink)" font-weight="600">Tier 1 — SSA Reduced-Product AI</text>
  <text x="742" y="74" text-anchor="end" fill="var(--rhn-muted)">local bounds, overflow, shift &amp; loop VCs</text>

  <rect x="86" y="94" width="628" height="32" rx="4" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)"/>
  <text x="100" y="114" fill="var(--rhn-ink)" font-weight="600">Tier 2 — Built-In In-Process SMT (src/smt/)</text>
  <text x="700" y="114" text-anchor="end" fill="var(--rhn-accent-ink)">CDCL / BV / LIA / NIA / UF / Arrays (rlimit)</text>

  <rect x="136" y="134" width="528" height="28" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-dasharray="4 3"/>
  <text x="150" y="152" fill="var(--rhn-ink)" font-weight="600">Tier 3 — User Guidance: assert &amp; lemma</text>
  <text x="650" y="152" text-anchor="end" fill="var(--rhn-muted)">decomposes nonlinear / inductive steps</text>
</svg>

### Tier 0: Type, Effect, and Region System

Before lowering to `VerificationIR`, the semantic analyzer discharges structural properties in a single AST pass:

- Exact integer widths (`uN` / `iN`) and contextual literal fitting
- `const` mutability preservation (no `const T[N]` → mutable `T[]` coercion)
- Linear `consume` handle usage (exact once-per-path consumption)
- Constant-time `secret` taint propagation and `target_feature` call-graph preconditions
- Lexical lifetime containment and internal `noalias` disjointness checks

### Tier 1: SSA Reduced-Product Abstract Interpretation

`VerificationIR` lowers scalar locals to SSA values and executes a Reverse Post-Order (RPO) fixpoint analysis over a **reduced product** abstract domain $\mathcal{A}$:

$$\mathcal{A} \;=\; \mathcal{E}_{\text{UF}} \;\times\; \mathcal{I}_{128} \;\times\; \mathcal{C}_{\text{mod}} \;\times\; \mathcal{D}_{\text{DBM}} \;\times\; \mathcal{T}_{\text{const}}$$

Each component captures a distinct class of systems-programming facts:

1. **SSA Value Equivalence Classes ($\mathcal{E}_{\text{UF}}$)**: Union-find partitioning over SSA value aliases so copies $v_k = v_{k-1}$ share a single representative instead of duplicating relational constraints.
2. **Signed/Unsigned 128-Bit Intervals ($\mathcal{I}_{128}$)**: Exact bounds $[l_x, u_x] \subseteq [-2^{127}, 2^{127}-1]$ for every SSA value $x$, avoiding precision loss on `u64` / `i64` arithmetic boundaries.
3. **Congruences & Bitmasks ($\mathcal{C}_{\text{mod}}$)**: Alignment and stride facts $x \equiv r \pmod{m}$ plus known-zero/known-one bitmasks for shift and mask idioms (`(x & 255)`, `idx * 4 + 3`).
4. **Sparse Difference-Bound Matrix / Pentagons ($\mathcal{D}_{\text{DBM}}$)**: Relational inequalities $x - y \le c$ and strict upper bounds $x < y$ keyed by equivalence class—critical for slice bounds `i < buf.len` and sliding windows `pos + 32 <= n`.
5. **Constant-Table Range Inference ($\mathcal{T}_{\text{const}}$)**: Automatic tight bounds $[\min(T), \max(T)]$ for immutable lookup tables `const u8[N] T`, eliminating boilerplate range guards when indexing into tables like Huffman bit-length or LZ77 extra-bit arrays.

### Tier 2: Demand-Driven Backward-Sliced Built-In SMT (`src/smt/`)

Only obligations that Tier 1 cannot discharge are lowered to Verification Conditions (VCs). For each unresolved obligation $\varphi$:

1. The prover computes the **cone of influence** (backward dependency slice of facts touching symbols in $\varphi$) to discard irrelevant context.
2. A canonical $O(N)$ bottom-up DAG hash $H(\text{VC}_{\text{norm}}, \text{solver\_ver})$ queries the persistent `--proof-cache` file; cache hits reuse the stored verdict without invoking the solver.
3. Cache misses serialize the typed query DAG into the binary `RSMT` v1 wire format and invoke Rhenium's **built-in in-process SMT solver** (`src/smt/*.rhn`, written in verified Rhenium and compiled by the solver-free seed compiler) under a deterministic step limit (`--smt-rlimit`, never wall-clock timeouts):
   - **CDCL SAT**: 2-watched literals with blocking literals, 1-UIP conflict analysis + clause minimization, EVSIDS, Luby/LBD restarts, and online RUP logging.
   - **`QF_BV` (1..128-bit)**: Word-level rewrites, known-bits propagation, hash-consed AIG + Tseitin lowering for exact arithmetic, division/remainder, shifts, overflow predicates, and bit manipulation.
   - **`QF_LIA` & Restricted `QF_NIA`**: Exact arbitrary-precision `BigInt`/`BigRat`, Dutertre–de Moura Dual Simplex with Bland anti-cycling, branch-and-bound with Farkas certificates, Euclidean/truncating division axioms, interval-McCormick envelopes, and bounded bitvector bridging.
   - **`QF_UF`, `QF_AUFBV`, `QF_AUFLIA` & `ForallRange`**: Structural CSE and $O(N)$ DAG memoization, Ackermannization, McCarthy `select`/`store` read-over-write lemmas, finite-domain extensionality, and bounded quantifier instantiation.
4. Inside `rheniumc`, every `SAT` counterexample is independently evaluated against the original typed `SmtQuery` (`EvaluateSmtQueryModel`), and every `UNSAT` proof is independently checked against the original `SmtQuery` by `SmtProofChecker` (verifying bit-blasting, Tseitin gates, LP base constraints, disjunctions, division/array/UF/quantifier axioms, and RUP/Farkas refutations) before acceptance. Standalone `.rhcert` certificate replay is performed separately by `rhenium-verify-cert`, which links only `ProofKernel.o` and `Source.o`. Passing `--smt-solver=z3`, `cvc5`, or `bitwuzla` switches the Tier-2 backend to that external SMT-LIB2 solver instead of the built-in solver.

## Complete Obligation Taxonomy

| Category | Checked Condition | Bypass / Opt-Out |
| --- | --- | --- |
| Integer add/sub/mul | Result lies within $[T_{\min}, T_{\max}]$ | Lexical `wrapping { ... }` |
| Division & remainder | Divisor $d \ne 0$ (always); for signed types outside `wrapping`, $\neg(a = T_{\min} \land d = -1)$ | `wrapping` omits signed $T_{\min}/{-1}$ overflow check; $d \ne 0$ always checked |
| Bit shifts (`<<`, `>>`) | Shift count $0 \le s < \text{bitwidth}(T)$ (always); checked `<<` also checks overflow outside `wrapping` | `wrapping` omits `<<` overflow check; shift width always checked |
| Slice / array indexing | $0 \le i < \text{len}$ (and $a \le b \le \text{len}$ for `s[a..b]`) | Explicit `unsafe` pointer ops |
| SIMD & endian loads | $\text{off} \le \text{len} \land \text{width} \le \text{len} - \text{off}$ | None |
| Narrowing casts | Source value fits in destination exact width | Explicit bitmask or `wrapping` |
| Loop termination (`decreases`) | When supplied, checks measure $m \ge 0$ and $m' < m$ on every back-edge | Optional on ordinary loops (required on `lemma` loops and recursive `spec` functions) |
| Contracts & invariants | Callee `requires`, function `ensures`, struct `invariant`, `assert` | None |

## Inspecting Proofs and Codegen (`--explain-proof` / `--explain-codegen`)

Pass `--explain-proof` (or `--explain-proof=json`) to print a read-only per-function verification summary to `stderr` showing kernel-accepted vs. rejected/unresolved obligations, obligation kind breakdown (`bounds`, `overflow`, `shift`, `div_zero`, `float_to_int`, `enum`, `requires`, `ensures`, `assert`, `invariant`, `decreases`), frontend `secret`-type status, witness tier (`interval`, `farkas`, `rup`, `float`, `enum`, `const`, `domain_step`), Tier-2 SMT activity, function cache hit/miss status, `--minimal-tcb` verdict, and confirmation of zero compiler-inserted runtime bounds checks in proved kernel bodies.

Pass `--explain-codegen` (or `--explain-codegen=json`) during object or IR emission to print a read-only per-function summary of the post-optimization LLVM IR: optimization level, target triple, resolved CPU and feature overrides, observed annotations (`nuw`, `nsw`, `noalias` parameters, `!range` metadata, `udiv exact`/`sdiv exact`, branchless `secret` `ct_select` barriers), trap intrinsic count (`llvm.trap`/`llvm.ubsantrap`), IR external declarations, memory intrinsics, and—for emitted ELF64 objects—actual object-level `SHT_SYMTAB` undefined symbols. Combine `--diagnostics=json` with `--explain-*=json` for a single combined JSON document on `stderr`. Both flags are strictly read-only and emit byte-identical object files.

```bash
rheniumc --check --minimal-tcb --explain-proof examples/binary_search.rhn
rheniumc -O2 --minimal-tcb --explain-proof --explain-codegen --emit-obj=bs.o examples/binary_search.rhn
```
