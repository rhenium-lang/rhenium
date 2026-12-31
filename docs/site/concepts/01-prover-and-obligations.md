---
title: Verification Pipeline & Prover
section: Concepts
---

# Verification Pipeline & Prover

Rhenium achieves both **full compile-time safety verification** and **sub-second incremental builds** by discharging proof obligations across a strict four-tier architecture rather than pushing every check to an external SMT solver.

## Strict Modularity at Function Boundaries

Every function $f$ is verified strictly against its own body and the opaque contracts $(\text{Req}_g, \text{Ens}_g, \text{Mod}_g)$ of its callees $g$. Formally, $f$ is accepted iff for every obligation $\varphi$ reachable along any execution path $\pi$ starting from $\text{Req}_f$:

$$\text{Req}_f \land \text{Path}(\pi) \land \bigwedge_{c \in \text{Calls}(\pi)} \text{Ens}_c \;\models\; \varphi$$

Because callees are never unfolded across module or function boundaries:

- Verification scales linearly in the number of functions and is embarrassingly parallel.
- Editing a function's implementation without changing its signature or contracts invalidates **zero callers**.
- Binary `.rhi` interfaces carry only signatures, layouts, and contracts—never source ASTs or proof scripts.

## The Four Verification Tiers

<svg viewBox="0 0 800 170" width="100%" role="img" aria-label="Four-tier verification funnel" style="max-width:800px;display:block;margin:1.25rem 0;font-family:var(--font-mono);font-size:12px;">
  <rect x="10" y="14" width="780" height="32" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)"/>
  <text x="24" y="34" fill="var(--rhn-ink)" font-weight="600">Tier 0 — Type System &amp; Qualifiers (~0 µs)</text>
  <text x="776" y="34" text-anchor="end" fill="var(--rhn-muted)">exact widths, const, secret, consume, target_feature</text>

  <rect x="44" y="54" width="712" height="32" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)"/>
  <text x="58" y="74" fill="var(--rhn-ink)" font-weight="600">Tier 1 — SSA Reduced-Product AI (10–200 µs/fn)</text>
  <text x="742" y="74" text-anchor="end" fill="var(--rhn-muted)">~90–95% of bounds, overflow, shift &amp; loop VCs</text>

  <rect x="86" y="94" width="628" height="32" rx="4" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)"/>
  <text x="100" y="114" fill="var(--rhn-ink)" font-weight="600">Tier 2 — Self-Hosted In-Process SMT (sub-ms to ms/VC)</text>
  <text x="700" y="114" text-anchor="end" fill="var(--rhn-accent-ink)">Rhenium CDCL / BV / LIA / NIA / UF / Arrays (rlimit)</text>

  <rect x="136" y="134" width="528" height="28" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-dasharray="4 3"/>
  <text x="150" y="152" fill="var(--rhn-ink)" font-weight="600">Tier 3 — User Guidance: assert &amp; lemma</text>
  <text x="650" y="152" text-anchor="end" fill="var(--rhn-muted)">breaks nonlinear / inductive steps linearly</text>
</svg>

### Tier 0: Type, Effect, and Region System

Before lowering to `VerificationIR`, the semantic analyzer discharges structural properties in a single AST pass:

- Exact integer widths (`uN` / `iN`) and contextual literal fitting
- `const` mutability preservation (no `const T[N]` → mutable `T[]` coercion)
- Linear `consume` handle usage (exact once-per-path consumption)
- Constant-time `secret` taint propagation and `target_feature` call-graph preconditions
- Lexical lifetime containment and `noalias` disjointness checks

### Tier 1: SSA Reduced-Product Abstract Interpretation

`VerificationIR` lowers scalar locals to SSA values and executes a Reverse Post-Order (RPO) fixpoint analysis over a **reduced product** abstract domain $\mathcal{A}$:

$$\mathcal{A} \;=\; \mathcal{E}_{\text{UF}} \;\times\; \mathcal{I}_{128} \;\times\; \mathcal{C}_{\text{mod}} \;\times\; \mathcal{D}_{\text{DBM}} \;\times\; \mathcal{T}_{\text{const}}$$

Each component captures a distinct class of systems-programming facts:

1. **Equivalence Classes ($\mathcal{E}_{\text{UF}}$)**: Union-Find congruence closure over SSA terms so local aliases $v_k = v_{k-1}$ collapse to $O(N)$ instead of duplicating relational constraints.
2. **Signed/Unsigned 128-Bit Intervals ($\mathcal{I}_{128}$)**: Exact bounds $[l_x, u_x] \subseteq [-2^{127}, 2^{127}-1]$ for every SSA value $x$, avoiding precision loss on `u64` / `i64` arithmetic boundaries.
3. **Congruences & Bitmasks ($\mathcal{C}_{\text{mod}}$)**: Alignment and stride facts $x \equiv r \pmod{m}$ plus known-zero/known-one bitmasks for shift and mask idioms (`(x & 255)`, `idx * 4 + 3`).
4. **Sparse Difference-Bound Matrix / Pentagons ($\mathcal{D}_{\text{DBM}}$)**: Relational inequalities $x - y \le c$ and strict upper bounds $x < y$ keyed by equivalence class—critical for slice bounds `i < buf.len` and sliding windows `pos + 32 <= n`.
5. **Constant-Table Range Inference ($\mathcal{T}_{\text{const}}$)**: Automatic tight bounds $[\min(T), \max(T)]$ for immutable lookup tables `const u8[N] T`, eliminating boilerplate range guards when indexing into tables like Huffman bit-length or LZ77 extra-bit arrays.

### Tier 2: Demand-Driven Backward-Sliced Self-Hosted SMT

Only obligations that Tier 1 cannot discharge are lowered to Verification Conditions (VCs). For each unresolved obligation $\varphi$:

1. The prover computes the **cone of influence** (backward dependency slice of facts touching symbols in $\varphi$) to discard irrelevant context.
2. A canonical $O(N)$ bottom-up DAG hash $H(\text{VC}_{\text{norm}}, \text{solver\_ver})$ queries the persistent `--proof-cache` file; hits return in microseconds.
3. Cache misses serialize the typed query DAG into the binary `RSMT` v1 wire format and invoke Rhenium's **in-process, zero-dependency SMT solver** (`src/smt/*.rhn`, compiled by the solver-free Stage-0 seed with `--smt-solver=none --no-abort-alloc`) under a deterministic step limit (`--smt-rlimit`, never wall-clock timeouts):
   - **CDCL SAT**: 2-watched literals with blocking literals, 1-UIP conflict analysis + clause minimization, EVSIDS, Luby/LBD restarts, and online RUP logging.
   - **`QF_BV` (1..128-bit)**: Word-level rewrites, known-bits propagation, hash-consed AIG + Tseitin lowering for exact arithmetic, division/remainder, shifts, overflow predicates, and bit manipulation.
   - **`QF_LIA` & Restricted `QF_NIA`**: Exact arbitrary-precision `BigInt`/`BigRat`, Dutertre–de Moura Dual Simplex with Bland anti-cycling, branch-and-bound with Farkas certificates, Euclidean/truncating division axioms, interval-McCormick envelopes, and bounded bitvector bridging.
   - **`QF_UF`, `QF_AUFBV`, `QF_AUFLIA` & `ForallRange`**: Structural CSE and $O(N)$ DAG memoization, Ackermannization, McCarthy `select`/`store` read-over-write lemmas, finite-domain extensionality, and bounded quantifier instantiation.
4. Every `SAT` counterexample is independently evaluated against the original typed `SmtQuery` (`EvaluateSmtQueryModel`), and every `UNSAT` proof is independently checked against the original `SmtQuery` by `SmtProofChecker` inside `rhenium_proof_kernel` (verifying bit-blasting, Tseitin gates, LP base constraints, disjunctions, division/array/UF/quantifier axioms, and RUP/Farkas refutations) before acceptance. External SMT-LIB2 solvers (`z3`, `cvc5`, `bitwuzla`) remain strictly optional dev/CI differential cross-checkers (`--smt-solver=z3`, etc.).

## Complete Obligation Taxonomy

| Category | Checked Condition | Bypass Mechanism |
| --- | --- | --- |
| Integer add/sub/mul | Result lies within $[T_{\min}, T_{\max}]$ | Lexical `wrapping { ... }` |
| Division & remainder | Divisor $d \ne 0$, and for signed types $\neg(a = T_{\min} \land d = -1)$ | None (always checked) |
| Bit shifts (`<<`, `>>`) | $0 \le s < \text{bitwidth}(T)$ | None (always checked) |
| Slice / array indexing | $0 \le i < \text{len}$ (and $a \le b \le \text{len}$ for `s[a..b]`) | Explicit `unsafe` pointer ops |
| SIMD & endian loads | $\text{off} \le \text{len} \land \text{width} \le \text{len} - \text{off}$ | None |
| Narrowing casts | Source value fits in destination exact width | Explicit bitmask or `wrapping` |
| Loop termination | Measure $m \ge 0$ and $m' < m$ on every back-edge | Explicitly unbounded loops |
| Contracts & invariants | Callee `requires`, function `ensures`, struct `invariant`, `assert` | None |
