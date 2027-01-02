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

<svg viewBox="0 0 820 408" width="100%" role="img" aria-labelledby="rhn-vt-title rhn-vt-desc" style="max-width:820px;display:block;margin:1.25rem 0;font-family:var(--rhn-mono);font-size:11px;">
  <title id="rhn-vt-title">The four verification tiers</title>
  <desc id="rhn-vt-desc">Proof obligations flow down a four-tier funnel. Tier 0 checks types, lifetimes and secret flow. Tier 1 is SSA reduced-product abstract interpretation. Tier 2 is the built-in in-process SMT solver. Tier 3 is user guidance with assert, invariant and lemma. Every obligation must be proved, or the build fails.</desc>
  <defs>
    <marker id="rhn-vt-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto">
      <path d="M0 1.5L10 5L0 8.5z" fill="var(--rhn-muted)"/>
    </marker>
  </defs>
  <text x="10" y="22" fill="var(--rhn-muted)" font-size="10" letter-spacing="1.2">OBLIGATIONS FLOW DOWN</text>
  <line x1="176" y1="18.5" x2="810" y2="18.5" stroke="var(--rhn-border)" stroke-width="1"/>
  <rect x="10" y="34" width="800" height="58" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <text x="26" y="68" fill="var(--rhn-muted)" font-size="13" font-weight="500" letter-spacing="1">T0</text>
  <line x1="66.5" y1="44" x2="66.5" y2="82" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="80" y="58" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Types, lifetimes &amp; secret flow</text>
  <text x="80" y="77" fill="var(--rhn-muted)">exact widths · const · consume · secret · target_feature</text>
  <line x1="410" y1="92" x2="410" y2="115" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-vt-arr)"/>
  <text x="424" y="108" fill="var(--rhn-muted)" font-size="10">lowered to VerificationIR</text>
  <rect x="34" y="116" width="752" height="58" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <text x="50" y="150" fill="var(--rhn-muted)" font-size="13" font-weight="500" letter-spacing="1">T1</text>
  <line x1="90.5" y1="126" x2="90.5" y2="164" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="104" y="140" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">SSA reduced-product abstract interpretation</text>
  <text x="104" y="159" fill="var(--rhn-muted)">fast local range · congruence · DBM · table bounds</text>
  <line x1="410" y1="174" x2="410" y2="197" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-vt-arr)"/>
  <text x="424" y="190" fill="var(--rhn-muted)" font-size="10">only what Tier 1 cannot discharge</text>
  <rect x="58" y="198" width="704" height="58" rx="3" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)" stroke-width="1.75"/>
  <text x="74" y="232" fill="var(--rhn-accent-ink)" font-size="13" font-weight="500" letter-spacing="1">T2</text>
  <line x1="114.5" y1="208" x2="114.5" y2="246" stroke="var(--rhn-accent)" stroke-width="1"/>
  <text x="128" y="222" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">Built-in in-process SMT solver</text>
  <text x="128" y="241" fill="var(--rhn-accent-ink)">backward-sliced CDCL · BV · LIA · NIA · UF · Arrays, deterministic step limit</text>
  <line x1="410" y1="256" x2="410" y2="279" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-vt-arr)"/>
  <text x="424" y="272" fill="var(--rhn-muted)" font-size="10">when the solver needs help</text>
  <rect x="82" y="280" width="656" height="58" rx="3" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1" stroke-dasharray="5 3"/>
  <text x="98" y="314" fill="var(--rhn-muted)" font-size="13" font-weight="500" letter-spacing="1">T3</text>
  <line x1="138.5" y1="290" x2="138.5" y2="328" stroke="var(--rhn-border)" stroke-width="1"/>
  <text x="152" y="304" fill="var(--rhn-ink)" font-size="13" font-weight="600" style="font-family:var(--rhn-sans)">User guidance</text>
  <text x="152" y="323" fill="var(--rhn-muted)">assert · invariant · lemma for nonlinear and inductive proofs</text>
  <line x1="410" y1="338" x2="410" y2="361" stroke="var(--rhn-muted)" stroke-width="1.25" marker-end="url(#rhn-vt-arr)"/>
  <rect x="10" y="362" width="800" height="34" rx="3" fill="var(--rhn-canvas)" stroke="var(--rhn-border-strong)" stroke-width="1"/>
  <rect x="10" y="362" width="5" height="34" fill="var(--rhn-accent)"/>
  <text x="28" y="383" fill="var(--rhn-ink)" font-size="12.5" font-weight="600" style="font-family:var(--rhn-sans)">Every proof obligation must pass</text>
  <text x="796" y="383" text-anchor="end" fill="var(--rhn-accent-ink)" font-size="10.5" font-weight="500">unproved = build failure (counterexample when available)</text>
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

### Tier 2: Demand-Driven Backward-Sliced Built-In SMT

Only obligations that Tier 1 cannot discharge are lowered to Verification Conditions (VCs). For each unresolved obligation $\varphi$:

1. The prover computes the **cone of influence** (backward dependency slice of facts touching symbols in $\varphi$) to discard irrelevant context.
2. A canonical $O(N)$ bottom-up DAG hash $H(\text{VC}_{\text{norm}}, \text{solver\_ver})$ queries the persistent `--proof-cache` file (or per-function `--proof-cache-dir` directory); cache hits reuse the stored verdict without invoking the solver.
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
| Slice / array indexing | $0 \le i < \text{len}$ (and $a \le b \le \text{len}$ for `s[a..b]`) | Raw pointer indexing inside `unsafe { ... }` |
| SIMD & endian loads | $\text{off} \le \text{len} \land \text{width} \le \text{len} - \text{off}$ | None |
| Narrowing casts | Source value fits in destination exact width | `wrapping { ... }` (a bitmask establishes a provable range rather than bypassing verification) |
| Float-to-integer casts | Value is finite and within destination integer range | None |
| Enum conversions | Discriminant matches a declared enum variant | None |
| Loop termination (`decreases`) | When supplied, checks measure $m \ge 0$ and $m' < m$ on every back-edge | Optional on ordinary loops (required on `lemma` loops and recursive `spec` functions) |
| Contracts & invariants | Callee `requires`, function `ensures`, struct `invariant`, `assert` | None |

## Inspecting Proofs and Codegen (`--explain-proof` / `--explain-codegen`)

Pass `--explain-proof` (or `--explain-proof=json`) to print a read-only per-function verification summary to `stderr` showing kernel-accepted vs. rejected/unresolved obligations, obligation kind breakdown (`bounds`, `overflow`, `shift`, `div_zero`, `float_to_int`, `enum`, `requires`, `ensures`, `assert`, `invariant`, `decreases`), frontend `secret`-type status, witness tier (`interval`, `farkas`, `rup`, `float`, `enum`, `const`, `domain_step`), Tier-2 SMT activity, function cache hit/miss status, kernel-only verification status, and confirmation of zero compiler-inserted runtime bounds checks in proved kernel bodies.

Pass `--explain-codegen` (or `--explain-codegen=json`) during object or IR emission to print a read-only per-function summary of the post-optimization LLVM IR: optimization level, target triple, resolved CPU and feature overrides, observed annotations (`nuw`, `nsw`, `noalias` parameters, `!range` metadata, `udiv exact`/`sdiv exact`, branchless `secret` `ct_select` barriers), trap intrinsic count (`llvm.trap`/`llvm.ubsantrap`), IR external declarations, memory intrinsics, and—for emitted ELF64 objects—actual object-level `SHT_SYMTAB` undefined symbols. Combine `--diagnostics=json` with `--explain-*=json` for a single combined JSON document on `stderr`. Both flags are strictly read-only and emit byte-identical object files.

```bash
rheniumc --check --explain-proof examples/binary_search.rhn
rheniumc -O2 --explain-proof --explain-codegen --emit-obj=bs.o examples/binary_search.rhn
```
