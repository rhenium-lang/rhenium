---
title: LLVM Translation Validation
section: Concepts
---

# LLVM Translation Validation

Proving source code safe in `VerificationIR` is necessary, but not sufficient if an aggressive LLVM `-O2` optimization pass miscompiles the lowered IR. Rather than abandoning LLVM's world-class x86-64 and AArch64 optimization pipelines—or spending years writing an unoptimized custom backend—Rhenium validates the optimization step itself via **translation validation** (`--verify-translation`).

## Refinement Semantics ($\text{src} \sqsubseteq \text{tgt}$)

Let $P_{\text{pre}}$ denote the LLVM IR emitted directly from verified Rhenium before running LLVM's `default<O2>` pipeline, and let $P_{\text{post}}$ denote the optimized LLVM IR immediately after `default<O2>`.

Optimization is sound iff $P_{\text{post}}$ **refines** $P_{\text{pre}}$ on all inputs $x$ where $P_{\text{pre}}(x)$ is well-defined:

$$P_{\text{pre}} \sqsubseteq P_{\text{post}} \;\iff\; \forall x.\; \Big(\text{Defined}(P_{\text{pre}}, x) \implies \text{Defined}(P_{\text{post}}, x) \;\land\; \text{Result}(P_{\text{post}}, x) = \text{Result}(P_{\text{pre}}, x)\Big)$$

Equivalently, optimization may refine undefined or `poison` outcomes into concrete values, but it must **never**:

- Introduce new undefined behavior (`ub`), `poison`, or out-of-bounds memory accesses on inputs where $P_{\text{pre}}$ was defined,
- Alter observable return values or side-effecting memory writes, or
- Drop `ct_select` constant-time barriers or introduce secret-dependent control flow.

## Two-Mode Translation Validator

`rheniumc` supports two translation-validation backends via `--verify-translation`:

### 1. Built-In Structural & Algebraic Validator (`--translation-validator=builtin`, default)

Runs inside `rheniumc` in milliseconds with zero external dependencies:

- Snapshots every function's LLVM IR immediately before and after `LLVMRunPasses("default<O2>")`.
- Verifies signature, linkage, `noalias`/`readonly` contract preservation, and absence of newly introduced trap/abort calls under `--no-abort-alloc`.
- Performs formal bitvector equivalence checks (via symbolic execution / SMT on straight-line and loop-free functions) and checks `ct_select` barrier preservation on `secret` functions.
- Reports exact function coverage counts (`formal` vs. `structural`) and fails compilation immediately on any refinement violation.

### 2. Formal SMT Validation via Alive2 (`--translation-validator=alive-tv`)

For maximum backend assurance on critical codecs or cryptographic kernels, invoke Alive2's Z3-backed LLVM refinement checker directly from `rheniumc`:

```bash
# Require formal refinement validation on every function
rheniumc -O2 --verify-translation --translation-validator=alive-tv --require-formal-tv \
  --emit-obj=chacha20.o examples/chacha20_poly1305.rhn
```

When `--require-formal-tv` is set, `rheniumc` fails if any function cannot be formally checked (refusing to fall back to structural-only validation).

## Defense in Depth: Grammar Fuzzing + Cross-Arch Parity

Translation validation pairs with Rhenium's multi-feature differential fuzzer (`tools/rhenium_fuzz.py`), which generates thousands of random proved programs exercising structs, unions, slices, `wrapping`, SIMD, `secret`, `consume`, and `defer`, and asserts four invariants simultaneously on every proved program:

1. **Zero sanitizer traps**: compiles and runs under `-O0` with ASan + runtime UB trap assertions.
2. **Optimization parity**: `-O0` output equals `-O2 --verify-translation` output bit-for-bit.
3. **Cross-architecture parity**: x86-64 `-O2` output equals AArch64 `-O2` output bit-for-bit.
4. **Kernel soundness**: `--strict-kernel` checks every generated `.rhcert` witness, and intentional mutant injections (off-by-one bounds, overflow, secret leaks) are rejected by `rheniumc`.

> [!TIP]
> Enable `--verify-translation` alongside `--no-abort-alloc` in release CI builds (`rheniumc -O2 -g --no-abort-alloc --verify-translation`). Both flags add negligible build time while continuously checking every optimized function in your codebase.
