---
title: LLVM Translation Validation
section: Concepts
---

# LLVM Translation Validation

Proving source code safe in `VerificationIR` is necessary, but not sufficient if an aggressive LLVM `-O2` optimization pass miscompiles the lowered IR. Rather than giving up LLVM's x86-64, AArch64, and RISC-V code generation—or writing a separate unoptimized backend—Rhenium validates LLVM's `default<O2>` transformation directly via **translation validation** (`--verify-translation`).

## Refinement Semantics ($\text{src} \sqsubseteq \text{tgt}$)

Let $P_{\text{pre}}$ be the LLVM IR emitted from verified Rhenium before running `LLVMRunPasses("default<O2>")`, and let $P_{\text{post}}$ be the optimized LLVM IR immediately afterward.

Optimization is sound iff $P_{\text{post}}$ **refines** $P_{\text{pre}}$ on every input state $x$ where $P_{\text{pre}}(x)$ avoids immediate undefined behavior—preserving both return values and observable post-state memory:

$$P_{\text{pre}} \sqsubseteq P_{\text{post}} \;\iff\; \forall x.\; \Big(\neg\text{UB}(P_{\text{pre}}, x) \implies \neg\text{UB}(P_{\text{post}}, x) \;\land\; \text{MemRefines}(P_{\text{pre}}, P_{\text{post}}, x) \;\land\; \big(\text{Def}(P_{\text{pre}}, x) \implies \text{Def}(P_{\text{post}}, x) \land \text{Val}(P_{\text{post}}, x) = \text{Val}(P_{\text{pre}}, x)\big)\Big)$$

Under Alive2-compatible LLVM poison semantics, the optimizer may refine `poison` into a concrete value, but it must **never**:

- Introduce immediate UB (e.g., division by zero, out-of-bounds/misaligned memory access, overlapping `memcpy`, or violated parameter preconditions) where $P_{\text{pre}}$ had no UB,
- Smear partial-byte `poison` across adjacent defined bytes (e.g., lowering a 4-byte `memcpy` into a wide `load i32` + `store i32` when one byte may be poison),
- Return `poison` or a different concrete value when $P_{\text{pre}}$ returned a defined value,
- Drop `ct_select` constant-time inline assembly barriers or alter exported globals or ABI calling conventions.

## Built-In Native `QF_BV` + `QF_AUFBV` Validator (Default)

`--verify-translation` (`--translation-validator=builtin`) runs completely in-process with **zero external solver dependencies**, powered directly by Rhenium's built-in SMT solver (`src/smt/`):

1. **Module & ABI integrity**: Verifies that every `define` header parses cleanly, preserves calling convention, variadic/address-space/ABI attributes (`zeroext`/`signext`/`inreg`/`sret`/`byval`), forbids strengthening parameter preconditions (`noundef`/`nonnull`/`dereferenceable`/`range`), verifies target return `range(iN lo, hi)` attributes, preserves exported global definitions (while permitting benign `GlobalOpt` `unnamed_addr`/`dso_local` annotations and dead-stripping of unused `external` declarations), preserves `nobuiltin` on fallible `@calloc`, and requires exact Rhenium constant-time `asm sideeffect "", "=r,0"` barriers.
2. **Formal 1..128-bit `QF_BV` + `QF_AUFBV` symbolic refinement**:
   - Models every SSA value as a `(value, defined)` pair with symbolic `arg_def_i` for non-`noundef` arguments and exact LLVM `nsw`/`nuw`/`exact`/shift/division/overflow/GEP `inbounds`/`nuw`/`nusw` poison semantics.
   - Models byte-addressed memory using three symbolic arrays over the full 64-bit address space: `mem_val0` (bytes), `mem_def0` (per-byte definedness), and `mem_valid0` (allocation validity), plus symbolic non-null, aligned, mutually disjoint stack frame bases initialized with `def = false`.
   - Enforces alignment, non-wrapping address ranges, exact power-of-2 element strides, and LLVM's equal-or-disjoint overlap UB semantics for `@llvm.memcpy`, while failing closed (`Unknown`) on unsupported features (`volatile`/`atomic` accesses, `i1` byte memory, dynamic `alloca`, `@llvm.lifetime.*` with stack allocas, or nondeterministic source `freeze` over poison).
   - Verifies both return values and post-state memory agreement at a universally quantified valid probe address via the built-in `QF_AUFBV` solver (`src/smt/`), with every `UNSAT` refinement proof independently checked against the query by `SmtProofChecker`.
3. **Differential & structural tiers**: Loop-bearing or opaque-call functions that exceed acyclic symbolic encoding fall back to bounded concrete differential execution (checking immediate UB before return-value comparison) and structural/ABI verification:
   - `--verify-translation`: enables all tiers (formal `QF_BV`/`QF_AUFBV` where supported, bounded differential execution, and structural/ABI checks).
   - `--require-formal-tv`: forbids structural-only fallback (still permitting bounded differential verification on loop-bearing functions).
   - `--require-exact-formal-tv`: forbids both structural and differential fallback, requiring exact formal `QF_BV`/`QF_AUFBV` refinement for every function in the module.

```bash
# Default in-process validation on release builds (zero external binaries)
rheniumc -O2 -g --no-abort-alloc --verify-translation --emit-obj=mod.o mod.rhn

# Require exact formal QF_BV / QF_AUFBV refinement with no differential or structural fallback
rheniumc -O2 --verify-translation --require-exact-formal-tv --emit-obj=kernel.o kernel.rhn
```

## Optional External Alive2 Cross-Check (`--translation-validator=alive-tv`)

For independent cross-checking against upstream Alive2 on critical loop-free or unrolled kernels, opt into `--translation-validator=alive-tv`:

```bash
rheniumc -O2 --verify-translation --translation-validator=alive-tv --require-formal-tv \
  --emit-obj=kernel.o kernel.rhn
```

## Layered Verification: Grammar Fuzzing + Cross-Arch Parity

Outside the zero-Python `make`, `make check`, and `make docs` build and test pipeline, translation validation pairs with an optional standalone differential grammar fuzzer (`tests/fuzz/rhenium_fuzz.py`) that generates random proved programs across structs, unions, slices, `wrapping`, SIMD, `secret`, `consume`, and `defer`, and asserts:

1. **Zero sanitizer traps**: compiles and runs under `-O0` with ASan + runtime UB trap assertions.
2. **Optimization parity**: `-O0` output equals `-O2 --verify-translation` output bit-for-bit.
3. **Cross-architecture parity**: x86-64 `-O2` output equals AArch64 `-O2` output bit-for-bit (validated under hardware / `qemu-aarch64-static`).
4. **Mutant rejection**: intentional off-by-one, overflow, alias, and `secret` leak mutants are rejected at compile time.
