---
name: rhenium
description: "Author, verify, and build Rhenium (.rhn) programs using rheniumc --check --diagnostics=json, Tier-2 SMT counterexamples, modular contracts, and .rhi module interfaces."
---

# Rhenium Verification Workflow

Rhenium compiles `.rhn` source to native code only after parsing, exact type
checking, and proof verification succeed with zero unresolved obligations.
Use machine-readable JSON diagnostics and concrete counterexamples to close
proofs systematically.

## Iterative Verification Loop

Run `rheniumc` in check mode with JSON diagnostics and a persistent VC proof
cache:

```bash
rheniumc --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc file.rhn
```

When working inside this repository via `make`:

```bash
rheniumc --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc ./file.rhn
```

On success (`exit 0`), stderr prints:

```json
{"ok":true,"diagnostics":[]}
```

On failure (`exit 1`), stderr prints structured diagnostics:

```json
{
  "ok": false,
  "diagnostics": [
    {
      "severity": "error",
      "phase": "proof",
      "file": "file.rhn",
      "span": {"line": 2, "column": 12, "end_line": 2, "end_column": 24, "offset": 48, "end_offset": 60},
      "message": "cannot establish that this index is in bounds",
      "detail": "...\ncounterexample: index = 0, input.len = 0",
      "obligation": "index_in_bounds",
      "counterexample": {"index": "0", "input.len": "0"},
      "suggestion": "add `requires index < seq.len`, a loop invariant, or an `if (index >= seq.len)` guard"
    }
  ]
}
```

### Reading Counterexamples

Every printed `counterexample` is independently checked by the concrete
evaluator against the sliced premises and the negated goal. Treat it as a
minimal witness showing how the obligation can fail:

1. Check whether the counterexample represents a **real bug** in the code
   (for example `a = -128, b = -1` on `i8` division, or `input.len = 0, index = 0`).
   If so, guard the branch or fix the expression.
2. If the counterexample violates an **unstated precondition** of the function,
   add a `requires` clause.
3. If the counterexample violates a **loop relationship** lost across
   iterations, add a loop `invariant` (or an intermediate `assert` checkpoint).
4. If the counterexample arises at a **call site**, either strengthen the
   callee's `ensures` contract (callees with `ensures` are verified opaquely!)
   or prove the callee's `requires` before calling.

## Discharging Common Obligations

| `obligation` | Typical fix |
| --- | --- |
| `index_in_bounds` | Add `requires index < slice.len`, an early-return guard `if (index >= slice.len) { return ...; }`, or a loop `invariant`. |
| `sub_slice_in_bounds` | Establish `start <= end && end <= seq.len` before `seq[start..end]`. |
| `arithmetic_fits` | Bound operands with `requires`, an `if` guard, or use `wrapping { ... }` for intentional modulo arithmetic (no calls allowed inside `wrapping`). |
| `divisor_nonzero` | Add `requires d != 0` or guard `if (d == 0) { ... }`. |
| `signed_division_fits` | Exclude `T.min / -1` (for example `requires a > i64.min || b != -1` or `requires b > 0`). |
| `shift_count_in_range` | Prove `0 <= shift && shift < width` (for `u32`, `shift < 32`). |
| `conversion_preserves_value` | Prove the source fits `[Dest.min, Dest.max]` before `Dest(x)`, or convert inside `wrapping { ... }`. |
| `conversion_produces_valid_enum` | Prove the integer equals one of the enum's declared case values (holds even inside `wrapping`). |
| `requires_clause` | Prove the callee's `requires` predicate at the call site; remember callees with `ensures` expose only their contract, not their body. |
| `ensures_clause` | Prove the postcondition on every `return` path; use `result` for the return value and `old(expr)` for pre-call state. |
| `loop_invariant` | Prove the invariant on entry and on every back edge (`continue` and loop-body fallthrough); do not restate the loop condition as an invariant. |
| `termination_decreases` | Supply a `decreases` expression that is `>= 0` and strictly decreases on every back edge or recursive call. |
| `struct_invariant` | Establish every `invariant` field predicate on struct construction, field mutation, and `out` field writes. |
| `refinement_predicate` | Establish the `where` predicate of a refined `type` alias before initialization, assignment, argument passing, or return. |
| `float_to_int_fits` | Prove `finite(x)` and exact destination bounds around `IntType(trunc/floor/ceil/round(x))` (watch binary32/binary64 boundary rounding). |
| `assert` | Break multi-step arithmetic or quantifier proofs into smaller `assert` checkpoints or helper `lemma` calls. |

## Core Language & Specification Patterns

- **Exact widths, contextual literals**: `u8`/`u32`/`u64`/`usize`, `i8`/`i32`/`i64`/`isize`,
  `float16`/`float32`/`float64`/`float128`. No implicit promotions. Unsuffixed
  integer literals take their type from context; `T.min` and `T.max` give exact
  bounds.
- **No `var` keyword**: mutable locals are bare `u32 pos = 0;`; immutable
  bindings use `const u32 limit = 10;`. Read-only slices/pointers use
  `const u8[]` / `const u8*`.
- **Postfix types**: `u8[64]` is a 64-byte array, `u8[]` is a slice view,
  `u8*[64]` is an array of 64 pointers.
- **Bitwise precedence**: `&`, `^`, `|` bind tighter than comparisons (`==`, `!=`, `<`, `<=`, `>`, `>=`).
- **Modular contracts**:
  ```rhenium
  pub i64 find(const u32[] values, u32 needle)
  reads values
  ensures result == -1 || (result >= 0 && usize(result) < values.len && values[usize(result)] == needle)
  {
      // ...
  }
  ```
- **Pure ghost specifications, lemmas, and bounded quantifiers**:
  - `spec T f(...) { ... }`: pure ghost function erased before LLVM; unfolded
    and constant-evaluated by the prover.
  - `lemma name(...) requires ... ensures ... { ... }`: checked proof helper
    callable in proofs and erased before LLVM.
  - `forall (u32 i in lo..hi) pred(i)` and `lo..=hi`: bounded universal
    quantifier for `requires`, `ensures`, `invariant`, and `assert`.
- **Refinement types & `must_use`**:
  - `type Month = u8 where 1..=12;`, `type NonEmpty = const u8[] where len > 0;`,
    `type UnitFloat = float64 where finite(self) && self >= 0.0 && self <= 1.0;`
    carry invariants automatically on parameters and reads, and check them at
    construction/assignment/call/return boundaries.
  - `must_use` on functions or types prevents silent discards; use `_ = expr;`
    to discard a non-linear `must_use` value explicitly.
- **Floating-point proofs**:
  - Use `finite(x)` plus bounds in `requires` or `if` guards, and explicit
    rounding (`u8(round(x))`, `i32(trunc(x))`, `usize(floor(x))`, `u32(ceil(x))`)
    before converting floats to integers.
- **Resources, lifetimes, fallible allocation & stack budgets**:
  - `defer cleanup(handle);` runs in LIFO order on every scope exit.
  - `consume struct Handle { ... }` enforces linear ownership (no leaks, no
    double-consume, consistent across branches).
  - Sub-slices (`buf[start..end]`) and slices stored in `struct`/`union` are
    checked by lexical lifetime/escape analysis.
  - `T[n] buf else { return ...; };` handles OOM explicitly with zero `abort()`
    calls and proves both OOM and success paths (`--no-abort-alloc` enforces
    fallible allocation across a module).
  - `stack_limit N` on functions and `--max-stack-bytes=N` enforce static
    call-graph worst-case stack budgets across modules (propagated in `.rhi`).
- **Portable SIMD, portable assembly, runtime CPU dispatch & `secret` constant-time types**:
  - **SIMD types**: `{u8,i8}x{8,16,32,64}`, `{u16,i16}x{4,8,16,32}`,
    `{u32,i32,f32}x{2,4,8,16}`, `{u64,i64,f64}x{2,4,8}`, and `mask2`..`mask64`.
    Use `VecT(scalar)` splats, `VecT{...}` literals, `.lanes`, `v[i]`,
    bounds-proved `vload`/`vload_bytes`/`vload_partial`/`vstore`/`vstore_bytes`/
    `vstore_stream`/`vstore_partial`, `vadd_sat`/`vsub_sat`, `vmin`/`vmax`,
    `vabs`/`vabs_diff`, `vavg`/`vavg_round`, `vfma`, `vcast`/`vwiden_lo/hi`/
    `vnarrow_sat/trunc`/`vbitcast`, `vselect`, `vmovemask`, `vany`/`vall`,
    `vmask_first`/`vmask_from_bits`, `vshuffle`, `vpshufb`, `vzip_lo/hi`,
    `vunzip_lo/hi`, `vshift_lanes_left/right`, `vhsum`/`vhsum_wide`/`vhmin`/
    `vhmax`, `vsad`, `vdot_i16`/`vdot_u8_i8`/`vdot_u8_u8`.
  - **Portable assembly builtins**: `addc_u32/64`, `subb_u32/64`,
    `mul_wide_u32/u64/i64`, `umulh_u64`, `smulh_i64`, `rotl32/64`, `rotr32/64`,
    `ctz32/64`, `clz32/64`, `popcnt32/64`, `bswap16/32/64`, `bitreverse32/64`,
    `pext32/64`, `pdep32/64`, `clmul_u64`, `clmul_u64x2`, `load_le16/32/64`,
    `store_le16/32/64`, `load_be16/32/64`, `store_be16/32/64`, `ct_select`,
    `prefetch_read/write`, and `simd_mismatch_u8x16`.
  - **Runtime CPU dispatch**: annotate ISA-specialized helpers with
    `target_feature("avx2")` / `target_feature("avx512f")` /
    `target_feature("pclmul")` / `target_feature("pmull")` and gate callers with
    `if (cpu_has("..."))` (or early-return `if (!cpu_has("...")) { return ...; }`).
    Calling a `target_feature` function without compile-time dominance is a type
    error; cross-architecture `cpu_has` probes fold to `false` at codegen.
  - **Constant-time `secret` types**: qualify sensitive values/buffers with
    `secret` (`secret u64`, `secret u32x8`, `const secret u8[]`). The compiler
    forbids secret branches (`if`/`while`/`for`/`match`/`?:`/`&&`/`||`),
    secret memory/lane indices, `/` and `%`, and secret shift/rotate counts.
    Use bitwise `&`/`|` on `secret bool`, branchless `ct_select`/`vselect`/
    `vpshufb`, and explicit `declassify(...)` at output boundaries.
  - `cfg("NAME")` evaluates to a compile-time `bool` controlled by
    `--cfg NAME[=true|false]` / `-D NAME[=true|false]`, pruning untaken
    branches before verification and LLVM emission.
  - Constant array tables (`const T[N] tbl = { ... };`) automatically infer
    tight `[min, max]` intervals, and `out` struct calls preserve unmodified
    field facts.
- **C interop & `unsafe`**:
  - Raw pointer dereference (`*p`), indexing (`p[i]`), `&x`, `raw_ptr(seq)`,
    and `extern unsafe` C calls require an explicit `unsafe { ... }` block;
    `const` pointee immutability remains enforced even inside `unsafe`.
  - Generate target-stamped C binding `.rhi` interfaces with
    `rhenium-c-import -o mod.rhi spec.capi` and wrap them in safe `consume`
    handles and `defer` cleanups.

## Multi-Module Builds & Solver Flags

```bash
# Separate compilation via binary .rhi module interfaces
rheniumc -O2 --emit-obj=bounds.o --emit-interface=ifaces/math.bounds.rhi bounds.rhn
rheniumc -O2 -I ifaces -o app app.rhn bounds.o

# Direct multi-file build (topologically sorted automatically)
rheniumc -O2 -o app main.rhn bounds.rhn
```

SMT and cache controls:

- `--smt-solver=builtin` (default): zero-dependency exact `QF_LIA` solver
  (Simplex + Branch-and-Bound + DPLL(T) + small-domain checker).
- `--smt-solver=z3|cvc5|bitwuzla|<path>`: external SMT-LIB2 solver over stdio.
- `--smt-solver=none`: Tier-1 abstract interpretation only.
- `--smt-rlimit=N`: deterministic solver step budget (default `20000`).
- `--proof-cache=PATH` (or `RHENIUM_PROOF_CACHE=PATH`): persistent
  content-addressed binary VC cache keyed by `(canonical_vc_hash, solver_version)`.
- `--no-abort-alloc`: forbid bare infallible `T[n] buf;` declarations (require
  explicit `else { ... }` OOM handlers).
- `--max-stack-bytes=N`: enforce a static worst-case call-graph stack frame
  budget across local and `.rhi`-imported functions.
- `--emit-certificate[=PATH]`: write a binary `.rhcert` proof certificate that
  can be audited offline by standalone `rhenium-verify-cert [--strict] FILE.rhcert`.
- `--strict-kernel`: require every obligation to carry an elementary
  kernel-checked witness (Farkas/Branch-and-Bound/DPLL(T) tree, interval
  arithmetic, float-to-int rounding, enum membership, or constant evaluation),
  rejecting any fallback `DomainStep`.
- `--verify-translation` / `--translation-validator=builtin|alive-tv`: validate
  pre-opt against post-`-O2` LLVM IR under Alive2 poison/UB refinement
  semantics, exact-width differential execution, and structural safety audits
  (blocking object emission on mismatch).
- `--mcpu=CPU` / `--mattr=FEATURES`: target CPU tuning (`generic`, `native`,
  or LLVM CPU name) and target feature flags.
- `--cfg NAME[=true|false]` / `-D NAME[=true|false]`: set compile-time
  `cfg("NAME")` boolean flags.
- `-g` / `--debug-info`: emit verified DWARF debug information for `gdb`/`lldb`.

## Formatting & Validation

Always format modified `.rhn` files with `rhenium-fmt` before finishing:

```bash
rhenium-fmt --in-place file.rhn
```
