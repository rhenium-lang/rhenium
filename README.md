# Rhenium

Rhenium is a proof-gated systems language with C-familiar declarations,
exact-width integers and IEEE floating-point values, explicit memory views,
and ahead-of-time LLVM code generation. A source file reaches LLVM only after
parsing, type checking, and safety proof complete without errors.

```text
.rhn source -> lexer/parser -> typed AST -> VerificationIR -> prover
           -> proof-checking kernel (.rhcert) -> LLVM IR (optional translation validation)
           -> executable/library
```

The compiler has one frontend and one backend. The formatter and language
server consume the same lexer, AST, parser, semantic model, prover, and
diagnostic types as the command-line compiler.

## Quick start

Build the tools:

```bash
make
  rhenium_fmt \
  rhenium_lsp \
  rhenium_c_import \
  rhenium_verify_cert
```

Compile and run the Base64 example:

```bash
rheniumc \
  ./examples/base64_codec.rhn \
  -o /tmp/rhenium-base64
/tmp/rhenium-base64
```

Check a program without emitting code (or emit structured JSON diagnostics with
concrete counterexamples and a persistent VC proof cache):

```bash
rheniumc --check ./program.rhn
rheniumc \
  --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc \
  ./program.rhn
```

Print verified LLVM IR:

```bash
rheniumc --emit-ir ./program.rhn
```

Build the C/C++ export example as a static library and generated header:

```bash
rheniumc \
  --static-library --emit-header=/tmp/foreign_exports.h \
  -o /tmp/libforeign_exports.a \
  ./examples/foreign_exports.rhn
```

Compile separate modules via binary `.rhi` interfaces or build multiple `.rhn`
files in one command (topologically sorted automatically):

```bash
# Separate compilation via .rhi module interfaces
rheniumc -O2 --emit-obj=bounds.o --emit-interface=ifaces/math.bounds.rhi bounds.rhn
rheniumc -O2 -I ifaces -o app app.rhn bounds.o

# Or compile and link multiple .rhn files directly
rheniumc -O2 -g --no-abort-alloc --max-stack-bytes=8192 -o app app.rhn bounds.rhn

# Import a narrow C API into a target-stamped .rhi interface
rhenium-c-import -o ifaces/posix.dirent.rhi dirent.capi

# Emit and independently verify a binary proof certificate (zero prover/SMT/LLVM TCB)
rheniumc --check --strict-kernel --emit-certificate=/tmp/app.rhcert app.rhn
rhenium-verify-cert --strict /tmp/app.rhcert

# Compile at -O2 with host CPU tuning, compile-time flags, and translation validation
rheniumc -O2 --mcpu=native --cfg fast_encode=false --verify-translation -o app app.rhn
```

Format a file and run the complete test suite:

```bash
rhenium-fmt --in-place ./program.rhn
make test
```

## Language at a glance

```rhenium
module examples.first;

u8 first(noalias const u8[] input)
requires input.len > 0
{
    return input[0];
}

i32 main() {
    const u8[3] bytes = b"abc";
    print(bytes);
    return i32(first(bytes));
}
```

Important rules:

- `uN` and `iN` preserve their exact declared width; values are never promoted
  implicitly.
- An unsuffixed integer literal is an exact ideal constant and acquires a type
  only from a unique declaration, operand, argument, return, or indexing
  context. A suffix remains binding when explicit width intent matters.
- `float16`, `float32`, `float64`, and `float128` preserve their exact IEEE
  binary format; floating widths are never promoted implicitly. The prover
  tracks IEEE finiteness and intervals (`finite(x)`), and float-to-integer
  conversions require an explicit rounding function (`trunc`, `floor`, `ceil`,
  `round`) proved finite and within the destination integer bounds.
- Postfix type constructors apply left to right: `u8*[64]` is an array of 64
  byte pointers, while `u8[64]*` is a pointer to a 64-byte array.
- `T[]` is a pointer-and-length view; half-open `seq[start..end]` sub-slicing,
  local/returned slices, and slices inside `struct` and tagged `union` values
  are statically checked by lexical lifetime/escape analysis.
- `struct` declarations support C LP64 layout, `const` fields, contextual and
  typed compound literals, and prover-checked `invariant` clauses; tagged
  `union` values require exhaustive payload `match`.
- `type Name = T where pred;` defines refinement/subset types (such as
  `type Month = u8 where 1..=12;` and `type NonEmpty = const u8[] where len > 0;`)
  whose predicates are checked at construction/assignment boundaries and
  assumed automatically on parameters and reads. `must_use` prevents silent
  discards unless explicitly written `_ = expr;`.
- `defer` executes cleanup statements in LIFO order across every scope exit,
  and `consume struct` / `consume` parameters enforce linear resource ownership
  against leaks and double-close at compile time.
- `T[count] values;` is a runtime-sized automatic owner whose call-free
  unsigned extent is proved, captured once, heap-backed, and released on every
  scope exit without dynamic stack allocation. Adding an explicit
  `T[count] values else { return ...; };` handler eliminates `abort()` on OOM
  and proves both paths (`--no-abort-alloc` forbids bare infallible
  allocations). `stack_limit N` and `--max-stack-bytes=N` enforce static
  call-graph worst-case stack budgets (propagated across `.rhi` module
  boundaries).
- `unsafe { ... }` quarantines raw pointers (`*p`, `p[i]`, `&x`, `raw_ptr`),
  `null`, `extern struct`, and `extern unsafe` C functions while preserving
  `const` immutability. Standalone `rhenium-c-import` parses allowlisted C
  headers via `libclang` into target-stamped `.rhi` interfaces with native
  link/shim metadata.
- `-g` / `--debug-info` emits verified DWARF debug information via
  `LLVMDIBuilder` across `-O0` and `-O2` builds.
- `noalias` is a caller contract proved from argument origins at every
  safe-language call; `export`/`extern` is the explicit foreign ABI boundary.
  `out` passes a mutable result location that must be disjoint from every other
  memory argument at the call.
- `requires`, `ensures` (with `result` and `old(...)`), `modifies`/`reads`
  frame clauses, `decreases` termination measures, pure ghost `spec` functions,
  checked `lemma` declarations, bounded `forall` quantifiers, inline `assert`
  checkpoints, and standalone `.rhcert` v2 SHA-256 proof certificates verified
  offline by `rhenium-verify-cert`.
- First-class fixed-width SIMD vector and mask types (`u8x16`, `u8x32`,
  `i16x8`, `u32x4`, `u32x8`, `u32x16`, `u64x2`, `f32x4`, `mask16`, `mask32`,
  etc.) with bounds-proved loads/stores (`vload`, `vload_bytes`, `vload_partial`,
  `vstore`, `vstore_bytes`, `vstore_stream`, `vstore_partial`), saturating/widening
  arithmetic, `vpshufb`, `vshuffle`, `vsad`, `vdot_i16`, `vdot_u8_i8`, and
  horizontal reductions—all verified without `unsafe`.
- First-class portable assembly builtins: carry-chain arithmetic (`addc_u32/64`,
  `subb_u32/64`), wide multiply (`mul_wide_u32/u64/i64`, `umulh_u64`,
  `smulh_i64`), rotates (`rotl32/64`, `rotr32/64`), `popcnt32/64`, `bswap16/32/64`,
  `bitreverse32/64`, `pext32/64`, `pdep32/64`, carry-less multiply (`clmul_u64`,
  `clmul_u64x2`), unaligned little/big-endian wide loads/stores (`load_le*/be*`,
  `store_le*/be*`), branchless `ct_select`, and bounds-proved `prefetch_read/write`.
- Verified single-binary runtime CPU dispatch: `target_feature("avx2,pclmul")` /
  `target_feature("avx512f")` / `target_feature("pmull")` functions can only be
  called when dominated by `cpu_has("...")` (cached x86-64 `cpuid`+`xgetbv` or
  AArch64 `getauxval(AT_HWCAP)`) or a caller declaring the feature, emitting
  per-function LLVM `"target-features"` + `noinline` barriers so portable
  `--mcpu=generic` binaries dispatch straight to native hardware instructions.
- Constant-time `secret` type qualifier (`secret u64`, `secret u32x8`,
  `const secret u8[]`) statically forbidding secret-dependent branches (`if`,
  `while`, `for`, `match`, `?:`, `&&`/`||`), memory/lane indices, division,
  remainder, and secret shift counts while allowing constant-time masked
  `ct_select`, `vselect`, `vpshufb`, shifts by public counts, and explicit
  `declassify(...)` boundaries.
  checkpoints, ordinary branch facts, signed+unsigned 128-bit intervals,
  equivalence-class local aliases, affine relations, known bits, congruences,
  inferred fixed-step recurrences, and multi-clause loop invariants feed the
  prover. Obligations unresolved by Tier-1 abstract interpretation fall back to
  a backend-neutral Tier-2 SMT solver (`builtin` exact `QF_LIA` by default, or
  external `z3`/`cvc5`/`bitwuzla` via `--smt-solver`) using backward fact
  slicing, deterministic `--smt-rlimit` budgets, and a persistent
  content-addressed VC proof cache (`--proof-cache` / `RHENIUM_PROOF_CACHE`).
  Failed obligations report concrete verified counterexamples in both text and
  `--diagnostics=json` output. Every completed proof is checked by an isolated
  proof-certificate checking kernel (`:rhenium_proof_kernel`, no dependency on
  the prover, SMT solver, parser, or LLVM) that independently verifies the
  SHA-256 `VerificationIR` hash, reachable instruction obligation coverage
  (including `requires_clause` and `raw_pointer_safety`), witness-to-IR
  operation/type consistency, exact 128-bit Farkas/Branch-and-Bound/DPLL(T)
  proof trees, interval arithmetic, outward-rounded IEEE float-to-int bounds,
  and enum case membership; `--emit-certificate` writes a SHA-256-authenticated
  binary `.rhcert` v2 artifact re-checkable offline via `rhenium-verify-cert`,
  and `--strict-kernel` requires 100% elementary witnesses. Note that the kernel
  verifies mathematical witness validity and IR obligation coverage rather than
  re-deriving abstract-interpretation facts from source IR—the prover's IR
  lowering and fact extraction remain part of the TCB alongside the kernel.
  `--verify-translation` validates pre-opt against post-`-O2` LLVM IR via
  formal Alive2 poison/refinement SMT checks (scalar arithmetic), exact
  bit-width differential execution (scalar loops/bitwise), and structural
  safety-invariant audits (memory/pointer/call functions), or delegates full
  memory refinement to external `alive-tv` (`--translation-validator=alive-tv`);
  `--require-formal-tv` rejects structural-only fallbacks. Independent
  non-imported functions are proved in parallel (LPT scheduling up to 16
  threads) with deterministic diagnostic ordering; `rhenium-lsp` publishes
  parse/type diagnostics synchronously, auto-discovers `.rhi` module interfaces
  (`-I` / `initializationOptions.modulePaths` / sibling `ifaces/`), supports
  `--cfg` flags, receiver-typed `.` completions, full contract hover, and
  `$/progress` notifications while running per-function incremental proving
  asynchronously with cancellation on edits. Functions
  declaring `ensures` are verified opaquely at call sites; all proof-only
  constructs (`spec`, `lemma`, `assert`, contracts) erase completely before
  LLVM emission. Ordinary arithmetic must be proved non-overflowing;
  `wrapping { ... }` is the explicit modulo region and forbids function calls.
  An unresolved bounds, divisor, shift, overflow, conversion, termination,
  frame, or contract obligation is a compile error.
- Modules declare `module a.b;`, export public declarations with `pub`, and
  import dependencies via `import a.b [as alias];`. Compact binary `.rhi` v5
  interface files are written atomically (`mkstemp` + `rename`) and separate
  the SHA-256 contract hash (public signatures, layouts, contracts,
  `target_feature` metadata, `spec` bodies, dependency hashes) from
  body-derived stack/field-mask trailers so private body edits never invalidate
  downstream interface hashes.
- Fixed array lengths accept named `const` integer expressions
  (`const usize N = 256; u8[N] buf;` stays stack-allocated with zero `calloc`,
  and works in structs/globals/typedefs). Canonical counting `for` loops
  (`for (i32 i = 0; i < n; i++)`, `for (usize i = start; i < end; i++)`)
  automatically synthesize and verify `lo <= i` lower bounds without manual
  `invariant` boilerplate.
- `goto name;` and `name:` provide validated function-local jumps. The prover
  joins resolved predecessor states and iterates backward edges to a
  fail-closed fixed point.
- Range-`for` iterates arrays and slices directly. C-style
  `for (initializer; condition; iteration)` uses Rhenium declarations and
  sends `continue` through the iteration clause; common descending bounds are
  inferred without a repeated invariant. Uniform paired cursor recurrences are
  widened and narrowed conservatively, which removes proof-only bounds branches
  from the Base64 example.
- `lut` builds static lookup tables at compile time; `bits[A..B]` performs
  endian-independent bit extraction; `load_le32`/`load_le64`/`store_le32`/
  `store_le64`, `ctz*`/`clz*`, `bswap*`, `bitreverse32`, and
  `simd_mismatch_u8x16` provide bounds-proved portable wide/bit/SIMD operations
  with zero `unsafe`; and `cfg("NAME")` (`--cfg` / `-D`) provides compile-time
  dead-branch-pruned feature flags.

Fourteen executable programs live in [examples](examples/README.md),
including Base64, CRC-32, UTF-8 validation, wildcard matching, a zero-copy TLV
packet parser with linear session handles, and a compact regular-expression
matcher. A separate source demonstrates C/C++ exports, and
[examples/png](examples/png/README.md) provides a full multi-module verified
RFC 1950/1951 Zlib + ISO 15948 PNG encoder/decoder (SHA-256 identical to
`zlib 1.2.11` / `libpng 1.6.37` on the standard benchmark and large-image
fixtures in default mode, with optional `--cfg fast_encode`).
Every executable is compiled, linked, and run; the foreign source is archived,
included from generated C/C++ declarations, linked, and called by both host
languages in the test suite.

## Documentation

- [Documentation index](docs/README.md)
- [Language reference](docs/language.md)
- [Canonical grammar](grammar.md)
- [Type checking and proofs](docs/proofs.md)
- [Compiler architecture](docs/compiler.md)
- [C/C++ exports and native libraries](docs/foreign-exports.md)
- [C API import and unsafe boundary](docs/c-interop.md)
- [Hosted standard I/O](docs/standard_library.md)
- [Formatter](docs/formatter.md)
- [Language server](docs/lsp.md)
- [Agent verification skill](SKILL.md)
- [VS Code extension](../../tools/vscode-rhenium/README.md)
- [Build targets and validation](docs/tooling.md)
