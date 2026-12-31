---
title: Rhenium Programming Language
section: Get Started
---

# Rhenium

**Prove the bounds. Drop the checks.**

Rhenium compiles `.rhn` source modules to native x86-64 and AArch64 machine code via LLVM. Before code generation begins, the compiler proves every slice and array index, sub-slice range, integer arithmetic operation outside `wrapping { ... }`, shift width, divisor, float-to-integer conversion, lexical lifetime, linear `consume` handle, and user-supplied `requires`/`ensures` contract at compile time—emitting `nsw`/`nuw`/`noalias` LLVM IR with zero compiler-inserted runtime bounds checks. Raw pointers and foreign C calls are quarantined inside explicit `unsafe { ... }` blocks.

<!-- rhn:hero-demo -->

## Verification and Compilation Pipeline

<svg viewBox="0 0 820 148" width="100%" role="img" aria-label="Rhenium compilation and verification pipeline" style="max-width:820px;display:block;margin:1.25rem 0;font-family:var(--font-mono);font-size:12px;">
  <defs>
    <marker id="rhn-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--rhn-muted)" />
    </marker>
  </defs>
  <rect x="6" y="34" width="122" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="67" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">.rhn Source</text>
  <text x="67" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Lexer + Parser</text>

  <line x1="128" y1="65" x2="152" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="156" y="34" width="136" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="224" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Type &amp; Secret</text>
  <text x="224" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Tier 0 + Lifetimes</text>

  <line x1="292" y1="65" x2="316" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="320" y="18" width="212" height="94" rx="4" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)" stroke-width="1.5"/>
  <text x="426" y="42" text-anchor="middle" fill="var(--rhn-ink)" font-weight="700">Static Prover</text>
  <text x="426" y="62" text-anchor="middle" fill="var(--rhn-muted)" font-size="10.5">Tier 1: SSA Abstract Interpreter</text>
  <text x="426" y="80" text-anchor="middle" fill="var(--rhn-muted)" font-size="10.5">Tier 2: Built-In SMT (src/smt/)</text>
  <text x="426" y="99" text-anchor="middle" fill="var(--rhn-accent-ink)" font-size="10.5">→ .rhcert Proof Kernel</text>

  <line x1="532" y1="65" x2="556" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="560" y="34" width="124" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="622" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">LLVM -O2</text>
  <text x="622" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">+ Translation Val</text>

  <line x1="684" y1="65" x2="706" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="710" y="34" width="104" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="762" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Native Binary</text>
  <text x="762" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">x86-64 / ARM64</text>
</svg>

## What Rhenium Looks Like

Hover over underlined symbols, builtins, or types in the snippets below (or focus a code block and press Left/Right arrows) to inspect their precomputed `rhenium-lsp` signature, contracts, and documentation.

### Prove untrusted bounds once, insert zero extra checks

```rhenium check
module demo.record;

/// Return the payload of a `[u16 big-endian length][payload]` prefix,
/// or an empty slice if `msg` is truncated.
pub const u8[] payload(const u8[] msg)
ensures result.len <= msg.len
{
    if (msg.len < 2) {
        return msg[0..0];
    }
    const usize n = usize(load_be16(msg, 0));
    if (n > msg.len - 2) {
        return msg[0..0];
    }
    return msg[2..2 + n];
}
```

The two `if`s you wrote validate the untrusted length prefix. The compiler proves they are sufficient and inserts no additional bounds checks. Delete the second `if` and compilation fails with `cannot establish that this sub-slice range is in bounds` (`counterexample: n = 1, msg.len = 2`).

### One portable SIMD kernel for x86-64 and AArch64

```rhenium check
module demo.simd_sad;

/// Sum of absolute differences, 16 bytes per step, with a proved scalar tail.
pub u64 sad(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= usize.max / 255
ensures result <= u64(a.len) * 255
{
    u64 total = 0;
    usize i = 0;
    while (i + 16 <= a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        total += vsad(vload_bytes(u8x16, a, i), vload_bytes(u8x16, b, i));
        i += 16;
    }
    while (i < a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        const u8 d = x >= y ? x - y : y - x;
        total += u64(d);
        i++;
    }
    return total;
}
```

Zero `target_feature` flags, zero padding requirements. On generic x86-64 `-O2`, the vector loop emits SSE2 `movdqu` + `psadbw` + `pshufd` + `paddq`; on generic AArch64 `-O2`, the same source emits NEON `uabd` + widening reduction. Change `i + 16` to `i + 15` and the compiler rejects `vload_bytes` with `counterexample: i = 0, a.len = 15, b.len = 15`. For optional runtime AVX2/AVX-512 specialization guarded by `cpu_has(...)`, see [Tutorial 4: Portable SIMD & CPU Dispatch](tutorials/04-portable-simd-dispatch.html).

### Reject secret-dependent branches at compile time

```rhenium check
module demo.tag;

/// Compare 16-byte authentication tags without secret-dependent branches.
pub bool tag_equal(const secret u8[] expected, const u8[] given)
requires expected.len == 16
requires given.len == 16
{
    secret u8 diff = 0;
    for (usize i = 0; i < 16; i++)
    decreases 16 - i {
        // if (expected[i] != given[i]) { return false; }  // rejected
        diff |= expected[i] ^ given[i];
    }
    return declassify(diff == 0);
}
```

Uncommenting the early-exit `if` fails compilation with ``error[type]: cannot branch on `secret` condition in `if` ``. The `secret` qualifier enforces constant-time discipline on source and IR operations (forbidding secret branches, memory/lane indices, division, and secret shift counts); backend code generation and CPU microarchitecture remain outside this type-level check.

## No Rhenium runtime library

Compile verified Rhenium modules to ordinary native objects and link them into existing C or C++ builds—with no garbage collector, unwinder, or language startup code. All introductory examples on this page and the repository README compile with zero undefined symbols on generic x86-64 and AArch64 Linux:

```bash
rheniumc -O2 --emit-obj=sad.o sad.rhn && nm -u sad.o
```

Dynamic allocation, hosted I/O, OS access, and specific float/wide-int operations are opt-in and carry a [documented object-symbol footprint](concepts/04-portable-assembly-model.html).

## Proved at compile time. C-speed at runtime.

We separate two distinct performance questions across two companion repositories: **1:1 scalar C parity** ([rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks)) and **idiomatic SIMD verified libraries** ([rhenium-lang/libs](https://github.com/rhenium-lang/libs)).

### Clean-room paired kernels vs. Clang `-O2`

Measured single-threaded on Intel Xeon Silver 4110 (`-mcpu=x86-64`, 64-byte aligned, pinned logical CPU 11, 36 balanced blocks) against Clang 21.1.3 `-O2` sharing the exact same `/usr/lib64/libLLVM.so.21.1`. All six verified kernels pass `--minimal-tcb` and emit **0 compiler-inserted bounds checks and 0 traps**. Values `< 1.000×` mean Rhenium took less time than Clang:

| Kernel | Dataset | Clang `-O2` | Rhenium `-O2` | Elapsed Rhn / Clang (< 1.000× faster) [95% CI] |
| --- | --- | ---: | ---: | ---: |
| `base64_decode` | 1 MiB encoded | 1.47 GiB/s | 1.64 GiB/s | **0.892×** `[0.887, 0.894]` |
| `utf8_validate` | 1 MiB mixed | 0.73 GiB/s | 0.73 GiB/s | **0.986×** `[0.984, 0.999]` |
| `utf8_validate` | 1 MiB ASCII | 2.70 GiB/s | 2.68 GiB/s | **1.002×** `[0.998, 1.005]` |
| `crc32_scalar` | 1 MiB random | 0.33 GiB/s | 0.34 GiB/s | **1.000×** `[0.980, 1.011]` |
| `adler32_scalar` | 1 MiB random | 1.83 GiB/s | 1.84 GiB/s | **1.000×** `[0.993, 1.014]` |
| `png_paeth_unfilter` | 1024×256 grad / rand | 0.47 / 0.47 GiB/s | 0.47 / 0.47 GiB/s | **1.001×–1.003×** |
| `binary_search` | 2K / 50K / 8M keys | 67.6 / 106.7 / 343.0 ns | 67.6 / 106.3 / 343.0 ns | **0.998×–1.003×** |

On `-mcpu=skylake-avx512`, all six kernels likewise stay within 0.8% of Clang or faster (`0.897×` to `1.008×` elapsed time; identical-code Clang A/A controls measured `0.989×–1.006×` across all 20 datasets).

### When Compile-Time Proofs Outperform Idiomatic C

**Compile-time proofs can give LLVM facts that ordinary C doesn't.**

Using the same LLVM 21.1.3 `-O2` backend (`libLLVM.so.21.1`), Rhenium lowers statically verified refinement types, proved non-wrapping `u32` arithmetic, and cross-module `.rhi` contracts to `!range`, `udiv exact`, `nuw`, and omitted callee checks. On selected refinement and cross-module kernels in the reproducible `beyond-c/` suite at [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), this cuts runtime by approximately **10–48%** (and up to **87%** on some `uint32_t`-indexed loops) against straightforward `restrict`-annotated C11. Other kernels are at parity, one shows an observed SSE2 slowdown (`avg12_u16`), and tuned C or strict C++ enums match most of these results. Measured on one Intel Xeon Silver 4110 (each run pinned to one logical CPU) across three x86 target levels (`x86-64`, `x86-64-v3`, `skylake-avx512` at matched YMM width).

![Compile-time proofs can give LLVM facts that ordinary C doesn't](assets/og/og-beyond-c.png)

**Evidence (runtime relative to Clang 21.1.3 `-O2`; lower is better):**

- **Bounded division** (`u16 where 0..=4095`, `a / 7`): **0.519–0.554×** (uniform), or **0.581–0.592×** with four hot buckets. `__builtin_assume` did not recover the bounded-division optimization (`0.988–1.012×`). Both a full-range UB-free multiply-shift (`((uint64_t)a * 74899u) >> 19`, `0.518–0.553×` / `0.578–0.595×`) and C++20 unfixed enums over genuine enum arrays under `-fstrict-enums -fshort-enums` (`0.513–0.551×` / `0.578–0.597×`) match Rhenium.
- **Narrowed SIMD multiply** (10-bit × 5-bit, `hdr10_gain`): **0.737–0.775×**. UB-free C with explicit `&` masks matches on AVX2 (`0.774×`) and Skylake-AVX512 (`0.761×`), and reaches `0.788×` on SSE2; UB-free 16-bit truncating C matches on all three targets (`0.735–0.769×`).
- **Exact division** (`u32 where self % 12 == 0`, `off / 12`): **0.880×** on AVX2, **0.903×** on Skylake-AVX512, parity (`0.998×`) on SSE2. `__builtin_assume(off % 12 == 0)` did not help Clang (`0.995–1.002×`). The unchecked hand-written inverse matches on AVX2 and Skylake-AVX512 (`0.881–0.901×`), with parity on SSE2 (`0.999×`).
- **Separate-module 8×8 blocks (`-fno-lto`):** **0.711–0.762×** against defensive separate-TU C that rechecks its arguments on every call (`0.737–0.802×` against unrolled defensive C, which itself runs at `0.951–0.964×`). Unchecked separate-TU C is faster (`0.606–0.641×`; Rhenium is 11–24% slower, and its callee receives nine machine arguments versus six for unchecked C), as are `static inline` headers (`0.504–0.632×`) and whole-program LTO (`0.479–0.631×`).
- **`u32` indexing (`nuw`):** `down4_u32` **0.436× / 0.964× / 0.920×** and `rgb24_gray` **0.509× / 0.135× / 0.135×** (SSE2 / AVX2 / Skylake-AVX512) against C with `uint32_t` indices. C rewritten with `size_t` or pixel-count loops matches or comes within about 6% (`0.462× / 0.964× / 0.920×` and `0.138× / 0.135×`), except `rgb24_gray` on SSE2 (`0.635×`).

**Caveats:**

1. **C/C++ can usually match this.** Options include `&` masks, exact reciprocal constants, `size_t` loops, header inlining, or LTO; C++20 enums without a fixed underlying type under `-fstrict-enums -fshort-enums` give Clang the same `!range` fact for bounds of the form $2^n - 1$. Some options are fully safe; others rely on unchecked UB assumptions. Rhenium's advantage is deriving the fact from a checked type.
2. **Validation isn't free, and isn't in the timed refinement kernels.** Rhenium callers are checked at compile time; generated C headers describe the benchmark refinement predicates, and foreign callers across `export c` must satisfy all Rhenium preconditions (violating them is UB). With our scalar early-exit validator, scanning valid raw inputs costs `0.70–0.74 ns/row` on SSE2/AVX2 for `weekly_hist` (~1.0–1.3 passes to break even across all three targets), `0.84–0.87 ns/px` on `hdr10_gain` (~9–11 passes), `0.83–0.85 ns/elem` on `norm24_f32` (~5.5–21 passes on SSE2/AVX2), and `1.25–1.32 ns/vert` on `vertex_div12` (~39–54 `/12` passes on AVX2/Skylake-AVX512). These estimates measure a separate validation scan over valid inputs and exclude conversion or copying into refined storage; validation effectively never pays back where there is little or no speedup (`norm24_f32` on Skylake-AVX512, `vertex_div12` on SSE2).
3. **Results vary by target and measurement noise.** `norm24_f32` runs in `0.615×` (SSE2) / `0.844×` (AVX2) and `0.998×` (AVX-512F). `avg12_u16` shows an observed SSE2 slowdown (`1.016–1.056×` across runs due to `pavgw` pattern matching) and is at parity on AVX2/Skylake-AVX512. Identical-code Clang A/A controls had median `1.001×` (`0.998–1.029×` across 27 suite×target pairs), so treat differences of ~3% as noise. AArch64 was inspected as disassembly only, not timed. All ten benchmark modules pass `--verify-translation` via the structural-safety layer (not formal SMT memory refinement), and `make check-san` sanitizes the C harness/kernels only.
4. **Larger scalar code is mixed.** See the `zlib-scalar` Clang 21 parity table below.

### Scalar `zlib` parity (`rhenium-lang/benchmarks`)

In [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), `zlib-scalar` translates scalar `zlib` deflate/inflate and checksums to pure scalar Rhenium (2,900/2,900 offline-verified obligations, zero packed SIMD instructions verified by `objdump` disassembly audit, 12/12 SHA-256 byte-exact deflate streams across four corpora). Measured against `zlib 1.3.1.2-audit` compiled with the identical Clang 21.1.3 `-O2 -march=x86-64` backend (pinned logical CPU 11):

| Operation (`zlib-scalar`, 4 MiB corpora) | Runtime Ratio (< 1.00× faster) | Throughput Ratio (> 1.00× faster) | Notes |
| --- | ---: | ---: | --- |
| Adler-32 (1:1 `DO16`) | **0.99×** (`2.23` vs. `2.26 ms`) | **1.01×** (`1,790.7` vs. `1,770.7 MiB/s`) | Full parity on identical Clang 21 `-O2 -march=x86-64` |
| Deflate L1 (4 corpora, SHA-256 identical) | **0.93×–1.02×** | **0.98×–1.08×** | Parity to slight edge on fast match-finding |
| Deflate L6 (4 corpora, SHA-256 identical) | **1.03×–1.11×** | **0.90×–0.97×** | 3–11% trailing on deeper hash-chain search |
| Deflate L9 (4 corpora, SHA-256 identical) | **1.03×–1.15×** | **0.87×–0.97×** | 3–15% trailing on longest-match loops |
| Inflate L1/L6/L9 (4 corpora, 12 streams) | **0.74×–0.96×** | **1.04×–1.35×** | Algorithmic: 11-bit vs. 9-bit primary Huffman LUT (not a compiler-proof win) |
| CRC-32 (4 MiB) | **2.14×** (`2.91` vs. `1.36 ms`) | **0.47×** (`1,374.4` vs. `2,936.9 MiB/s`) | Algorithmic: `zlib 1.3.1.2-audit` uses 5-way braided CRC-32 vs. Rhenium's slice-by-8 |

Structural differences (contiguous one-shot slice API vs. streaming `z_stream`, `u32` vs. `u16` hash tables, slice-by-8 vs. 5-way braided CRC-32, and 11-bit vs. 9-bit inflate LUT) are documented in `rhenium-lang/benchmarks`.

### SIMD verified libraries (`rhenium-lang/libs`)

In [rhenium-lang/libs](https://github.com/rhenium-lang/libs), the verified SIMD `zlib` + `png` modules (5,626/5,626 offline-verified obligations, zero `unsafe`, `--no-abort-alloc`, `--verify-translation`, runtime AVX2 + CLMUL dispatch) are measured on Xeon Silver 4110 against system scalar `zlib 1.2.11` and `libpng 1.6.37` on synthetic 1024×1024 RGBA (4.00 MiB raw) fixtures:

| Workload (4.00 MiB / 1024×1024 RGBA) | Rhenium SIMD | System C (`zlib`/`libpng`) | Compressed Size (% Raw) |
| --- | ---: | ---: | ---: |
| CRC-32 / Adler-32 | 13,608 / 10,818 MiB/s | 988 / 2,298 MiB/s | Exact `u32` |
| Zlib L1 Encode / Decode | 39.8 / 177.8 MiB/s | 34.0 / 135.0 MiB/s | 2,319,054 B (55.29%, SHA-256 exact) |
| Zlib L6 Encode / Decode | 19.5 / 173.2 MiB/s | 17.9 / 134.3 MiB/s | 2,210,332 B (52.70%, SHA-256 exact) |
| PNG Photo (synthetic) L1+Sub Encode / Decode | 79.7 / 267.3 MiB/s | 59.9 / 160.4 MiB/s | 1,166,692 B (27.82%, SHA-256 exact) |
| PNG Photo (synthetic) L6+Adap Encode / Decode | 9.9 / 294.4 MiB/s | 9.0 / 146.7 MiB/s | 945,653 B (22.55%, SHA-256 exact) |
| PNG UI Alpha (synthetic) L6+Adap Encode / Decode | 60.5 / 456.7 MiB/s | 33.9 / 200.0 MiB/s | 916,294 B (21.85%, SHA-256 exact) |

> [!NOTE]
> These comparisons use distribution-default scalar `zlib 1.2.11` and `libpng 1.6.37`; benchmarks against SIMD-optimized `zlib-ng` and `libdeflate` on real photographic corpora are planned next.

### Built-in SMT solver parity (`src/smt/`)

Rhenium ships an in-process SMT solver written in verified Rhenium so no external solver binary is required, validated differentially against Z3, Bitwuzla, and cvc5 (with LLVM providing backend code generation). On our 1,700-query differential suite across `QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, and `QF_AUFLIA` + `ForallRange`, Rhenium decided 1,690 (876 `SAT`, 814 `UNSAT` all independently checked by `SmtProofChecker`), returned fail-closed `unknown` on 10, and had **0 disagreements** against Z3, Bitwuzla, and cvc5.

## Quickstart

Compilation fails if any required obligation remains unproved; passing `--minimal-tcb` removes the prover from the trusted computing base by requiring elementary `ProofKernel` witnesses.

```bash
# Type-check and prove a module without emitting machine code
rheniumc --check hello.rhn

# Compile with LLVM -O2, DWARF debug info, OOM safety, and translation validation
rheniumc -O2 -g --no-abort-alloc --verify-translation -o hello hello.rhn

# Emit and independently verify a minimal-TCB proof certificate
rheniumc --check --minimal-tcb --emit-certificate=hello.rhcert hello.rhn
rhenium-verify-cert --minimal-tcb hello.rhcert

# Format source canonically
rhenium-fmt --in-place hello.rhn
```

## Where to Go Next

- **[Installation & Building](getting-started/installation.html)** — Install prebuilt archives or build from source with zero Python.
- **[Your First Verified Program](getting-started/first-project.html)** — Build a two-module verified ring-buffer library with `.rhi` interfaces, C headers, and certificates.
- **[Tutorials](tutorials/01-exact-types-and-contracts.html)** — Six hands-on lessons from exact integers to portable SIMD and constant-time crypto.
- **[Concepts](concepts/01-prover-and-obligations.html)** — Mathematical foundations of the prover, Farkas proof kernel, memory model, and translation validation.
- **[Builtins Reference](reference/builtins-scalar.html)** — Rhenium Builtin Catalog (`spec/builtins.def`, 140 entries: 136 published + 4 reserved).
