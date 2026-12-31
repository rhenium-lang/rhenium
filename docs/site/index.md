---
title: Rhenium Programming Language
section: Get Started
---

# Rhenium

**Prove the bounds. Drop the checks.**

Rhenium is a statically verified systems language for memory-critical C and C++ components—parsers, codecs, and cryptographic kernels. The compiler proves that every slice and array access is in bounds, no integer overflows outside `wrapping { ... }`, and every Rhenium call site satisfies your contracts. If it cannot prove a safety condition, compilation stops—showing a concrete failing input when available. What compiles links directly into C and C++ with zero compiler-inserted bounds checks and no Rhenium runtime library.

You opt out only where you say so: `wrapping { ... }` allows modular arithmetic, and `unsafe { ... }` quarantines raw pointers and foreign C calls.

<!-- rhn:hero-demo -->

## What Rhenium Looks Like

Hover over any underlined name in the code below to see its type, contracts, and documentation (or focus a code block and press Left/Right arrow keys).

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

The two `if` guards you wrote validate the untrusted length prefix. The compiler proves they are sufficient and inserts no additional bounds checks. Delete the second `if` and compilation fails with `cannot establish that this sub-slice range is in bounds` (`counterexample: n = 1, msg.len = 2`).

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

The same source handles full 16-byte vectors and the remaining tail bytes safely, with no feature flags and no padded buffers—lowering to SSE2 on x86-64 and NEON on AArch64. Change `i + 16` to `i + 15` and the compiler rejects `vload_bytes` with `counterexample: i = 0, a.len = 15, b.len = 15`. For optional runtime AVX2/AVX-512 specialization guarded by `cpu_has(...)`, see [Tutorial 4: Portable SIMD & CPU Dispatch](tutorials/04-portable-simd-dispatch.html).

### Reject secret-dependent branches at compile time

```rhenium check
module demo.tag;

/// Compare two 16-byte tags without branching on individual secret bytes.
pub bool tags_equal(const secret u8[] expected, const secret u8[] given)
requires expected.len == 16 && given.len == 16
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

Uncommenting the early-exit `if` fails compilation with `error[type]: cannot branch on 'secret' condition in 'if'`. `secret` also rejects secret-dependent indexing, division, and shift counts. This check covers source and IR operations—final machine code generation and CPU microarchitecture remain outside this model, so inspect emitted assembly for high-stakes cryptography.

## How Compilation Works

<svg viewBox="0 0 820 148" width="100%" role="img" aria-label="Rhenium compilation and verification pipeline" style="max-width:820px;display:block;margin:1.25rem 0;font-family:var(--font-mono);font-size:12px;">
  <defs>
    <marker id="rhn-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--rhn-muted)" />
    </marker>
  </defs>
  <rect x="6" y="34" width="122" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="67" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Source</text>
  <text x="67" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Lexer + Parser</text>

  <line x1="128" y1="65" x2="152" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="156" y="34" width="136" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="224" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Types &amp; Secrets</text>
  <text x="224" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Lifetime checks</text>

  <line x1="292" y1="65" x2="316" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="320" y="18" width="212" height="94" rx="4" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)" stroke-width="1.5"/>
  <text x="426" y="42" text-anchor="middle" fill="var(--rhn-ink)" font-weight="700">Static Prover</text>
  <text x="426" y="62" text-anchor="middle" fill="var(--rhn-muted)" font-size="10.5">Fast range analysis</text>
  <text x="426" y="80" text-anchor="middle" fill="var(--rhn-muted)" font-size="10.5">Built-in solver for harder proofs</text>
  <text x="426" y="99" text-anchor="middle" fill="var(--rhn-accent-ink)" font-size="10.5">→ Optional proof certificate</text>

  <line x1="532" y1="65" x2="556" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="560" y="34" width="124" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="622" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">LLVM -O2</text>
  <text x="622" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">+ Translation Val</text>

  <line x1="684" y1="65" x2="706" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="710" y="34" width="104" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="762" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Native Object</text>
  <text x="762" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">C/C++ ABI</text>
</svg>

## No Rhenium runtime library

Compile verified modules to ordinary native objects and link them into existing C or C++ builds—with no garbage collector, unwinder, or language startup code. Pure slice, SIMD, and arithmetic examples compile with zero undefined symbols:

```bash
rheniumc -O2 --emit-obj=sad.o sad.rhn && nm -u sad.o
```

Dynamic allocation, hosted I/O, OS access, and specific float/wide-int operations are opt-in and carry a [documented object-symbol footprint](concepts/04-portable-assembly-model.html#no-rhenium-runtime-library-object-symbol-footprint).

## Quickstart

Building from source requires Linux (x86-64 or AArch64), GNU Make, a C++17/C11 compiler, and LLVM 19–22 development files—no external SMT solver and no Python. After `make -j"$(nproc)"`, check a bundled example, build it, and verify its proof offline with the separate checker:

```bash
# Type-check and prove an included example without emitting machine code
./build/bin/rheniumc --check examples/base64_codec.rhn

# Compile with -O2, DWARF debug info, OOM safety, and translation validation
./build/bin/rheniumc -O2 -g --no-abort-alloc --verify-translation \
  -o /tmp/rhenium-base64 examples/base64_codec.rhn && /tmp/rhenium-base64

# Export and independently verify a minimal-TCB proof certificate
./build/bin/rheniumc --check --minimal-tcb --emit-certificate=/tmp/gcd.rhcert examples/gcd.rhn
./build/bin/rhenium-verify-cert --minimal-tcb /tmp/gcd.rhcert

# Format source canonically
./build/bin/rhenium-fmt --in-place examples/gcd.rhn
```

Compilation fails if any required obligation remains unproved; passing `--minimal-tcb` removes the prover from the trusted computing base by requiring elementary witnesses checked by the standalone proof kernel.

## Where to Go Next

- **[Installation & Building](getting-started/installation.html)** — Install a prebuilt release or build from source.
- **[Your First Verified Program](getting-started/first-project.html)** — Build a verified ring buffer and call it from C.
- **[Tutorials](tutorials/01-exact-types-and-contracts.html)** — Six hands-on lessons from exact integers to portable SIMD and constant-time crypto.
- **[Concepts](concepts/01-prover-and-obligations.html)** — How the prover works, what it guarantees, and what you still have to trust.
- **[Builtins Reference](reference/builtins-scalar.html)** — Every built-in function, with its contract and lowering notes.

## Performance

How much does compile-time verification cost at runtime? Against Clang `-O2` on the same LLVM version, on the headline datasets one of our six matched kernels runs in **10.8% less time** (`base64_decode`, driven by verified `add nuw` induction) and the other five land within **0.3%** (point estimates); mixed UTF-8 is **1.4% faster** (`0.986×`). On selected refinement-type and cross-module kernels, proved value ranges cut elapsed time by **10–48%** against straightforward C—though tuned C can usually match those gains. On a larger scalar `zlib` port, Rhenium matches C on Adler-32 (`0.99×`), trails by **3–15%** on deeper deflate levels, and takes **2.14×** as long on CRC-32 because `zlib` uses a faster algorithm.

All benchmark code, raw runs, and caveats live in two companion repositories: **1:1 scalar C parity** ([rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks)) and **SIMD verified libraries** ([rhenium-lang/libs](https://github.com/rhenium-lang/libs)).

### Matched kernels vs. Clang `-O2`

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

Tuned for Skylake-AVX512, all six kernels stay faster than Clang or within 0.8% of it (`0.897×–1.008×`; timing identical Clang code against itself measured `0.989×–1.006×` across all 20 datasets). Throughput columns are rounded to two decimal places; elapsed-time ratios and 95% CIs are computed from full-precision block medians (so a 1.4% gain on mixed UTF-8 rounds to `0.73 GiB/s` in both columns).

### Where Compile-Time Proofs Help Against Straightforward C

**Compile-time proofs can give the optimizer facts that ordinary C doesn't.**

Using the same LLVM 21.1.3 `-O2` backend (`libLLVM.so.21.1`), Rhenium lowers statically verified refinement types, proved non-wrapping `u32` arithmetic, and cross-module `.rhi` contracts to `!range`, `udiv exact`, `nuw`, and omitted callee checks. On selected refinement and cross-module kernels in the reproducible `beyond-c/` suite at [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), this cuts runtime by approximately **10–48%** against straightforward `restrict`-annotated C11. Other kernels are at parity, one shows an observed SSE2 slowdown (`avg12_u16`), and tuned C or strict C++ enums match most of these results. Measured on one Intel Xeon Silver 4110 (each run pinned to one logical CPU) across three x86 target levels (`x86-64`, `x86-64-v3`, `skylake-avx512` at matched YMM width).

![Compile-time proofs can give the optimizer facts that ordinary C doesn't](assets/og/og-beyond-c.png)

**Evidence (elapsed time relative to Clang 21.1.3 `-O2`; lower is faster):**

- **Bounded division** (`u16 where 0..=4095`, `a / 7`): **0.519–0.554×** (uniform), or **0.581–0.592×** with four hot buckets. `__builtin_assume` did not recover the bounded-division optimization (`0.988–1.012×`). Both a full-range UB-free multiply-shift (`((uint64_t)a * 74899u) >> 19`, `0.518–0.553×` / `0.578–0.595×`) and C++20 unfixed enums over genuine enum arrays under `-fstrict-enums -fshort-enums` (`0.513–0.551×` / `0.578–0.597×`) match Rhenium.
- **Narrowed SIMD multiply** (10-bit × 5-bit, `hdr10_gain`): **0.737–0.775×** (`0.737×` SSE2 / `0.775×` AVX2 / `0.759×` Skylake-AVX512). UB-free 16-bit truncating C matches on all three targets (`0.735–0.769×`); UB-free C with explicit `&` masks matches on AVX2 (`0.774×`) and Skylake-AVX512 (`0.761×`), and trails on SSE2 (`0.788×`).
- **Exact division** (`u32 where self % 12 == 0`, `off / 12`): **0.880×** on AVX2, **0.903×** on Skylake-AVX512, parity (`0.998×`) on SSE2. `__builtin_assume(off % 12 == 0)` did not help Clang (`0.995–1.002×`). The unchecked hand-written inverse matches on AVX2 and Skylake-AVX512 (`0.881–0.901×`), with parity on SSE2 (`0.999×`).
- **Separate-module 8×8 blocks (`-fno-lto`):** **0.711–0.762×** against defensive separate-TU C that rechecks its arguments on every call (`0.737–0.802×` against unrolled defensive C, which itself runs at `0.951–0.964×`). Unchecked separate-TU C is faster (`0.606–0.641×`; Rhenium is 11–24% slower, and its callee receives nine machine arguments versus six for unchecked C), as are `static inline` headers (`0.504–0.632×`) and whole-program LTO (`0.479–0.631×`).
- **`u32` indexing (`nuw`):** `down4_u32` **0.436× / 0.964× / 0.920×** and `rgb24_gray` **0.509× / 0.135× / 0.135×** (SSE2 / AVX2 / Skylake-AVX512) against C with `uint32_t` indices. C rewritten with `size_t` or pixel-count loops matches or comes within about 6% (`0.462× / 0.964× / 0.920×` and `0.138× / 0.135×`), except `rgb24_gray` on SSE2 (`0.635×`).

**Caveats:**

1. **C/C++ can usually match this.** Options include `&` masks, exact reciprocal constants, `size_t` loops, header inlining, or LTO; C++20 enums without a fixed underlying type under `-fstrict-enums -fshort-enums` give Clang the same `!range` fact for bounds of the form $2^n - 1$. Some options are fully safe; others rely on unchecked UB assumptions. Rhenium's advantage is deriving the fact from a checked type.
2. **Validation isn't free, and isn't in the timed refinement kernels.** Rhenium callers are checked at compile time; generated C headers describe the benchmark refinement predicates, and foreign callers across `export c` must satisfy all Rhenium preconditions (violating them is UB). With our scalar early-exit validator, scanning valid raw inputs costs `0.70–0.74 ns/row` on SSE2/AVX2 for `weekly_hist` (~1.0–1.3 passes to break even across all three targets), `0.84–0.87 ns/px` on `hdr10_gain` (~9–11 passes), `0.83–0.85 ns/elem` on `norm24_f32` (~5.5–21 passes on SSE2/AVX2), and `1.25–1.32 ns/vert` on `vertex_div12` (~39–54 `/12` passes on AVX2/Skylake-AVX512). These estimates measure a separate validation scan over valid inputs and exclude conversion or copying into refined storage; validation effectively never pays back where there is little or no speedup (`norm24_f32` on Skylake-AVX512, `vertex_div12` on SSE2).
3. **Results vary by target and measurement noise.** `norm24_f32` runs in `0.615×` (SSE2) / `0.844×` (AVX2) and `0.998×` (AVX-512F). `avg12_u16` shows an observed SSE2 slowdown (`1.016–1.056×` across runs due to `pavgw` pattern matching) and is at parity on AVX2/Skylake-AVX512. Timing identical Clang code against itself had median `1.001×` (`0.998–1.029×` across 27 suite×target pairs), so treat differences of ~3% as noise. AArch64 was inspected as disassembly only, not timed. All ten benchmark modules pass `--verify-translation` via the structural-safety layer (not formal SMT memory refinement), and `make check-san` sanitizes the C harness/kernels only.
4. **Larger scalar code is mixed.** See the `zlib-scalar` Clang 21 parity table below.

### Scalar `zlib` parity (`rhenium-lang/benchmarks`)

In [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), `zlib-scalar` translates scalar `zlib` deflate/inflate and checksums to pure scalar Rhenium (every proof re-checked offline, zero packed SIMD instructions verified by `objdump` disassembly audit, 12/12 SHA-256 byte-exact deflate streams across four corpora). Measured against `zlib 1.3.1.2-audit` (the pinned upstream snapshot tracked in `rhenium-lang/benchmarks`) compiled with the identical Clang 21.1.3 `-O2 -march=x86-64` backend (pinned logical CPU 11):

| Operation (`zlib-scalar`, 4 MiB corpora) | Runtime Ratio (< 1.00× faster) | Throughput Ratio (> 1.00× faster) | Notes |
| --- | ---: | ---: | --- |
| Adler-32 (same 16-byte unrolled loop as zlib) | **0.99×** (`2.23` vs. `2.26 ms`) | **1.01×** (`1,790.7` vs. `1,770.7 MiB/s`) | Parity on identical Clang 21 `-O2 -march=x86-64` |
| Deflate L1 (4 corpora, SHA-256 identical) | **0.93×–1.02×** | **0.98×–1.08×** | Parity to slight edge on fast match-finding |
| Deflate L6 (4 corpora, SHA-256 identical) | **1.03×–1.11×** | **0.90×–0.97×** | 3–11% slower on deeper hash-chain search |
| Deflate L9 (4 corpora, SHA-256 identical) | **1.03×–1.15×** | **0.87×–0.97×** | 3–15% slower on longest-match loops |
| Inflate L1/L6/L9 (4 corpora, 12 streams) | **0.74×–0.96×** | **1.04×–1.35×** | Algorithmic: 11-bit vs. 9-bit primary Huffman table (not a compiler-proof win) |
| CRC-32 (4 MiB) | **2.14×** (`2.91` vs. `1.36 ms`) | **0.47×** (`1,374.4` vs. `2,936.9 MiB/s`) | Algorithmic: `zlib 1.3.1.2-audit` uses 5-way braided CRC-32 vs. Rhenium's slice-by-8 |

Structural differences (contiguous one-shot slice API vs. streaming `z_stream`, `u32` vs. `u16` hash tables, slice-by-8 vs. 5-way braided CRC-32, and 11-bit vs. 9-bit inflate table) are documented in `rhenium-lang/benchmarks`.

### Rhenium SIMD vs. scalar system `zlib` and `libpng` (not like-for-like)

In [rhenium-lang/libs](https://github.com/rhenium-lang/libs), the verified SIMD `zlib` + `png` modules (every proof re-checked offline, zero `unsafe`, `--no-abort-alloc`, `--verify-translation`, runtime AVX2 + CLMUL dispatch) are measured on Xeon Silver 4110 against distribution-default scalar `zlib 1.2.11` and `libpng 1.6.37` on synthetic 1024×1024 RGBA (4.00 MiB raw) fixtures:

| Workload (4.00 MiB / 1024×1024 RGBA) | Rhenium SIMD | System scalar C (`zlib`/`libpng`) | Compressed Size (% Raw) |
| --- | ---: | ---: | ---: |
| CRC-32 / Adler-32 | 13,608 / 10,818 MiB/s | 988 / 2,298 MiB/s | Exact `u32` |
| Zlib L1 Encode / Decode | 39.8 / 177.8 MiB/s | 34.0 / 135.0 MiB/s | 2,319,054 B (55.29%, SHA-256 exact) |
| Zlib L6 Encode / Decode | 19.5 / 173.2 MiB/s | 17.9 / 134.3 MiB/s | 2,210,332 B (52.70%, SHA-256 exact) |
| PNG Photo (synthetic) L1+Sub Encode / Decode | 79.7 / 267.3 MiB/s | 59.9 / 160.4 MiB/s | 1,166,692 B (27.82%, SHA-256 exact) |
| PNG Photo (synthetic) L6+Adap Encode / Decode | 9.9 / 294.4 MiB/s | 9.0 / 146.7 MiB/s | 945,653 B (22.55%, SHA-256 exact) |
| PNG UI Alpha (synthetic) L6+Adap Encode / Decode | 60.5 / 456.7 MiB/s | 33.9 / 200.0 MiB/s | 916,294 B (21.85%, SHA-256 exact) |

> [!NOTE]
> These comparisons pair Rhenium's SIMD modules against distribution-default scalar `zlib 1.2.11` and `libpng 1.6.37`; like-for-like benchmarks against SIMD-optimized `zlib-ng` and `libdeflate` on real photographic corpora are planned next.

### Built-in SMT solver

You don't need to install an external solver; Rhenium includes its own verified in-process solver (`src/smt/`). Across 1,700 differential test queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, and `QF_AUFLIA` + `ForallRange`), it never disagreed with Z3, Bitwuzla, or cvc5, deciding 1,690 (876 `SAT`, 814 `UNSAT` independently checked) and returning fail-closed `unknown` on 10—where `unknown` is treated as a failed proof.
