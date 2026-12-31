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

Measured single-threaded on Intel Xeon Silver 4110 (`-mcpu=x86-64`, 64-byte aligned, pinned physical core, 15 alternating runs) against Clang 21.1.3 `-O2` sharing the exact same `libLLVM.so.21.1`. All six verified kernels emit **0 compiler-inserted bounds checks and 0 traps**. Values `< 1.000×` mean Rhenium took less time than Clang:

| Kernel | Dataset | Clang `-O2` | Rhenium `-O2` | Elapsed Rhn / Clang (< 1.000× faster) [95% CI] |
| --- | --- | ---: | ---: | ---: |
| `base64_decode` | 1 MiB encoded | 1.49 GiB/s | 1.66 GiB/s | **0.898×** `[0.884, 0.906]` |
| `utf8_validate` | 1 MiB ASCII | 2.61 GiB/s | 2.66 GiB/s | **0.983×** `[0.971, 1.002]` |
| `utf8_validate` | 1 MiB mixed | 0.44 GiB/s | 0.44 GiB/s | **0.996×** `[0.990, 0.998]` |
| `crc32_scalar` | 1 MiB random | 0.32 GiB/s | 0.32 GiB/s | **0.992×** `[0.978, 1.002]` |
| `adler32_scalar` | 1 MiB random | 1.73 GiB/s | 1.73 GiB/s | **0.993×** `[0.984, 1.002]` |
| `png_paeth_unfilter` | 1024×256 grad | 0.46 GiB/s | 0.46 GiB/s | **0.997×** `[0.994, 1.003]` |
| `binary_search` | 2K / 50K / 8M keys | 100.6 / 160.5 / 428.7 ns | 100.5 / 160.3 / 427.4 ns | **0.997×–1.000×** |

On `-mcpu=skylake-avx512`, all six kernels likewise stay within 1.2% of Clang or faster (`0.899×` to `1.012×` elapsed time).

### Scalar `zlib 1.2.11` parity (`rhenium-lang/benchmarks`)

In [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), `zlib-scalar` translates `zlib 1.2.11` to pure scalar Rhenium (2,900/2,900 offline-verified obligations, zero packed SIMD instructions verified by `objdump` disassembly audit, 12/12 SHA-256 byte-exact deflate output across four corpora):

| Operation (`zlib-scalar`, 4 MiB corpora) | Rhenium Scalar | System C `zlib 1.2.11` | Throughput Ratio (> 1.00× faster) |
| --- | ---: | ---: | ---: |
| Deflate L1 (4 corpora, SHA-256 identical) | 38.5–321.0 MiB/s | 35.0–183.9 MiB/s | 1.10×–1.75× |
| Deflate L6 (4 corpora, SHA-256 identical) | 18.7–77.0 MiB/s | 18.5–67.3 MiB/s | 1.01×–1.14× |
| Deflate L9 (4 corpora, SHA-256 identical) | 1.9–22.8 MiB/s | 1.9–21.0 MiB/s | 0.98×–1.09× |
| Inflate (12 streams, 11-bit vs. 9-bit LUT) | 172.0–890.2 MiB/s | 156.3–732.5 MiB/s | 1.08×–1.27× |
| Adler-32 (1:1 `DO16`) | 1,920.6 MiB/s | 2,462.0 MiB/s | 0.78× |

Structural differences (contiguous one-shot slice API vs. streaming `z_stream`, `u32` vs. `u16` hash tables, slice-by-8 vs. slice-by-4 CRC-32, and 11-bit vs. 9-bit inflate LUT) are documented in `rhenium-lang/benchmarks`.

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
