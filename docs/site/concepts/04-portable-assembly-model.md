---
title: Portable Verified Assembly
section: Concepts
---

# Portable Verified Assembly

Modern systems kernels—codecs, compressors, network parsers, and cryptographic primitives—sit in an uncomfortable gap between portable C (where compilers miss vector idioms and offer no memory/UB guarantees) and raw target-specific assembly (which is fast, unportable, and unverified).

Rhenium occupies the middle ground: **first-class, statically verified low-level machine primitives** that lower predictably to optimal x86-64 and AArch64 instructions while remaining subject to the full bounds, overflow, `secret`, and translation-validation checks.

## Primitive Taxonomy

Every low-level machine operation in Rhenium is a first-class compiler builtin specified once in `spec/builtins.def` with explicit prover obligations and per-architecture lowering:

| Domain | Representative Builtins | x86-64 Lowering | AArch64 Lowering |
| --- | --- | --- | --- |
| Unaligned endian I/O | `load_le16/32/64`, `load_be16/32/64`, `store_le*`, `store_be*` | `mov` / `movbe` / `bswap` | `ldr` / `rev` / `str` |
| Wide & carry arithmetic | `mul_wide_u64`, `mul_wide_i64`, `addc_u64`, `subb_u64` | `mul`, `imul`, `adc`, `sbb` | `mul` + `umulh`, `adds`/`adcs` |
| Bit manipulation | `clz32/64`, `ctz32/64`, `popcnt32/64`, `rotl32/64`, `bswap*` | `lzcnt`/`tzcnt`/`popcnt`/`rol` | `clz`/`rbit+clz`/`cnt`/`ror` |
| Carryless multiply | `clmul_u64`, `clmul_u64x2` | `pclmulqdq` (`pclmul`) | `pmull`/`pmull2` (`pmull`) |
| Portable SIMD memory | `vload`, `vstore`, `vload_bytes`, `vstore_bytes`, `vbitcast` | `movdqu` / `vmovdqu` | `ld1` / `st1` |
| SIMD arithmetic & masks | `vadd_sat`, `vsub_sat`, `vavg`, `vmin`, `vmax`, `==`/`<`/`>=`, `vselect` | `paddusb`, `pavgb`, `vpblendvb` | `uqadd`, `urhadd`, `bsl` |
| Shuffles & reductions | `vshuffle`, `vpshufb`, `vmovemask`, `vsad`, `vhsum`, `vdot_*` | `pshufb`, `pmovmskb`, `vpsadbw`, `vpmaddubsw` | `tbl`, `uabd`+`addv`, `sdot` |

## Static Bounds Obligations for Vector Memory Access

A vector load `vload_bytes(V, slice, off)` where `V` has byte width $W = \text{sizeof}(V)$ (e.g., $W = 16$ for `u8x16`, $W = 32$ for `u8x32`, $W = 64$ for `u32x16`) emits the compile-time obligation:

$$\text{off} \le \text{slice.len} \;\land\; W \le \text{slice.len} - \text{off}$$

For typed element loads `vload(V, slice, idx)` where `V` has lane count $L$ and element type `T`, the obligation is:

$$\text{idx} \le \text{slice.len} \;\land\; L \le \text{slice.len} - \text{idx}$$

Because these obligations are proved statically, LLVM lowers `vload_bytes` directly to a single unaligned vector load (`movdqu` / `vmovdqu` / `ld1`) with zero runtime bounds guards.

## Static CPU Feature Discharge (`target_feature` + `cpu_has`)

Each function carries a finite feature set $F(f) \subseteq \Sigma_{\text{ISA}}$ declared via `target_feature("feat1", ...)`. Calling a callee $g$ (or a hardware-gated builtin such as `clmul_u64x2` or 256/512-bit AVX2/AVX-512 ops) at program point $p$ inside $f$ requires:

$$F(g) \;\subseteq\; F(f) \;\cup\; \text{DomFeatures}(p)$$

where $\text{DomFeatures}(p)$ is the set of features proved true by dominating `cpu_has("feat")` branch conditions along every control-flow path reaching $p$.

- On x86-64, `cpu_has("avx2")`, `cpu_has("avx512f")`, `cpu_has("pclmul")`, and `cpu_has("ssse3")` query cached CPUID flags once and fold to zero-overhead loads.
- On AArch64, `cpu_has("pmull")` / `cpu_has("neon")` query hardware capabilities (and x86-only feature checks like `cpu_has("avx2")` fold cleanly to `false`, eliminating dead x86 paths at compile time while keeping the shared source portable).

## Exact Lane Semantics Without Undefined Behavior

Unlike C intrinsics where lane shuffles or out-of-range shift counts can produce unspecified or undefined behavior:

1. `vshuffle(a, b, i_0, ..., i_{L-1})` checks statically that every index satisfies $0 \le i_k < 2L$.
2. Vector shifts check statically that every shift amount lies strictly in $[0, \text{lane\_bits} - 1]$.
3. `vpshufb(table, idx)` enforces deterministic zeroing on indices with bit 7 set (`idx[k] & 0x80 != 0`), matching SSSE3 `pshufb` and masking indices safely on NEON `vtbl` so x86-64 and AArch64 produce bit-identical results on every input.
