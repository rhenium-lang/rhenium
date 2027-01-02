---
title: Portable Verified Assembly
section: Concepts
---

# Portable Verified Assembly

Modern systems kernels—codecs, compressors, network parsers, and cryptographic primitives—sit in an uncomfortable gap between portable C (where compilers miss vector idioms and offer no memory/UB guarantees) and raw target-specific assembly (which is fast, unportable, and unverified).

Rhenium occupies the middle ground: **first-class, statically verified low-level machine primitives** that lower predictably to x86-64, AArch64, and RISC-V (RV64) instructions while remaining subject to the full bounds, overflow, `secret`, and translation-validation checks.

## Primitive Taxonomy

Every low-level machine operation in Rhenium is documented in the Rhenium Builtin Catalog (`spec/builtins.def`, 144 entries: 140 published builtins + 4 reserved slots) and implemented directly in the compiler with explicit prover obligations and per-architecture lowering (instructions marked with an extension name require that target feature; otherwise LLVM emits the portable baseline sequence):

| Domain | Representative Builtins | x86-64 Lowering | AArch64 Lowering |
| --- | --- | --- | --- |
| Unaligned endian I/O | `load_le16/32/64`, `load_be16/32/64`, `store_le*`, `store_be*` | `mov` / `bswap` (`movbe` when enabled) | `ldr` / `rev` / `str` |
| Wide & carry arithmetic | `mul_wide_u64`, `mul_wide_i64`, `addc_u64`, `subb_u64` | `mul`, `imul`, `adc`, `sbb` | `mul` + `umulh`, `adds`/`adcs` |
| Bit manipulation | `clz32/64`, `ctz32/64`, `popcnt32/64`, `rotl32/64`, `bswap*` | `bsr`/`bsf` (`lzcnt` with LZCNT, `tzcnt` with BMI1, `popcnt` with POPCNT), `rol` | `clz`/`rbit+clz`/`cnt`/`ror` |
| Carryless multiply | `clmul_u64`, `clmul_u64x2` | `pclmulqdq` (`pclmul`) | `pmull`/`pmull2` (`pmull`) |
| Portable SIMD memory | `vload`, `vstore`, `vload_bytes`, `vstore_bytes`, `vbitcast` | `movdqu` (128-bit) / `vmovdqu` (`avx2`) | `ld1` / `st1` |
| SIMD arithmetic & masks | `vadd_sat`, `vsub_sat`, `vavg`, `vavg_round`, `vmin`, `vmax`, `==`/`<`/`>=`, `vselect` | `paddusb`, `pavgb` (`vavg_round`; `vavg` truncates), `pand`/`pandn`/`por` (`vpblendvb` with `avx2`) | `uqadd`, `urhadd` (`vavg_round`), `bsl` |
| Shuffles & reductions | `vshuffle`, `vpshufb`, `vmovemask`, `vsad`, `vhsum`, `vdot_*` | `pshufb` (`ssse3`), `pmovmskb`, `psadbw`, `vpmaddubsw` (`avx2`) | `tbl`, `uabd`+`addv`, `sdot` (`dotprod`) |

## Static Bounds Obligations for Vector Memory Access

A vector load `vload_bytes(V, slice, off)` where `V` has byte width $W = \text{sizeof}(V)$ (e.g., $W = 16$ for `u8x16`, $W = 32$ for `u8x32`, $W = 64$ for `u32x16`) emits the compile-time obligation:

$$\text{off} \le \text{slice.len} \;\land\; W \le \text{slice.len} - \text{off}$$

For typed element loads `vload(V, slice, idx)` where `V` has lane count $L$ and element type `T`, the obligation is:

$$\text{idx} \le \text{slice.len} \;\land\; L \le \text{slice.len} - \text{idx}$$

Because these obligations are proved statically, LLVM lowers `vload_bytes` directly to unaligned vector loads (`movdqu` / `ld1` for 128-bit vectors; single `vmovdqu` under `target_feature("avx2")` / `avx512f`, or split 128-bit loads on generic SSE2/NEON) with zero runtime bounds guards.

## Static CPU Feature Discharge (`target_feature` + `cpu_has`)

Each function carries a finite feature set $F(f) \subseteq \Sigma_{\text{ISA}}$ declared via `target_feature("feat1", ...)`. Calling a callee $g$ (or a hardware-gated builtin such as `clmul_u64x2` or 256/512-bit AVX2/AVX-512 ops) at program point $p$ inside $f$ requires:

$$F(g) \;\subseteq\; F(f) \;\cup\; \text{DomFeatures}(p)$$

where $\text{DomFeatures}(p)$ is the set of features proved true by dominating `cpu_has("feat")` branch conditions along every control-flow path reaching $p$.

- On x86-64, `cpu_has("avx2")`, `cpu_has("avx512f")`, `cpu_has("pclmul")`, and `cpu_has("ssse3")` query cached CPUID flags via an inline helper.
- On Linux AArch64, `cpu_has("pmull")` / `cpu_has("neon")` query hardware capabilities via `getauxval(AT_HWCAP)`; on macOS arm64 (Apple Silicon M1+), `cpu_has` returns a compile-time constant feature mask for the guaranteed Apple Silicon baseline (`neon`, `aes`, `pmull`, `sha2`, `crc`, `dotprod`; no `sve`) without external runtime feature probes; on freestanding `aarch64-none-elf`, `cpu_has` advertises only features guaranteed by the compiled target baseline (and x86-only checks like `cpu_has("avx2")` fold cleanly to `false` at compile time).

## Exact Lane Semantics Without Undefined Behavior

Unlike C intrinsics where lane shuffles or out-of-range shift counts can produce unspecified or undefined behavior:

1. `vshuffle(a, b, i_0, ..., i_{L-1})` checks statically that every index satisfies $0 \le i_k < 2L$.
2. Vector shifts check statically that every shift amount lies strictly in $[0, \text{lane\_bits} - 1]$.
3. `vpshufb(table, idx)` enforces deterministic zeroing on indices with bit 7 set (`idx[k] & 0x80 != 0`), matching SSSE3 `pshufb` and masking indices safely on AArch64 NEON `tbl` so x86-64 and AArch64 produce bit-identical results on every input.

## No Rhenium Runtime Library: Object-Symbol Footprint

Rhenium has no garbage collector, unwinder, scheduler, or language support library to link. Objects emitted on Linux ELF with `rheniumc -O2 --mcpu=generic --emit-obj=...` introduce undefined external symbols (`nm -u`) **only** for the specific features a module uses (macOS Mach-O and Windows COFF emit equivalent platform C-library symbols when hosted features are used):

| Language / Library Feature Used | Linux x86-64 `nm -u` | Linux AArch64 `nm -u` | Notes |
| --- | --- | --- | --- |
| Pure arithmetic, slices, portable SIMD (`u8x16`), `secret`, `export c` | *(empty — 0 symbols)* | *(empty — 0 symbols)* | 100% freestanding native objects |
| Bulk byte copy / fill (`std.core.span`, `std.core.buf`) | `memcpy`, `memset` (`memmove`) | `memcpy`, `memset` (`memmove`) | Standard freestanding LLVM builtins (same as `-ffreestanding` C) |
| `float16` arithmetic | `__extendhfsf2`, `__truncsfhf2` | *(empty — 0 symbols)* | Compiler-rt / libgcc soft-half helpers on generic x86-64 |
| `float128` arithmetic & 128-bit division | `__addtf3`, `__multf3`, `__udivti3` | `__addtf3`, `__multf3`, `__udivti3` | Standard compiler-rt / libgcc helpers |
| Float math without generic HW instruction (`floor`, `round`, `vfma`) | `floor`, `round`, `fmaf` | *(empty for `floor`)* | `libm` calls on generic SSE2 (`frintm` is native on AArch64) |
| Runtime CPU detection (`cpu_has`) | *(empty — 0 symbols)* | `getauxval` (Linux) | Inline `cpuid`+`xgetbv` on x86-64 (hosted and freestanding); `getauxval(AT_HWCAP)` on Linux AArch64; compile-time constant mask on macOS arm64; compile-time baseline features only on freestanding AArch64 and RISC-V |
| Fallible runtime array (`T[n] buf else { ... };`, `--no-abort-alloc`) | `calloc`, `free` | `calloc`, `free` | Allocator-only; zero `abort` |
| Infallible runtime array (`T[n] buf;`, no `else`) | `calloc`, `free`, `abort` | `calloc`, `free`, `abort` | Adds `abort` on OOM (forbidden globally by `--no-abort-alloc`) |
| Predeclared hosted output (`print`, `eprint`, `write_stdout`, `write_stderr`) | `write` | `write` | Lowers to POSIX `write(2)` on Unix (equivalent Win32 CRT write on Windows) |
| Layer-2 `std.io` & `std.os` | `rhn_os_*` | `rhn_os_*` | Opt-in C11 shim (`runtime/rhenium_os.c`) |
| Linked executable (`rheniumc -O2 app.rhn -o app`) | `libc.so.6`, `libm.so.6` (`ldd`) | `libc.so.6`, `libm.so.6` (`ldd`) | Linux host CC driver links CRT, `libc`, and `-lm` (macOS/Windows link system libs); use `--emit-obj` for freestanding links |

## Freestanding Bare-Metal Cross-Compilation

Pure kernels using integer arithmetic, slices, endian/bit builtins, integer SIMD operations, and `secret` constant-time primitives (such as example kernels `read_be32`, `adler32`, `binary_search`, and the `ct_select` builtin) emit standalone relocatable ELF64 objects with **0 undefined symbols** on 64-bit bare-metal targets (`aarch64-none-elf`, `riscv64-unknown-elf`, and `x86_64-unknown-none-elf`, which emits `noredzone` on every generated function definition for interrupt-safe stacks). On `riscv64-unknown-elf`, `rheniumc` defaults to `generic-rv64` with `+m,+a,+c` (`RV64IMAC`, `lp64` soft-float ABI) when `--mcpu` and `--mattr` are omitted and applies RV64 psABI `signext` attributes to 32-bit integers so 32/64-bit integer multiply/divide kernels lower natively without compiler-rt helpers; explicit `--mcpu` and `--mattr` overrides are preserved verbatim. Target-dependent operations requiring runtime helpers—fallible `T[n] else` arrays (`calloc`/`free`), bulk copies (`memcpy`/`memset`/`memmove`), 128-bit division (`__udivti3`), soft-float arithmetic on `RV64IMAC` (`__adddf3`), and floating-point builtins without a baseline hardware instruction (`vfma` → `fmaf`, `round` → `round`, `floor` → `floor`)—emit standard freestanding compiler-rt/libgcc or libm calls; use `--explain-codegen` (`object_undefined_symbols`) or `nm -u` to verify any object's symbol footprint. `--max-stack-bytes=N` enforces a static source-level call-graph stack estimate; verify final machine-code stack usage with target toolchain tools for hard real-time budgets.

```bash
rheniumc -O2 --target=aarch64-none-elf \
  --no-abort-alloc --max-stack-bytes=256 \
  --emit-obj=kernels.o --emit-header=kernels.h --emit-certificate=kernels.rhcert \
  kernels.rhn

rheniumc -O2 --target=riscv64-unknown-elf \
  --no-abort-alloc --max-stack-bytes=256 \
  --emit-obj=kernels_rv64.o --emit-certificate=kernels_rv64.rhcert \
  kernels.rhn
```

Non-64-bit targets such as `thumbv7em-none-eabi`, `riscv32-unknown-elf`, `i686-unknown-none-elf`, `arm64_32-apple-watchos`, and `aarch64-unknown-linux-gnu_ilp32` are rejected fail-closed before proving or codegen because Rhenium's `usize`/`isize` model requires 64-bit target pointers.
