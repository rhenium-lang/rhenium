# Paired C11 vs. Rhenium Microkernel Benchmarks

Clean-room (`Apache-2.0 OR MIT`) paired microkernel benchmark suite measuring
Rhenium's runtime overhead relative to C11 when compiling equivalent scalar
algorithms through the same LLVM 21.1.3 backend.

**Scope:** These six kernels cover integer, byte-processing, lookup-table, and
control-flow-heavy workloads. They do not measure explicit SIMD throughput,
floating-point workloads, dynamic allocation, or complex data structures.

## Kernels

| Kernel | Specification | C11 LOC | Rhenium LOC (proof lines) | Certificate (`rhenium-verify-cert --minimal-tcb`) | `--minimal-tcb` check |
| --- | --- | ---: | ---: | --- | --- |
| [`crc32_scalar`](rhenium/crc32_scalar.rhn) | IEEE 802.3 1-byte LUT CRC-32 (`0xEDB88320`) | 56 | 45 (2) | VERIFIED (11 obligations, 0 domain steps) | PASS |
| [`adler32_scalar`](rhenium/adler32_scalar.rhn) | RFC 1950 §8 chunked 5552-byte Adler-32 | 40 | 38 (6) | VERIFIED (23 obligations, 0 domain steps) | PASS |
| [`png_paeth_unfilter`](rhenium/png_paeth_unfilter.rhn) | RFC 2083 §6.6 RGBA8 (`bpp=4`) Paeth scanline unfilter | 53 | 48 (4) | VERIFIED (35 obligations, 0 domain steps) | PASS |
| [`base64_decode`](rhenium/base64_decode.rhn) | RFC 4648 strict canonical Base64 decoder | 114 | 91 (6) | VERIFIED (97 obligations, 0 domain steps) | PASS |
| [`utf8_validate`](rhenium/utf8_validate.rhn) | RFC 3629 §4 strict UTF-8 byte validator | 71 | 69 (0) | VERIFIED (57 obligations, 0 domain steps) | PASS |
| [`binary_search`](rhenium/binary_search.rhn) | Half-open lower bound over sorted `u64[]` | 26 | 22 (4) | VERIFIED (12 obligations, 0 domain steps) | PASS |

Every Rhenium kernel compiles with `--no-abort-alloc`, passes
`rheniumc --check --no-abort-alloc --minimal-tcb` (6/6 kernels, 235/235
elementary obligations, 0 `DomainStep`, 0 `ConstantEval`), emits a `.rhcert` v5
proof certificate checked offline by `rhenium-verify-cert`, and emits zero
compiler-inserted bounds checks, traps, or abort calls in LLVM IR and x86-64
disassembly.

**API note on `base64_decode`:** Both C and Rhenium decoders require caller
destination capacity of at least `3 * (n / 4)` bytes (worst-case decoded size
for `n` encoded bytes, so e.g. `"TQ=="` requires capacity `>= 3` even though it
writes 1 byte). This policy is symmetric across both implementations.

## Quick start

```bash
# Run correctness gate, independent certificate checks, and LLVM IR / disassembly audit
make check

# Also run ASan + UBSan over the C kernels and benchmark harness
make check-san

# Run the full benchmark suite (portable x86-64 default)
make run

# Run tuned for Skylake-SP or host native CPU (pin to a physical core on Linux)
make run CPU=skylake-avx512
taskset -c 2 build/skylake-avx512/bench_kernels --csv=build/skylake-avx512/samples.csv
```

If `rheniumc`, `rhenium-verify-cert`, or `libLLVM-21.so` live outside `PATH` or
the default linker search path, pass them explicitly (run `make clean` whenever
switching compilers, flags, or `LLVM_LIB`):

```bash
make run RHEN=/path/to/rheniumc VERIFY=/path/to/rhenium-verify-cert LLVM_LIB=/usr/lib64/llvm21/lib64/libLLVM-21.so
```

## Methodology

- **Identical LLVM backend:** `rheniumc` and `/usr/bin/clang` (21.1.3) both load
  the exact same `/usr/lib64/libLLVM.so.21.1` binary, enforced by SHA-256 in
  `audit_codegen.py` (`46288054487b4a620e802c9397fe37670d9719bae3c01f1192e559be2c3cc85e`).
  GCC 11.5.0 `-O2` is included as an independent third compiler (note that GCC
  11.5 disables `-ftree-vectorize` at `-O2` by default; GCC changed this in GCC
  12).
- **Flag, ABI, and relocation parity:** Both Clang and Rhenium compile with `-O2`
  and matching target triple and `-march`/`--mcpu` flags (no asymmetric
  `-fno-vectorize`). Every Rhenium `noalias` slice maps to a C `restrict`
  pointer + `size_t` pair in the C function definition, checked via LLVM IR
  `noalias` counts. C builds use `-fPIC` to match `rheniumc`'s PIC relocation
  model (`R_X86_64_PC32`). Qualification: `rheniumc -O2` uses LLVM's
  `default<O2>` pass pipeline with `LLVMCodeGenLevelAggressive` for target
  codegen whereas Clang `-O2` uses `CodeGenOptLevel::Default`; independently
  regenerating machine code from all 24 IR files at both codegen levels yielded
  byte-identical `.text`.
- **Build isolation & alignment control:** Each kernel compiles to an independent
  `.o` with `-fno-lto`. Every kernel object (Rhenium, Clang, Clang A/A, and GCC)
  gets identical 64-byte `.text` section alignment (`objcopy --set-section-alignment .text=64`),
  verified on all 24 linked symbols by `audit_codegen.py`. This eliminates
  link-order fetch-line/JCC alignment bias on Intel Skylake-SP.
- **Pre-timing verification:** `bench_kernels` checks bit-exact parity against
  independent reference oracles (bitwise CRC-32, byte-by-byte Adler-32,
  reference Paeth filter/unfilter, reference Base64 encoder, codepoint-level
  UTF-8 decoder, and per-query lower-bound oracle) across 28 selected edge
  lengths spanning `0` through `11,105`, unaligned pointers, freshly filled
  destination buffers, guard canaries, and malformed inputs before starting any
  timer.
- **Timing & statistics:** Uses `clock_gettime(CLOCK_MONOTONIC_RAW, ...)`,
  64-byte aligned buffers (`posix_memalign`), deterministic SplitMix64 seed
  `0x5248454E49554D31`, >=200 ms warmup per implementation, auto-calibrated
  common iteration counts targeting >=15 ms per block for the faster of Clang and
  Rhenium, and 36 balanced blocks (6 randomized sets of all 6 permutations of
  `{Clang, Rhenium, GCC}`) followed by 36 balanced AB/BA blocks of an identical
  **Clang A/A control** (`c_aa_*`, verified byte-identical `.text` to
  `c_clang_*`). Both primary and A/A raw timings and execution orders are
  recorded in `samples.csv` (720 timed rows per run). Confidence intervals use
  2,000-resample paired block-bootstrapping (resampling whole 6-block
  permutation sets for `T_Rhenium / T_Clang` and 2-block AB/BA pairs for A/A;
  `< 1.000x` means Rhenium is faster, `> 1.000x` means slower).

## Environment (reference measurements below)

- **CPU:** Intel Xeon Silver 4110 @ 2.10 GHz (Skylake-SP, 32 KiB L1D / 1 MiB L2 per core, 11 MiB L3 per socket), pinned to logical CPU 11 (`taskset -c 11`), `performance` governor, turbo enabled.
- **OS / Kernel:** Linux 6.18.1-1.el9.elrepo.x86_64 (`x86_64-redhat-linux-gnu`).
- **Compilers:** `rheniumc 0.1.0` + `clang 21.1.3` (shared `/usr/lib64/libLLVM.so.21.1`, SHA-256 `46288054487b4a62...`), `gcc 11.5.0`.

## Codegen & Zero-Trap Audit (`CPU=skylake-avx512`)

| Kernel | `noalias` (Rhn / Clg) | Rhenium `B / ins / jcc / cmov` | Clang `B / ins / jcc / cmov` | Vector regs (Rhn / Clg) | Traps / Aborts / Undef |
| --- | :---: | :---: | :---: | :---: | ---: |
| `crc32_scalar` | 1 / 1 | `190 / 55 / 5 / 0` | `190 / 55 / 5 / 0` | none / none | 0 |
| `adler32_scalar` | 1 / 1 | `284 / 77 / 6 / 1` | `300 / 80 / 7 / 1` | none / none | 0 |
| `png_paeth_unfilter` | 3 / 3 | `352 / 93 / 9 / 5` | `352 / 96 / 8 / 5` | `xmm` / `xmm` | 0 |
| `base64_decode` | 2 / 2 | `430 / 114 / 14 / 0` | `416 / 118 / 15 / 0` | none / none | 0 |
| `utf8_validate` | 1 / 1 | `349 / 101 / 28 / 0` | `371 / 105 / 30 / 0` | none / none | 0 |
| `binary_search` | 1 / 1 | `55 / 19 / 4 / 0` | `55 / 19 / 4 / 0` | none / none | 0 |

On `CPU=x86-64`, `crc32_scalar` is `127 B / 38 ins / 4 jcc / 0 cmov` for both
compilers, `adler32_scalar` is `236 B / 66 ins / 6 jcc` (Rhenium, 4x unrolled)
vs. `252 B / 68 ins / 7 jcc` (Clang, 4x unrolled), `png_paeth_unfilter` is
`512 B` each (`xmm`), `utf8_validate` is `349 B / 101 ins` (Rhenium) vs.
`371 B / 105 ins` (Clang), and `binary_search` is `55 B / 19 ins / 4 jcc / 0 cmov`
for both compilers. All six kernels emit 0 traps, 0 aborts, and 0 external calls.

## Measured Results

### Portable x86-64 (`CPU=x86-64`, `-march=x86-64` / `--mcpu=x86-64`)

| Kernel | Dataset | Clang -O2 | Rhenium -O2 | Rhenium / Clang [95% CI] | Clang A/A [95% CI] |
| --- | --- | ---: | ---: | :---: | :---: |
| `crc32_scalar` | 1 MiB random | 0.33 GiB/s | 0.34 GiB/s | `1.000x` `[0.980, 1.011]` (`-0.0%`) | `1.003x` `[0.987, 1.011]` |
| `adler32_scalar` | 1 MiB random | 1.83 GiB/s | 1.84 GiB/s | `1.000x` `[0.993, 1.014]` (`+0.0%`) | `1.000x` `[0.991, 1.017]` |
| `png_paeth_unfilter` | 1024x256 grad | 0.47 GiB/s | 0.47 GiB/s | `1.003x` `[0.996, 1.010]` (`+0.3%`) | `1.006x` `[1.000, 1.010]` |
| `png_paeth_unfilter` | 1024x256 rand | 0.47 GiB/s | 0.47 GiB/s | `1.001x` `[0.991, 1.007]` (`+0.1%`) | `1.002x` `[0.989, 1.014]` |
| `base64_decode` | 1 MiB encoded | 1.47 GiB/s | 1.64 GiB/s | `0.892x` `[0.887, 0.894]` (`-10.8%`) | `0.989x` `[0.983, 0.994]` |
| `utf8_validate` | 1 MiB ASCII | 2.70 GiB/s | 2.68 GiB/s | `1.002x` `[0.998, 1.005]` (`+0.2%`) | `0.997x` `[0.985, 1.014]` |
| `utf8_validate` | 1 MiB mixed | 0.73 GiB/s | 0.73 GiB/s | `0.986x` `[0.984, 0.999]` (`-1.4%`) | `1.005x` `[0.984, 1.012]` |
| `binary_search` | 2K keys (L1) | 67.55 ns | 67.64 ns | `1.003x` `[0.992, 1.014]` (`+0.3%`) | `1.005x` `[0.988, 1.011]` |
| `binary_search` | 50K keys (L2) | 106.66 ns | 106.25 ns | `0.998x` `[0.982, 1.020]` (`-0.2%`) | `1.004x` `[0.996, 1.011]` |
| `binary_search` | 8M keys (>LLC) | 343.01 ns | 343.03 ns | `0.999x` `[0.994, 1.002]` (`-0.1%`) | `1.002x` `[0.999, 1.005]` |

### Skylake-SP (`CPU=skylake-avx512`, `-march=skylake-avx512` / `--mcpu=skylake-avx512`)

| Kernel | Dataset | Clang -O2 | Rhenium -O2 | Rhenium / Clang [95% CI] | Clang A/A [95% CI] |
| --- | --- | ---: | ---: | :---: | :---: |
| `crc32_scalar` | 1 MiB random | 0.34 GiB/s | 0.34 GiB/s | `0.996x` `[0.994, 0.998]` (`-0.4%`) | `0.993x` `[0.986, 1.000]` |
| `adler32_scalar` | 1 MiB random | 1.87 GiB/s | 1.86 GiB/s | `1.008x` `[1.003, 1.011]` (`+0.8%`) | `0.998x` `[0.989, 1.004]` |
| `png_paeth_unfilter` | 1024x256 grad | 0.61 GiB/s | 0.60 GiB/s | `1.000x` `[0.997, 1.005]` (`+0.0%`) | `1.002x` `[0.991, 1.010]` |
| `png_paeth_unfilter` | 1024x256 rand | 0.60 GiB/s | 0.61 GiB/s | `0.995x` `[0.988, 1.006]` (`-0.5%`) | `1.001x` `[0.995, 1.006]` |
| `base64_decode` | 1 MiB encoded | 1.50 GiB/s | 1.67 GiB/s | `0.897x` `[0.887, 0.905]` (`-10.3%`) | `0.998x` `[0.983, 1.004]` |
| `utf8_validate` | 1 MiB ASCII | 2.73 GiB/s | 2.72 GiB/s | `1.001x` `[0.999, 1.008]` (`+0.1%`) | `1.001x` `[0.995, 1.005]` |
| `utf8_validate` | 1 MiB mixed | 0.74 GiB/s | 0.75 GiB/s | `0.993x` `[0.981, 0.996]` (`-0.7%`) | `1.005x` `[1.001, 1.010]` |
| `binary_search` | 2K keys (L1) | 66.66 ns | 66.84 ns | `1.001x` `[0.994, 1.008]` (`+0.1%`) | `0.997x` `[0.989, 1.004]` |
| `binary_search` | 50K keys (L2) | 104.65 ns | 104.22 ns | `0.997x` `[0.994, 1.007]` (`-0.3%`) | `0.999x` `[0.994, 1.006]` |
| `binary_search` | 8M keys (>LLC) | 340.96 ns | 342.64 ns | `1.005x` `[1.002, 1.010]` (`+0.5%`) | `0.999x` `[0.994, 1.000]` |

All 20 Clang A/A controls measured within `0.989x–1.006x` (~1.1% noise floor);
sub-2% differences between implementations should be treated as within
measurement/layout noise unless reproduced across multiple independent runs.

## Disassembly Analysis of Measured Results

Zero compiler-inserted bounds checks appear in any of the six Rhenium kernels:

1. **Full parity with Clang (`crc32_scalar`, `adler32_scalar`, `png_paeth_unfilter`, `utf8_validate`, `binary_search`):**
   - `crc32_scalar` and `binary_search` emit identical byte and instruction
     counts under both Rhenium and Clang (`127 B / 38 ins` and `55 B / 19 ins`
     on `x86-64`; `190 B / 55 ins` and `55 B / 19 ins` on `skylake-avx512`).
   - `adler32_scalar` lowers unit-stride counted ascending loops in guarded
     rotated form, matching Clang's 4x (`x86-64`) and 8x (`skylake-avx512`,
     byte-identical 104-byte inner loop) runtime unrolling with 16 fewer
     outer-loop bytes (`236 B` vs. `252 B` on `x86-64`; `284 B` vs. `300 B` on
     `skylake-avx512`).
   - `png_paeth_unfilter` auto-vectorizes the 4-byte pixel recurrence with XMM
     under both Rhenium and Clang, matching Clang within 0.5% (and running
     ~3.1–5.5x faster than GCC 11.5 `-O2`, which does not vectorize this loop).
   - `utf8_validate` unsinks constant-step loop induction updates after
     `default<O2>`, producing a 16-byte-aligned 5-instruction `incq` ASCII fast
     path (`349 B / 101 ins` vs. Clang's `371 B / 105 ins`) and matching or
     slightly beating Clang on both ASCII and mixed workloads (`0.986x`–`1.002x`).
2. **Rhenium faster on `base64_decode` (`-10.3%` to `-10.8%`, formulation-sensitive):**
   - Because Rhenium proves `sp + 4` cannot overflow (`add nuw`), LLVM folds the
     loop condition `sp + 4 <= limit` into a 3-instruction latch with a
     macro-fusion-eligible `cmpq`/`jb` pair (`addq $4, %r8; cmpq %rsi, %r8; jb`).
     Under C11 unsigned wrapping semantics, Clang emits a 5-instruction latch
     (`leaq 4(%r8), %rbx; addq $8, %r8; cmpq %rsi, %r8; movq %rbx, %r8; jbe`).
   - **Fairness disclosure:** This advantage is specific to the `sp + 4 <= limit`
     guard (chosen because it discharges Rhenium's `--minimal-tcb` proof).
     Rewriting both C and Rhenium to the equivalent guard `sp < limit` collapses
     both compilers to parity (~0.635 ns/encoded byte on Skylake).
