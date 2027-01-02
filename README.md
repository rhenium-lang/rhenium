# Rhenium

**Prove the bounds. Drop the checks.**

[rhenium-lang.org](https://rhenium-lang.org) · [Playground](https://rhenium-lang.org/playground/) · [Docs](https://rhenium-lang.org/docs/) · [Benchmarks](https://github.com/rhenium-lang/benchmarks) · [Libraries](https://github.com/rhenium-lang/libs) · [60s Launch Film](https://rhenium-lang.org/assets/media/rhenium-launch-60s.mp4) · [Releases](https://github.com/rhenium-lang/rhenium/releases) · [llms.txt](https://rhenium-lang.org/llms.txt)

Write your parsers, codecs, and crypto in Rhenium. If the compiler can't prove every index is in bounds, every contract holds, and no integer overflows, the code doesn't compile—printing a concrete counterexample when available. Links straight into C and C++ with **zero runtime bounds checks** and **no runtime library**, plus offline-verifiable proof certificates.

`v0.1 · pre-stable · Linux, macOS Apple Silicon & Windows x86-64 · sequential & portable SIMD (structured concurrency and GPU targets planned post-v0.1).`

## Parse a framed record, compare its tag

Untrusted wire bytes in. A length prefix to validate, a 16-byte tag to compare without branching on secret bytes. The two `if` checks on `msg.len` are the only length guards in the program, and the compiler proves they are enough.

```rhenium
module demo.open_record;

pub enum OpenError: u8 {
    truncated = 1,
    bad_tag = 2,
}

must_use pub union Opened {
    const u8[] body;
    OpenError err;
}

/// Parse `[u16 length][body][16-byte tag]` and compare the tag against
/// `expected_tag`, which the caller has computed over the authenticated bytes.
pub Opened open_record(const u8[] msg, const secret u8[] expected_tag)
requires expected_tag.len == 16
{
    if (msg.len < 18) {
        return .err(.truncated);
    }
    const usize n = usize(load_be16(msg, 0));
    if (n > msg.len - 18) {
        return .err(.truncated);
    }
    const secret u8x16 want = vload_bytes(u8x16, expected_tag, 0);
    const secret mask16 diff = vload_bytes(u8x16, msg, 2 + n) != want;
    if (declassify(vany(diff))) {
        return .err(.bad_tag);
    }
    return .body(msg[2..2 + n]);
}
```

`rheniumc -O2 --emit-obj` turns `open_record` into **83 bytes** of x86-64 machine code with **0** undefined symbols (`nm -u` prints nothing).

Break one line and the build stops:

| One-line mutation | Compile-time rejection |
| --- | --- |
| Change `msg.len < 18` to `msg.len < 2` | ``error[proof]: cannot establish that `-` does not overflow`` (`msg.len = 2`) |
| Change `msg.len - 18` to `msg.len - 2` | `vload_bytes(u8x16, msg, 2 + n)`: `error[proof]: cannot establish that this sub-slice range is in bounds` (`n = 1, msg.len = 18`) |
| Remove `declassify(...)` | ``error[type]: cannot branch on `secret` condition in `if` `` |

## Six libraries. 16,183 proofs. Zero runtime.

[rhenium-lang/libs](https://github.com/rhenium-lang/libs) is six libraries in 14 modules, written in Rhenium: **16,183 proofs verified offline**, `0 unsafe`, `0 traps`, `0 prover-trusted steps`. Five of them race the C and C++ that people ship. The table lists the wins and the losses.

| Library | Proofs | Rhenium leads | Rival leads |
| --- | ---: | --- | --- |
| `decimal.f64` | 905 | **2.06×** `fast_float` on `long_40_80d` (`82.20` vs `169.24 ns/float`) · 1.16× `sci_mixed` · 1.12× `mesh_6dec` · 7.93× `glibc strtod` on `canada_coords` | 0.97× vs `fast_float` on `canada_coords` stream (`24.72` vs `23.93 ns/float`); tight loop is 1.01× vs `fast_float` stream |
| `json.pull` | 850 | **1.15×** `simdjson_raw` on `canada.json` (`488.9 MiB/s`) · **1.33×** `simdjson_unescaped` on `gsoc-2018.json` (`2,924.5 MiB/s`) | 0.83× vs `simdjson_raw` on `gsoc-2018.json` · 0.94× on `canada_bbox` |
| `zlib` v2 | 6,829 (whole zlib suite) | **1.05×** `-O3 libdeflate` at L1 (`147.8 MiB/s`, `+7.76%` size) · **2.36×** `sys_zlib` at L6 (`46.8 MiB/s`) · **1.84×** `sys_zlib` inflate (`443.9 MiB/s`) | 0.68× vs `libdeflate` at L6 · 0.62× vs `libdeflate` inflate |
| `crypto` (`secret`-typed) | 3,958 | **3.87×** OpenSSL 3.5.9 on 64 B ChaCha20-Poly1305 (`205.3 MiB/s`) · **1.86×** at 1 KiB (`957.8 MiB/s`) · BLAKE3 at `2,083 MiB/s`, **5.77×** `-O3` scalar C (`361.2 MiB/s`; Rhenium reaches `2,392 MiB/s` on `generic`) · 1.19× OpenSSL on 64 B SHA-256 | 0.69× vs OpenSSL asm on 1 MiB ChaCha20-Poly1305 · 0.62× on 1 MiB SHA-256 |
| `lz4` | 1,165 | None. | Frame decompress `1,514 MiB/s` (0.83× `-O3 liblz4`) · block decompress `2,195 MiB/s` (0.73×) · frame compress `292 MiB/s` (0.77×, `+1.32%` size) |
| `png` | 2,476 | Certified, not raced: 15 color/depth modes, Adam7 interlacing, AVX2 filters. | — |

Measured on an Intel Xeon Silver 4110 at `x86-64-v3` with the Clang/LLVM 21.1.3 backend and OpenSSL 3.5.9. Ratios read Rhenium vs rival; above 1× means Rhenium is faster. `zlib` and `lz4` run the Silesia-12 corpus (202.1 MiB). Raw runs, scripts, and the scalar C-parity suite are in [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks).

## Quick start

**Try it in your browser:** the [Playground](https://rhenium-lang.org/playground/) runs the `rheniumc` frontend, SMT solver, and isolated proof kernel in WebAssembly—break a proof, inspect a counterexample, fix it, and replay its certificate with nothing to install (verification only; build locally for native codegen).

You need Linux or macOS on Apple Silicon, GNU Make, a C++17/C11 compiler, and LLVM 19–22 development files. No Python. No Z3 or cvc5 to install. GoogleTest is needed only for `make check`; `libclang` only for `rhenium-c-import`.

```bash
# Build the toolchain
make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Prove an example without emitting code
./build/bin/rheniumc --check examples/base64_codec.rhn

# Compile and run it
./build/bin/rheniumc -O2 examples/base64_codec.rhn -o /tmp/rhenium-base64 && /tmp/rhenium-base64

# Export a proof certificate and replay it offline with the standalone checker
./build/bin/rheniumc --check --emit-certificate=/tmp/gcd.rhcert examples/gcd.rhn && ./build/bin/rhenium-verify-cert /tmp/gcd.rhcert

# Format
./build/bin/rhenium-fmt --in-place examples/gcd.rhn
```

### Into C, C++, and bare metal

| Tool or flag | What it does |
| --- | --- |
| `--emit-obj` + `--emit-header` | An ordinary object file and the C/C++ header that declares its exports. |
| `--target=aarch64-none-elf`, `--target=riscv64-unknown-elf` | Bare-metal objects from the same source. |
| `--checked-exports` | Adds a guarded entry point per export that validates the C boundary and returns a status code. The raw export stays callable. |
| `--proof-cache-dir` | Incremental verification across builds. |
| `--explain-proof` | Proof inspection. |
| `rhenium-lsp` | Hovers and diagnostics in your editor. See [docs/lsp.md](docs/lsp.md). |

## No runtime library

No garbage collector, no unwinder, no scheduler, no language support library to link. `open_record`, `read_be32_c`, `sha256`, and `chacha20_poly1305` each compile to an object with zero undefined symbols.

Platform symbols appear only when you ask for the feature that needs them:

- Runtime-sized arrays (`T[n]`) call `calloc` and `free`, plus `abort` unless you write an `else` handler. `--no-abort-alloc` makes the handler mandatory.
- Predeclared `print` and `write_*` call POSIX `write`.
- `cpu_has` uses `getauxval` on Linux AArch64.
- `std.io` and `std.os` opt into a small C11 shim, `runtime/rhenium_os.c`.
- LLVM may emit standard helpers such as `memset` and `memcpy`.

Executables built with `rheniumc -o` link the normal platform CRT, `libc`, and `libm`. Use `--emit-obj` for freestanding objects. The full [object-symbol table](docs/site/concepts/04-portable-assembly-model.md) lists every case.

## Trust model

**Proved at compile time.** Every slice and array index is in bounds. Integers do not overflow outside `wrapping { ... }`. Shift widths, divisors, and float-to-integer conversions are valid. References do not outlive their data. Linear `consume` handles are consumed. Your `requires`, `ensures`, `invariant`, and `decreases` contracts hold. Raw pointers and foreign C calls are allowed only inside `unsafe { ... }`. One unproved obligation fails the build.

**Re-checked offline.** Export a certificate and a standalone checker re-derives every witness from scratch. Proof search is not trusted. The checkers are `ProofKernel.cpp` (~26.7k LOC) and `SmtProofChecker.cpp` (~8.0k LOC), ~34.7k LOC of C++17 that link neither LLVM nor the solver.

**Still trusted.** The parser, the type/alias/`secret` checker, `VerificationIR` lowering, those ~34.7k LOC of proof checkers, and LLVM. `--verify-translation` adds structural-safety and loop-free SMT refinement checks on LLVM's optimizer.

**Not covered.** Behavior your contracts don't state. Foreign C callers that violate an exported `requires` or `noalias` contract, which is undefined behavior across `export c`. CPU microarchitectural timing channels beyond the source and IR `secret` discipline.

Details: [Proof Kernel & TCB Boundaries](docs/site/concepts/02-proof-kernel-and-tcb.md).

## Built-in solver

The SMT solver in `src/smt/` is written in Rhenium and verified for memory and bounds safety like any other Rhenium code. There is nothing external to install. Across 1,700 differential queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange`) it disagreed with Z3, Bitwuzla, and cvc5 **0** times: 1,690 decided, 10 fail-closed `unknown`.

## Bootstrap

Rhenium builds from source with no prebuilt binary blobs and no network access. A solver-free C++17 seed compiler proves and builds the solver (`src/smt/*.rhn`). The finished toolchain then rebuilds it and confirms byte-for-byte identical artifacts (`make verify-fixed-point`, `make verify-certs`). The solver, standard library, JSON library, and documentation generator are written in Rhenium. The compiler frontend, prover, and proof checkers are C++17.

[docs/building.md](docs/building.md) covers prerequisites, `STATIC_LLVM=0` vs `STATIC_LLVM=1`, and reproducing the bootstrap.

## Documentation

- [Website](https://rhenium-lang.org) · [Documentation](https://rhenium-lang.org/docs/) · [Language reference](docs/language.md) · [Grammar](spec/grammar.md) · [Builtin catalog (`spec/builtins.def`, 140 entries)](spec/builtins.def)
- [Building & bootstrap](docs/building.md) · [Proofs](docs/proofs.md) · [SMT architecture](docs/smt-solver.md) · [C/C++ exports](docs/foreign-exports.md) · [C API import](docs/c-interop.md) · [LSP](docs/lsp.md)

## License

Rhenium is dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Rhenium is dual-licensed under Apache-2.0 OR MIT, without additional terms.

See [GOVERNANCE.md](GOVERNANCE.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) for governance and third-party copyright and license notices.
