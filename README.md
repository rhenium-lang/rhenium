<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/rhenium-wordmark-dark.svg">
  <img src="docs/assets/rhenium-wordmark-light.svg" alt="Rhenium" width="340">
</picture>

**Prove the bounds. Drop the checks.**

[rhenium-lang.org](https://rhenium-lang.org) · [Playground](https://rhenium-lang.org/playground/) · [Docs](https://rhenium-lang.org/docs/) · [Libraries](https://github.com/rhenium-lang/libs) · [Benchmarks](https://github.com/rhenium-lang/benchmarks) · [Releases](https://github.com/rhenium-lang/rhenium/releases) · [llms.txt](https://rhenium-lang.org/llms.txt)

</div>

<!-- GITHUB_VIDEO_ASSET_URL -->

Write your parsers, codecs, and crypto in Rhenium. If the compiler can't prove every index is in bounds, every contract holds, and no integer overflows, the code doesn't compile—and the compiler prints a concrete counterexample when it has one. Use Rhenium for the small, exposed parts of a C or C++ system and keep the rest of your codebase: verified modules link straight into C and C++ with **zero runtime bounds checks**, **no runtime library**, and offline-verifiable proof certificates.

> [!NOTE]
> **v0.1.0 · pre-stable.** Targets Linux (`x86_64`, `aarch64`), macOS Apple Silicon, and Windows (`x86_64`), plus bare-metal ELF targets. Sequential code and portable SIMD ship today; structured concurrency and GPU targets are planned post-v0.1.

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

`rheniumc -O2 --emit-obj` turns `open_record` into **83 bytes** of x86-64 machine code with **0** undefined symbols (`nm -u` prints nothing). Pass `--emit-header --checked-exports` to generate a C/C++ header with an optional guarded entry point that validates foreign C caller preconditions at the boundary.

Break one line and the build stops:

| One-line mutation | Compile-time rejection |
| --- | --- |
| Change `msg.len < 18` to `msg.len < 2` | ``error[proof]: cannot establish that `-` does not overflow`` (`msg.len = 2`) |
| Change `msg.len - 18` to `msg.len - 2` | `vload_bytes(u8x16, msg, 2 + n)`: `error[proof]: cannot establish that this sub-slice range is in bounds` (`n = 1, msg.len = 18`) |
| Remove `declassify(...)` | ``error[type]: cannot branch on `secret` condition in `if` `` |

## 45 libraries. 117,462 proof obligations. No runtime library.

[rhenium-lang/libs](https://github.com/rhenium-lang/libs) ships **45 verified libraries** across **74 modules** (37 self-contained, 8 importing 1–2 sibling folders): **117,462 verification obligations** (bounds, integer overflow, shifts, division, and contracts) re-checked offline by the standalone proof kernel—proof search is not trusted (`0 unsafe`, `0 traps`, `0` prover-trusted steps). 43 of 45 libraries have zero heap-allocator dependencies; only `zlib.deflate` v1 and `png.codec` use fallible `calloc`/`free`.

Ten verified library suites are benchmarked against widely shipped implementations on the same machine—seven against compiled C/C++ libraries and three against hand-written assembly—showing leads, ties, and trails alike (ratios are throughput: Rhenium / baseline; above `1×` means Rhenium is faster; for the four macro codecs, only primary results clearing 95% CIs and the ~2–3% A/A noise floor are bolded; secondary comparisons and other suites report median ratios):

### Against C / C++ libraries (7 suites)

| Library | Baseline | Rhenium leads or parity | Baseline leads |
| --- | --- | --- | --- |
| `decimal.f64` | `-O3 fast_float_stream` | 4/4 · **1.26–2.67×** (`1.19–2.48×` `fast_float_tight` · `7.78–9.72×` `glibc strtod`) | — |
| `zlib` v2 | `-O3 libdeflate` | deflate L1 **1.23×** (`174.8 MiB/s`, `+6.52%` size) · L6 **1.07×** (`71.2 MiB/s`, `+0.34%` size) · inflate 1.00× (`681.6 MiB/s`) | — |
| `lz4` | `-O3 liblz4` | block compress **1.11×** (`+0.61%` size) · frame compress **1.08×** (`+0.75%` size) · frame decomp 1.03× | 0.98× block decomp |
| `json.pull` | `simdjson` | 3/4 raw + bbox · `canada.json` **2.34×** · `canada_bbox` **1.88×** · `gsoc` **1.10×** (`1.78×` unesc) · `citm` 1.04× (`1.15×` unesc) | 0.95× raw on `twitter.json` (`1.23×` unesc) |
| `flac` | `libFLAC` | 9/9 · **1.10–1.50×** (+ RFC 9639 encoder) | — |
| `webp` (VP8L) | `libwebp` | 6/6 · 1.00× tie, 5 leads up to **1.33×** (+ `ANIM` & lossy `VP8` encoder) | — |
| `vorbis` | `libvorbisfile` | 6/6 · **1.17–1.27×** (+ Floor 0) | — |

### Against hand-written assembly (3 suites)

| Library | Baseline | Rhenium leads or parity | Baseline leads |
| --- | --- | --- | --- |
| `mp3` | `libmpg123` (AVX asm) | 6/6 · **1.64–1.88×** (`128k` 1.78×/1.72× · `VBR2` 1.88×/1.81× · `320k` 1.69×/1.64×; `nm -u` empty) | — |
| `crypto` (`secret`, unaudited) | OpenSSL 3.5.9 asm | ChaCha20-Poly1305 seal **2.87×** / open **1.68×** (64 B) · seal **1.25×** / open **1.21×** (1 KiB) · seal 1.05× / open 1.04× (1 MiB, `2,035 MiB/s`); SHA-256 **1.25×** (64 B) · 1.00× (1 KiB) | 0.94× SHA-256 (1 MiB, `342.9 MiB/s`) |
| `jpeg` | `libjpeg-turbo` (NASM SIMD asm) | 1.01× on 1080p 4:4:4 · 0.98× 4:2:0 box (near parity) | 0.83× 4:2:0 fancy upsampling |

Measured on an Intel Xeon Silver 4110 with LLVM 21.1 on a pinned single core. `decimal`, `zlib` v2, `lz4`, and `json.pull` run 8-block ABBA at `x86-64-v3` (full methodology, 95% CIs, compressed-size deltas, SHA-256 parity gates, and `x86-64` runs live in [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks)); against system `zlib`, `zlib` v2 reaches `2.85×` inflate (`681.6 MiB/s`) and `3.64×` speed with `-0.70%` size at deflate L6. `mp3` runs `--mcpu=generic` with runtime-dispatched AVX2+FMA+BMI2 kernels (`1,287–1,904×` real-time, 3-round × 11-iteration medians). `crypto` runs 9-trial ABBA medians at `--mcpu=x86-64-v3` (256-bit EVEX + AVX2/BMI2) against OpenSSL 3.5.9's native 256-bit assembly using the faster OpenSSL call path for each primitive: reused-key `EVP_CIPHER_CTX` for ChaCha20-Poly1305 (seal `6.63×` / `2.06×` / `1.07×` and open `3.83×` / `2.04×` / `1.05×` vs standard `EVP`; `open` at `64 KiB` is `0.99×` reused-key) and `EVP` for SHA-256 (`1.38×` at 64 B, `1.02×` at 1 KiB vs legacy `SHA256()`; `0.93×` at `16 KiB`); with runtime-dispatched 512-bit AVX-512 (`--mcpu=generic`), 1 MiB ChaCha20-Poly1305 reaches `1.38×` seal (`2,743 MiB/s`) and `1.49×` open (`2,632 MiB/s`), and SHA-256 is `0.92×`. `crypto` has not had an independent third-party cryptographic audit. In `webp`, the out-of-bounds Huffman table write behind CVE-2023-4863 does not compile because every table write is proved in bounds. Media (`flac`, `webp`, `vorbis`, `mp3`, `jpeg`) and `crypto` harnesses live in their library folders under [rhenium-lang/libs](https://github.com/rhenium-lang/libs).

### All 45 verified libraries

Libraries are distributed as auditable source folders (`stb` and [Dear ImGui](https://github.com/ocornut/imgui) style)—copy what you need and build with Make, CMake, Ninja, Meson, Bazel, or Buck2, with no package manager and no second build system. See [Using Rhenium Libraries](https://rhenium-lang.org/docs/getting-started/libraries.html).

| Area | Libraries |
| --- | --- |
| Compression & archives | [`zlib`](https://github.com/rhenium-lang/libs/tree/main/zlib) · [`lz4`](https://github.com/rhenium-lang/libs/tree/main/lz4) · [`snappy`](https://github.com/rhenium-lang/libs/tree/main/snappy) · [`bdelta`](https://github.com/rhenium-lang/libs/tree/main/bdelta) · [`archive`](https://github.com/rhenium-lang/libs/tree/main/archive) · [`zip`](https://github.com/rhenium-lang/libs/tree/main/zip) |
| Image codecs | [`png`](https://github.com/rhenium-lang/libs/tree/main/png) · [`jpeg`](https://github.com/rhenium-lang/libs/tree/main/jpeg) (8/12-bit, CMYK, arithmetic, streaming) · [`webp`](https://github.com/rhenium-lang/libs/tree/main/webp) (VP8L, VP8, ANIM) · [`qoi`](https://github.com/rhenium-lang/libs/tree/main/qoi) · [`gif`](https://github.com/rhenium-lang/libs/tree/main/gif) · [`bmp`](https://github.com/rhenium-lang/libs/tree/main/bmp) |
| Audio codecs | [`flac`](https://github.com/rhenium-lang/libs/tree/main/flac) (RFC 9639 decode & encode) · [`vorbis`](https://github.com/rhenium-lang/libs/tree/main/vorbis) (Floor 0 & 1) · [`mp3`](https://github.com/rhenium-lang/libs/tree/main/mp3) · [`ogg`](https://github.com/rhenium-lang/libs/tree/main/ogg) · [`wav`](https://github.com/rhenium-lang/libs/tree/main/wav) |
| Crypto, PKI & hashing | [`crypto`](https://github.com/rhenium-lang/libs/tree/main/crypto) (ChaCha20-Poly1305, AES-GCM, SHA-256/512, BLAKE3, X25519, Ed25519) · [`asn1`](https://github.com/rhenium-lang/libs/tree/main/asn1) (DER, X.509) · [`hash`](https://github.com/rhenium-lang/libs/tree/main/hash) (CRC-32C, xxHash64, SipHash) |
| Data formats | [`json`](https://github.com/rhenium-lang/libs/tree/main/json) (SIMD flat tape & serializer) · [`json_pull`](https://github.com/rhenium-lang/libs/tree/main/json_pull) · [`cbor`](https://github.com/rhenium-lang/libs/tree/main/cbor) · [`protobuf`](https://github.com/rhenium-lang/libs/tree/main/protobuf) · [`msgpack`](https://github.com/rhenium-lang/libs/tree/main/msgpack) · [`toml`](https://github.com/rhenium-lang/libs/tree/main/toml) · [`csv`](https://github.com/rhenium-lang/libs/tree/main/csv) · [`ini`](https://github.com/rhenium-lang/libs/tree/main/ini) |
| Networking & web | [`net`](https://github.com/rhenium-lang/libs/tree/main/net) · [`dns`](https://github.com/rhenium-lang/libs/tree/main/dns) · [`http1`](https://github.com/rhenium-lang/libs/tree/main/http1) · [`hpack`](https://github.com/rhenium-lang/libs/tree/main/hpack) · [`websocket`](https://github.com/rhenium-lang/libs/tree/main/websocket) · [`uri`](https://github.com/rhenium-lang/libs/tree/main/uri) |
| Text, numbers & IDs | [`decimal`](https://github.com/rhenium-lang/libs/tree/main/decimal) · [`utf8`](https://github.com/rhenium-lang/libs/tree/main/utf8) · [`regex`](https://github.com/rhenium-lang/libs/tree/main/regex) · [`base`](https://github.com/rhenium-lang/libs/tree/main/base) · [`bech32`](https://github.com/rhenium-lang/libs/tree/main/bech32) · [`time`](https://github.com/rhenium-lang/libs/tree/main/time) · [`uuid`](https://github.com/rhenium-lang/libs/tree/main/uuid) · [`semver`](https://github.com/rhenium-lang/libs/tree/main/semver) |
| Binary formats & structures | [`elf`](https://github.com/rhenium-lang/libs/tree/main/elf) · [`wasm_bin`](https://github.com/rhenium-lang/libs/tree/main/wasm_bin) · [`collections`](https://github.com/rhenium-lang/libs/tree/main/collections) |

## Quick start

**Try it in your browser:** the [Playground](https://rhenium-lang.org/playground/) runs the `rheniumc` frontend, built-in SMT solver, and isolated proof kernel in WebAssembly—break a proof, inspect a counterexample, fix it, and replay its certificate with nothing to install (verification only; install or build locally for native codegen).

### Install prebuilt binaries

All packages ship `rheniumc`, `rhenium-verify-cert`, `rhenium-fmt`, `rhenium-lsp`, `rhenium-doc`, and `rhenium-c-import` with static LLVM (`STATIC_LLVM=1`—no host `libLLVM`, no Python, no Z3). Checksummed `.tar.xz`, `.zip`, `.pkg`, and `.msi` downloads are also on [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases).

| Platform | Command |
| --- | --- |
| **Linux** (`glibc 2.28+`, `x86_64`/`aarch64`) & **macOS 15+ Apple Silicon** | `curl -fsSL https://rhenium-lang.org/install.sh \| sh` |
| **Homebrew** (macOS 15+ Apple Silicon & Linuxbrew) | `brew install rhenium-lang/tap/rhenium` |
| **Windows `x86_64`** (PowerShell; `.msi` & Scoop in [Installation](https://rhenium-lang.org/docs/getting-started/installation.html)) | `irm https://rhenium-lang.org/install.ps1 \| iex` |

**Debian / Ubuntu** (signed APT repository, `amd64`/`arm64`):

```bash
sudo install -d -m 0755 /etc/apt/keyrings
sudo curl -fsSL https://packages.rhenium-lang.org/rhenium.gpg -o /etc/apt/keyrings/rhenium.asc
sudo chmod 0644 /etc/apt/keyrings/rhenium.asc
echo "deb [signed-by=/etc/apt/keyrings/rhenium.asc] https://packages.rhenium-lang.org/apt stable main" | sudo tee /etc/apt/sources.list.d/rhenium.list >/dev/null
sudo apt-get update && sudo apt-get install -y rhenium
```

**Fedora / RHEL / Rocky / AlmaLinux** (signed DNF repository, `x86_64`/`aarch64`):

```bash
sudo curl -fsSL https://packages.rhenium-lang.org/rpm/rhenium.repo -o /etc/yum.repos.d/rhenium.repo
sudo dnf install -y rhenium
```

Then verify a standalone program, compile it, and replay its proof certificate offline (no repository checkout required; verification, `--emit-obj`, and `rhenium-verify-cert` are self-contained, while linking a standalone executable with `-o` requires a system C compiler such as `clang`/`cc`/`gcc` or Xcode Command Line Tools on macOS; see [Installation](https://rhenium-lang.org/docs/getting-started/installation.html#verify-your-installation) for the PowerShell equivalent on Windows):

```bash
cat <<'EOF' > /tmp/hello.rhn
module hello;

pub u32 clamped_add(u32 a, u32 b)
requires a <= 1000 && b <= 1000
ensures result == a + b
{
    return a + b;
}

pub i32 main() {
    return clamped_add(20, 22) == 42 ? 0 : 1;
}
EOF

rheniumc --version
rheniumc --check /tmp/hello.rhn
rheniumc -O2 /tmp/hello.rhn -o /tmp/hello && /tmp/hello
rheniumc --check --emit-certificate=/tmp/hello.rhcert /tmp/hello.rhn && rhenium-verify-cert /tmp/hello.rhcert
```

### Build from source

Requires GNU Make, a C++17/C11 compiler, and LLVM 19–22 development files on Linux (`x86_64`/`aarch64`), macOS 15+ Apple Silicon, or Windows (`x86_64` via MSYS2 CLANG64 / MinGW64). No Python, no Z3, and no cvc5 to install. GoogleTest is needed only for `make check`; `libclang` only for `rhenium-c-import`. See [docs/building.md](docs/building.md).

```bash
make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
./build/bin/rheniumc --check examples/base64_codec.rhn
```

### Into C, C++, and bare metal

| Flag | What it does |
| --- | --- |
| `--emit-obj` + `--emit-header` | Emits an ordinary object file and the C/C++ header declaring its exports. |
| `--checked-exports` | Adds a guarded C entry point per export that validates preconditions at the boundary and returns a status code. Raw exports stay callable. |
| `--target=aarch64-none-elf`, `riscv64-unknown-elf`, `x86_64-unknown-none-elf` | Emits freestanding bare-metal objects from the same source. |
| `--proof-cache-dir` | Reuses per-function verification results incrementally across builds. |
| `--explain-proof` / `--explain-codegen` | Prints per-function obligations, witness tiers, and emitted LLVM facts / object symbols. |

## Trust model

**Proved at compile time.** Every slice and array index is in bounds. Integers do not overflow outside `wrapping { ... }`. Shift widths, divisors, and float-to-integer conversions are valid. References do not outlive their data. Linear `consume` handles are consumed. Your `requires`, `ensures`, `invariant`, and `decreases` contracts hold. Raw pointers and foreign C calls are allowed only inside `unsafe { ... }`. One unproved obligation fails the build.

**Re-checked offline.** Export a certificate and a standalone checker re-derives every witness from scratch. Proof search is not trusted. The checkers are `ProofKernel.cpp` (28,467 LOC) and `SmtProofChecker.cpp` (7,961 LOC)—36,428 LOC of C++17 that link neither LLVM nor the solver.

**Still trusted.** The parser, the type/alias/`secret` checker, `VerificationIR` lowering, those 36,428 LOC of proof checkers, and LLVM. `--verify-translation` adds structural-safety and loop-free SMT refinement checks on LLVM's optimizer.

**Not covered.** Functional properties your contracts do not state. Foreign C callers that violate an exported `requires` or `noalias` contract across raw `export c` (undefined behavior). Passing `--checked-exports` adds a guarded entry point that checks null pointers, length caps, alignment, and value preconditions at runtime; valid backing storage and non-overlapping, non-concurrent `noalias` buffers remain the foreign C caller's responsibility. Machine-code and CPU microarchitectural timing channels beyond the source and IR `secret` discipline.

Details: [Proof Kernel & TCB Boundaries](docs/site/concepts/02-proof-kernel-and-tcb.md).

## Toolchain

**No runtime library.** No garbage collector, no unwinder, no scheduler, no language support library to link. Pure slice, SIMD, and crypto modules compile to objects with zero undefined symbols (`nm -u` empty). Platform symbols appear only when requested: runtime-sized arrays (`T[n]`) call `calloc`/`free` (plus `abort` unless an `else` handler is written; `--no-abort-alloc` makes the handler mandatory), `print`/`write_*` call `write`, `cpu_has` uses `getauxval` on Linux AArch64, `std.io`/`std.os` opt into `runtime/rhenium_os.c`, and LLVM may emit standard helpers like `memcpy`/`memset`. Full [object-symbol table](docs/site/concepts/04-portable-assembly-model.md).

**Built-in solver.** The SMT solver in `src/smt/` is written in Rhenium and verified for memory and bounds safety like any other Rhenium code. Across 1,700 differential queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange`) it disagreed with Z3, Bitwuzla, and cvc5 **0** times: 1,690 decided, 10 fail-closed `unknown`.

**Bootstrap.** Builds from source with no prebuilt binary blobs and no network access. A solver-free C++17 seed compiler proves and builds the solver (`src/smt/*.rhn`), and the finished toolchain rebuilds it byte-for-byte identically (`make verify-fixed-point`, `make verify-certs`). See [docs/building.md](docs/building.md).

## Documentation

- [Website](https://rhenium-lang.org) · [Documentation](https://rhenium-lang.org/docs/) · [Language reference](docs/language.md) · [Grammar](spec/grammar.md) · [Builtin catalog (`spec/builtins.def`, 144 entries)](spec/builtins.def)
- [Building & bootstrap](docs/building.md) · [Proofs](docs/proofs.md) · [SMT architecture](docs/smt-solver.md) · [C/C++ exports](docs/foreign-exports.md) · [C API import](docs/c-interop.md) · [Editor setup (`rhenium-lsp`)](docs/lsp.md) · [llms.txt](https://rhenium-lang.org/llms.txt)

## Contributing and security

See [GOVERNANCE.md](GOVERNANCE.md) for project governance and contribution guidelines. Report bugs in [GitHub Issues](https://github.com/rhenium-lang/rhenium/issues) and report security vulnerabilities privately via [GitHub Security Advisories](https://github.com/rhenium-lang/rhenium/security/advisories).

## License

Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors.

Rhenium is dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option. Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Rhenium is dual-licensed under Apache-2.0 OR MIT, without additional terms.

See [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) and [rhenium-lang.org/licenses](https://rhenium-lang.org/licenses/) for third-party copyright and license notices.
