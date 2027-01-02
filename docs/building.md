# Building Rhenium and Reproducing the Bootstrap

Rhenium builds from scratch in C++17 and verified Rhenium with **no prebuilt binary blobs**, **no external SMT solver**, **no Python**, and **no network access** for `make`, `make check`, and `make docs`. Building requires only GNU Make, a C++17/C11 compiler, and LLVM 19–22 (plus GoogleTest for `make check` and optional `libclang` for `rhenium-c-import`).

Only the built-in SMT solver (`src/smt/*.rhn`), the standard library (`std/`), the RFC 8259 JSON library (`libs/json/`), and the documentation generator (`tools/rhenium-doc/`) are written in Rhenium. The compiler frontend, static prover, proof checkers (`ProofKernel` and `SmtProofChecker`), formatter, language server, C header importer, doctest runner, and static hover annotator are implemented in C++17.

## Platform Support Status

| Platform | Host Build | Cross-Compile Target | Notes |
| --- | --- | --- | --- |
| Linux x86-64 | Primary | Primary | Full toolchain, `make check`, and official `STATIC_LLVM=1` release archives |
| Linux AArch64 | Primary | Primary | Full toolchain, `make check`, and official `STATIC_LLVM=1` release archives |
| macOS (arm64) | Primary | Primary | Full toolchain, `make check`, and official `STATIC_LLVM=1` release archives (macOS 15+ Apple Silicon; static LLVM + zstd; `rhenium-c-import` loads `libclang.dylib` lazily) |
| Freestanding 64-bit ELF (`aarch64-none-elf`, `riscv64-unknown-elf`, `x86_64-unknown-none-elf`) | — | Supported | Relocatable `.o` emission with `--no-abort-alloc`, static `--max-stack-bytes`, and default kernel-only `.rhcert` certificates (`noredzone` on bare-metal x86-64) |
| Windows x86-64 (MSYS2 `CLANG64` / MinGW64) | Supported | Supported | Native host builds via MSYS2 `CLANG64` / MinGW64 + LLVM, and cross-compilation target |

## Prerequisites

- **Build system:** GNU Make >= 3.81
- **Compilers & archiver:** C++17 compiler (`clang++` or `g++`), C11 compiler (`clang` or `cc`), and `llvm-ar` (or GNU `ar`)
- **LLVM:** LLVM **19–22** C development headers (`llvm-c/*.h`) and `libLLVM` (`libclang` headers are optional and required only for `rhenium-c-import`)
- **Testing (only for `make check`):** GoogleTest (auto-detected from system packages or `/usr/src/googletest`, passed via `GTEST_DIR=...`, or fetched offline-separately via `./scripts/fetch-gtest.sh`). Node.js is optional and runs `tools/vscode-rhenium/test/extension.test.js` when present.
- **Zero Python for build, test, and docs:** `make`, `make check`, and `make docs` run exclusively via C++17 tools (`gen_builtins`, `rhenium-doctest`, `rhenium-lsp-annotate`) and verified Rhenium (`rhenium-doc`). Python is used only for optional developer utilities (`make compile_commands.json` and the differential fuzzer `tests/fuzz/rhenium_fuzz.py`).

## Builtin Catalog Code Generation (`tools/gen_builtins.cpp`)

The Rhenium Builtin Catalog (`spec/builtins.def`, 144 entries: 140 published builtins and 4 reserved slots) documents every builtin function, type, signature, obligation summary, and target lowering. Before compiling the C++17 frontend, the Makefile builds the small host utility `tools/gen_builtins.cpp` (`build/bin/gen_builtins`) and generates `build/generated/BuiltinsCatalog.inc` automatically. `rhenium-doc` reads `spec/builtins.def` directly to generate the Builtins Reference pages and does not emit `BuiltinsCatalog.inc`.

## Four-Phase Verified Bootstrap

Because Rhenium's built-in SMT solver (`src/smt/*.rhn`, 12 modules) is written in Rhenium, the build uses a non-circular four-phase bootstrap (`make` executes Phases 1–3; `make verify-fixed-point`, `make verify-certs`, and `make check` run the fixed-point and self-verification checks):

1. **Seed Compiler Phase (`make stage0`):** Builds `build/bin/gen_builtins` (`spec/builtins.def` → `BuiltinsCatalog.inc`) and compiles the solver-free C++17 seed compiler `build/bin/rheniumc_stage0`, linking `SmtBackendNone.cpp` with zero SMT solver code.
2. **Initial Solver Build Phase:** Invokes `rheniumc_stage0 -O2 --smt-solver=none --no-abort-alloc --allow-prover-steps --emit-certificate=...` to prove (using Tier-1 SSA abstract interpretation alone) and compile all 12 `src/smt/*.rhn` modules into `build/smt_stage1/librhenium_smt.a` and `rhenium_smt.h`.
3. **Full Toolchain & Fixed-Point Phase (`make`, `make verify-fixed-point`):** Links `librhenium_smt.a` into the final `build/bin/rheniumc` binary, builds `rhenium-fmt`, `rhenium-lsp`, `rhenium-verify-cert`, `rhenium-doc`, `rhenium-doctest`, `rhenium-lsp-annotate`, optional `rhenium-c-import`, `std/` (`librhenium_std_core.a`, `librhenium_std_hosted.a`, opt-in `librhenium_os_runtime.a`), and `libs/json/` (`librhenium_json.a`). `make verify-fixed-point` then recompiles all 12 `src/smt/*.rhn` modules using the final `rheniumc --smt-solver=none` and asserts **26/26 byte-identical artifacts** (12 `.o`, 12 `.rhi`, `rhenium_smt.h`, and `librhenium_smt.a`; 25/25 if `ar` lacks deterministic `-D` support).
4. **Kernel-Only Self-Verification Phase (`make verify-certs`):** Recompiles all 12 `src/smt/*.rhn` modules with `rheniumc -O2 --smt-solver=rhenium --no-abort-alloc --emit-certificate=... --verify-translation` (enforcing kernel-only elementary witnesses by default), asserts **26/26 byte-identical parity** against the initial solver build (25/25 if `ar` lacks deterministic `-D`), and replays all **23/23 `.rhcert` proof certificates** (12 SMT modules + 8 `std.*` modules + 3 `libs/json/*` modules) through the standalone isolated `rhenium-verify-cert` binary (which links only `ProofKernel.o` and `Source.o` and enforces kernel-only witnesses by default).

## LLVM Linking Modes: `STATIC_LLVM=0` vs. `STATIC_LLVM=1`

| Mode | Default For | Behavior |
| --- | --- | --- |
| `STATIC_LLVM=0` | Source builds (`make`) | Dynamically loads the host shared `libLLVM` (LLVM 19–22) via `dlopen` at runtime. Fast incremental links and small binaries; override runtime library discovery with `RHENIUM_LLVM_LIBRARY=/path/to/libLLVM.so`. |
| `STATIC_LLVM=1` | Self-contained release builds | Links the required LLVM static archives (`core`, `target`, `passes`, `scalaropts`, `x86`, `aarch64`, plus `riscv` when host LLVM includes the RISC-V target) directly into `rheniumc` with `--gc-sections` / `-dead_strip` when built with static LLVM support enabled, removing the runtime host `libLLVM` dependency. |

To build with static LLVM archives on a host that ships static `libLLVM*.a` libraries:

```bash
make STATIC_LLVM=1 -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
```

## Common Build & Verification Commands

```bash
# Build the full toolchain, standard library, JSON library, and doc tools
make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Run all unit/integration tests, fixed-point parity, 23 kernel-only certificates, docs + doctests, and VS Code tests
make check -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Run individual verification phases
make verify-fixed-point -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
make verify-certs -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Generate the static HTML + Agent Markdown docs, precomputed LSP hover cards, and run 100% of doctests
make docs -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Out-of-tree ASan + UBSan build (automatically uses build-asan/)
make SANITIZE=1 -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)" check-gtest

# Install toolchain binaries to PREFIX/bin (supports staging via DESTDIR)
make install PREFIX=~/.local
```

### Persistent Configuration (`config.mk`)

Copy `config.mk.example` to `config.mk` to persist local overrides (`CXX`, `CC`, `AR`, `LLVM_CONFIG`, `LLVM_INCDIR`, `LLVM_LIBDIR`, `LIBCLANG_INCDIR`, `GTEST_DIR`, `STATIC_LLVM`, `PREFIX`), or pass variables inline on the command line:

```bash
make CXX=clang++ CC=clang LLVM_CONFIG=llvm-config-21 -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
```

Run `make help` for the complete list of targets and variables.

## Building Only the Isolated Proof Checker

`rhenium-verify-cert` and `librhenium_proof_kernel.a` have zero LLVM, parser, prover, or SMT dependencies and can be compiled on a minimal host with only a C++17 compiler:

```bash
make build/bin/rhenium-verify-cert
./build/bin/rhenium-verify-cert path/to/module.rhcert
```

## Cross-Compiling `rhenium-doc`

To cross-compile a standalone AArch64 `rhenium-doc` binary directly from its eight verified Rhenium modules, `std.*`, `json.string`, and `runtime/rhenium_os.c`:

```bash
RHENIUMC="$PWD/build/bin/rheniumc" \
  ./tools/rhenium-doc/build_rhenium_doc.sh ./build/rhenium-doc-arm64 \
  --target aarch64-unknown-linux-gnu \
  --cc aarch64-linux-gnu-gcc \
  --cflag -static
```
