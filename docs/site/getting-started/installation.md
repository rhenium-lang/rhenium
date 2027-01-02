---
title: Installation & Building
section: Get Started
---

# Installation & Building

Rhenium ships its compiler, verifier, formatter, language server, C header importer, isolated proof-certificate verifier, and documentation generator from a single unified frontend:

| Binary / Artifact | Purpose |
| --- | --- |
| `rheniumc` | Compiler, multi-tier verifier, `.rhi` interface emitter, `.rhcert` proof-certificate emitter, and C/C++ header generator |
| `rhenium-verify-cert` | Standalone isolated `.rhcert` proof-certificate checker (links only `ProofKernel.o` and `Source.o`; zero prover, SMT, or LLVM dependencies) |
| `rhenium-fmt` | Canonical formatter preserving `///` and `//!` documentation comments |
| `rhenium-lsp` | Language Server Protocol daemon (diagnostics, contract hover, go-to-definition, completions, formatting) |
| `rhenium-doc` | Verified-Rhenium static HTML, Agent Markdown, and `llms.txt` documentation generator |
| `rhenium-c-import` | C header importer (`libclang`) generating target-stamped `.rhi` bindings |

## Prebuilt Release Archives (Linux x86-64 / AArch64, macOS arm64, Windows x86-64)

Official release archives are built with `STATIC_LLVM=1` so `rheniumc` is self-contained and does not require a matching host `libLLVM` package (or Homebrew LLVM on macOS 15+ Apple Silicon; `rhenium-c-import` loads `libclang` lazily at runtime from Xcode Command Line Tools or Homebrew LLVM). Download the latest archive for your platform (`linux-x86_64`, `linux-aarch64`, `macos-arm64`, or `windows-x86_64`) from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases):

```bash
# Linux x86-64 (use linux-aarch64 or macos-arm64 on ARM64)
tar -xJf rhenium-0.1.0-linux-x86_64.tar.xz
export PATH="$PWD/rhenium-0.1.0-linux-x86_64/bin:$PATH"
rheniumc --help
rhenium-fmt --help
```

## Building from Source with GNU Make

### Prerequisites

- **OS:** Linux x86-64, Linux AArch64, macOS 15+ arm64, or Windows x86-64 (MSYS2 `CLANG64` / MinGW64). Freestanding 64-bit ELF targets (`aarch64-none-elf`, `riscv64-unknown-elf`, `x86_64-unknown-none-elf`) are supported cross-compilation targets.
- **Toolchain:** GNU Make >= 3.81, C++17 compiler (`clang++` or `g++`), C11 compiler (`clang` or `cc`), and `llvm-ar` (or GNU `ar`)
- **LLVM:** LLVM 19–22 development headers (`llvm-c/*.h`) and `libLLVM` (`libclang` headers optional, needed only for `rhenium-c-import`). Source builds default to `STATIC_LLVM=0` (`dlopen`ing system `libLLVM`; set `RHENIUM_LLVM_LIBRARY=/path/to/libLLVM.so` if it lives in a non-standard directory) and also support `STATIC_LLVM=1` where static LLVM archives are installed.
- **No external SMT solver and no Python for `make`, `make check`, and `make docs`:** Rhenium's built-in SMT solver (`src/smt/`), standard library (`std/`), JSON library (`libs/json/`), and documentation generator (`rhenium-doc`) are written in verified Rhenium, while `tools/gen_builtins.cpp`, `rhenium-doctest`, and `rhenium-lsp-annotate` are plain C++17. GoogleTest is needed only for `make check` (auto-detected from system packages or `/usr/src/googletest`, or fetched via `./scripts/fetch-gtest.sh`).

### Build, Test, and Install

```bash
git clone https://github.com/rhenium-lang/rhenium.git
cd rhenium

# Runs the non-circular bootstrap (seed compiler -> built-in SMT solver -> full toolchain + std + libs/json + rhenium-doc)
make -j"$(nproc)"

# Run all unit/integration tests, fixed-point parity, 23 kernel-only certificates, docs + doctests, and extension tests
make check -j"$(nproc)"

# Optional: install binaries into /usr/local/bin (or PREFIX=~/.local)
make install PREFIX=~/.local
```

Copy `config.mk.example` to `config.mk` to save persistent overrides (`CXX`, `LLVM_CONFIG`, `LLVM_INCDIR`, `GTEST_DIR`, `STATIC_LLVM`, `PREFIX`), or pass variables inline (`make CXX=clang++ CC=clang LLVM_CONFIG=llvm-config-21 -j"$(nproc)"`).

For the full four-phase bootstrap architecture, `STATIC_LLVM=0` vs. `STATIC_LLVM=1`, sanitizer builds (`SANITIZE=1`), and reproducing `make verify-fixed-point` / `make verify-certs`, see [docs/building.md](https://github.com/rhenium-lang/rhenium/blob/main/docs/building.md) in the repository.

## No Rhenium Runtime Library

Rhenium has no garbage collector, unwinder, or language support library to link. Verified modules compile to ordinary native `.o` files that link directly into C or C++ builds; dynamic allocation (`T[n]`), hosted I/O, and the opt-in C11 OS shim (`runtime/rhenium_os.c`) are pulled in only when used. See [Portable Verified Assembly](../concepts/04-portable-assembly-model.html) for the complete object-symbol table.

## Building Documentation & Static Hover Cards

`rhenium-doc` is built automatically by `make` from its verified Rhenium modules (`tools/rhenium-doc/src/*.rhn`), `std.*`, `json.string`, and `runtime/rhenium_os.c`. Running `make docs` executes a completely zero-Python pipeline that renders the HTML and Agent Markdown site, runs `rhenium-lsp-annotate` to precompute static hover cards from `rhenium-lsp`, and verifies 100% of documentation doctests with `rhenium-doctest`:

```bash
make docs -j"$(nproc)"
```

## Built-In Tier-2 SMT Solver, Optional External Oracles, and Alive2

Rhenium's Tier-1 SSA abstract interpreter discharges the bulk of local bounds, overflow, shift, and loop obligations in microseconds, and resolves remaining bitvector, linear/nonlinear arithmetic, array, UF, and bounded-quantifier obligations in-process using its **built-in SMT solver written in verified Rhenium** (`src/smt/`, `--smt-solver=rhenium`, the default under `--smt-solver=auto` when `RHENIUM_SMT_SOLVER` is unset). **Zero external SMT binaries are required on `PATH`.**

Compilation fails if any required obligation remains unproved; emitting a `.rhcert` certificate (`--emit-certificate`) removes the prover from the trusted computing base by default by requiring elementary `ProofKernel` witnesses. During `make verify-certs`, the finished compiler recompiles all 12 `src/smt/*.rhn` modules with `--smt-solver=rhenium --verify-translation`, checks byte-identical parity against the seed build, and replays all 23 `.rhcert` certificates through `rhenium-verify-cert`.

For offline cross-checking against external SMT-LIB2 solvers (`z3`, `cvc5`, or `bitwuzla`), explicitly opt in via `--smt-solver` or `RHENIUM_SMT_SOLVER`:

```bash
# Default zero-dependency in-process mode (built-in verified Rhenium SMT solver)
rheniumc --check my_module.rhn

# Opt-in external solver cross-check with deterministic step limit
rheniumc --check --smt-solver=z3 --smt-rlimit=500000 my_module.rhn
```

For formal LLVM `-O2` validation, `--verify-translation` uses Rhenium's built-in `QF_BV` + `QF_AUFBV` validator with zero external dependencies, or you can opt into Alive2 via `--translation-validator=alive-tv`.

## Editor Setup (`rhenium-lsp`)

`rhenium-lsp` speaks standard Language Server Protocol over stdio (diagnostics, contract hover, go-to-definition, references, document symbols, completions, rename, and formatting) and works with any LSP-capable editor (Neovim, Helix, Emacs, Zed, or VS Code):

1. Ensure `rhenium-lsp` is on your `PATH`.
2. Configure your editor's LSP client to launch `rhenium-lsp` for `.rhn` files (or package the bundled zero-dependency VS Code client locally from `tools/vscode-rhenium/`).
3. Hovering over any local declaration, imported `.rhi`/`.rhidoc` symbol, or compiler builtin displays its verified signature, contracts (`requires`/`ensures`/`modifies`), and normalized `///` documentation.
