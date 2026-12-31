---
title: Installation & Building
section: Get Started
---

# Installation & Building

Rhenium ships four core executables and editor tooling from a single unified frontend:

| Binary / Artifact | Purpose |
| --- | --- |
| `rheniumc` | Compiler, multi-tier verifier, `.rhi` interface emitter, `.rhcert` kernel, and C/C++ header generator |
| `rhenium-fmt` | Canonical formatter preserving `///` and `//!` documentation comments |
| `rhenium-lsp` | Language Server Protocol daemon (diagnostics, hover with contracts & docs, go-to-definition, completions) |
| `rhenium-doc` | Verified-Rhenium static HTML, Agent Markdown, and `llms.txt` documentation generator |
| `rhenium-c-import` | C header importer that generates typed Rhenium `extern "C"` bindings |
| `tools/vscode-rhenium` | VS Code extension source (TextMate grammar + `rhenium-lsp` client) |

## Installing the RPM Package (Linux x86-64 / AArch64)

On RPM-based Linux systems where the Rhenium package repository is configured:

```bash
sudo dnf install rhenium
rheniumc --help
rhenium-fmt --help
```

The package installs `rheniumc`, `rhenium-fmt`, `rhenium-lsp`, `rhenium-c-import`, and `rhenium-verify-cert` into `/usr/local`, plus the VS Code extension package at `/usr/local`.

## Building from Source with `make`

Inside the repository checkout, all compiler binaries and unit/integration suites build with `make`:

```bash
# Build all compiler tools in release mode
make

# Run the complete compiler, prover, kernel, LSP, formatter, and builtins test suites
make test
```

> [!TIP]
> Pass `--show-output` to `make` to print the exact path to the freshly built `rheniumc` executable inside `build/`.

## Building `rhenium-doc`

`rhenium-doc` itself is written in seven verified Rhenium modules (`tools/rhenium-doc/src/*.rhn`) built on `std.core.*`, `std.io`, `std.os`, and the opt-in C11 POSIX/Win32 OS runtime shim (`runtime/rhenium_os.c`), with zero custom C glue. Use `make` or the bundled standalone build script:

```bash
# Native x86-64 build (with -O2, --no-abort-alloc, and --verify-translation)
RHENIUMC=/usr/bin/rheniumc CC=clang ./tools/rhenium-doc/build_rhenium_doc.sh ./build-doc

# Cross-compile static AArch64 binary
RHENIUMC=/usr/bin/rheniumc \
  ./tools/rhenium-doc/build_rhenium_doc.sh ./build-doc-arm64 \
  --target aarch64-unknown-linux-gnu \
  --cc aarch64-linux-gnu-gcc \
  --cflags "-static"
```

## Self-Hosted Tier-2 SMT Solver, Optional External Oracles, and Alive2

Rhenium discharges 90–95%+ of proof obligations in microseconds using its Tier-1 SSA abstract interpreter, and resolves remaining bitvector, arithmetic, array, UF, and bounded-quantifier obligations in-process using its **self-hosted SMT solver written in pure verified Rhenium** (`--smt-solver=rhenium`, the default under `--smt-solver=auto` when `RHENIUM_SMT_SOLVER` is unset; `--smt-solver=builtin` is accepted as an alias). **Zero external SMT binaries are required on `PATH`.**

The self-hosted solver (`src/smt/*.rhn`) is compiled and proved by the solver-free Stage-0 seed (`rheniumc_stage0 --smt-solver=none --no-abort-alloc`), linked into `rheniumc`, and self-verified in Stage 4 with `--smt-solver=rhenium --strict-kernel --verify-translation` (12/12 strict `.rhcert` v4 certificates verified and 26/26 Stage-1 == Stage-2 == Stage-4 artifacts bit-exact).

For offline cross-checking against external SMT-LIB2 solvers (`z3`, `cvc5`, or `bitwuzla`), you can explicitly opt in via `--smt-solver` or `RHENIUM_SMT_SOLVER`:

```bash
# Default zero-dependency in-process mode (self-hosted Rhenium SMT solver)
rheniumc --check my_module.rhn

# Opt-in external solver cross-check with deterministic step limit
rheniumc --check --smt-solver=z3 --smt-rlimit=500000 my_module.rhn
```

For formal LLVM `-O2` validation, `--verify-translation` uses Rhenium's built-in `QF_BV` + `QF_AUFBV` validator (powered by the same self-hosted solver) with zero external dependencies, or you can opt into Alive2 via `--translation-validator=alive-tv`.

## Editor Setup (VS Code and LSP)

1. Point your editor's LSP configuration to `rhenium-lsp` (communicating over stdio).
2. In VS Code, build or install the extension from `tools/vscode-rhenium/`.
3. Hovering over any local declaration, imported `.rhi`/`.rhidoc` symbol, or compiler builtin displays its verified signature, contracts (`requires`/`ensures`/`modifies`), and normalized `///` documentation.
