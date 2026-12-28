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
| `rhenium-doc` | Verified-Rhenium static HTML, Agent Markdown, and `BuiltinsCatalog.inc` generator |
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

`rhenium-doc` itself is written in six verified Rhenium modules (`tools/rhenium-doc/src/*.rhn`) paired with a portable C11 I/O shell (`main.c`). Use the bundled build script to compile it natively or cross-compile for AArch64:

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

## Optional Tier-2 SMT Solvers and Alive2

Rhenium discharges 90–95%+ of proof obligations in microseconds using its built-in Tier-1 SSA abstract interpreter and built-in Tier-2 simplex/linear solver. For nonlinear arithmetic or complex functional postconditions, `rheniumc` automatically discovers `z3`, `cvc5`, or `bitwuzla` on `PATH` when `--smt-solver=auto` (default) is active:

```bash
# Explicit deterministic SMT resource budget (never wall-clock timeouts)
rheniumc --check --smt-solver=z3 --smt-rlimit=500000 my_module.rhn

# Pure built-in mode (zero external solver processes)
rheniumc --check --smt-solver=builtin my_module.rhn
```

For formal SMT-backed LLVM optimization validation beyond the built-in validator, install `alive-tv` and pass `--verify-translation --translation-validator=alive-tv`.

## Editor Setup (VS Code and LSP)

1. Point your editor's LSP configuration to `rhenium-lsp` (communicating over stdio).
2. In VS Code, build or install the extension from `tools/vscode-rhenium/`.
3. Hovering over any local declaration, imported `.rhi`/`.rhidoc` symbol, or compiler builtin displays its verified signature, contracts (`requires`/`ensures`/`modifies`), and normalized `///` documentation.
