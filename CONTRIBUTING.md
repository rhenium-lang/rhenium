# Contributing to Rhenium

Thank you for your interest in contributing to Rhenium.

## Development Setup

### Prerequisites

- GNU Make >= 3.81 (Linux GNU Make 4.x, stock macOS Make 3.81, or Windows MSYS2/MinGW64 Make)
- C++17 compiler (`clang++` or `g++`), C11 compiler (`clang` or `cc`), and `llvm-ar` (or GNU `ar`)
- LLVM 19–22 development headers (`llvm-c/*.h`) and `libLLVM` (`libclang` headers optional, for `rhenium-c-import`)
- Optional (for `make check`): GoogleTest (system `libgtest-dev` / `gtest-devel` / Homebrew `googletest`, or run `./scripts/fetch-gtest.sh`), Node.js >= 18 (for VS Code extension tests)

No network access, **zero Python**, and **zero third-party C/C++ libraries** are required to build, test, or generate documentation for the full toolchain — Rhenium's SMT solver (`src/smt/`), standard library (`std/`), RFC 8259 JSON library (`libs/json/`), and documentation generator (`rhenium-doc`) are all written in verified Rhenium, and doctests run via native C++17 `rhenium-doctest`. Copy `config.mk.example` to `config.mk` to persist local compiler or LLVM path overrides.

### Build and Test

```bash
# Build full toolchain (Stage 0 -> Stage 1 librhenium_smt.a -> Stage 2 binaries + std + libs/json + rhenium-doc)
make -j"$(nproc)"

# Run all 36 GTest suites + C11 OS API test, Stage-2 fixed-point, 23 strict certs, docs + doctests, and VS Code tests
make check -j"$(nproc)"

# Run a single test suite
make test-proof_kernel_test
```

To build and test with AddressSanitizer + UndefinedBehaviorSanitizer (outputs to `build-asan/` automatically):

```bash
make SANITIZE=1 -j"$(nproc)" check-gtest
```

To generate `compile_commands.json` for `clangd` (without needing `bear`):

```bash
make compile_commands.json
```

To build and verify the documentation site and all extracted doctests:

```bash
make docs -j"$(nproc)"
```

To run the VS Code extension test suite:

```bash
make test-vscode
```

---

## Architecture Invariants to Preserve

1. **Proof-kernel isolation (`librhenium_proof_kernel.a`):** `src/ProofKernel.h` and `src/ProofKernel.cpp` must depend **only** on `src/Source.cpp` (`src/Source.h`, `src/VerificationIR.h`). Never add dependencies on `VerificationProver`, `SmtSolver`, `Parser`, `Semantics`, `Json`, or LLVM.
2. **Non-circular Stage-0 bootstrap:** All 12 modules under `src/smt/*.rhn` must verify and compile with `rheniumc_stage0 --smt-solver=none --no-abort-alloc -O2` (zero SMT solver linked, zero `unsafe`, zero aborting allocations).
3. **Bit-exact fixed point & 23 strict `.rhcert` certificates:** Any change touching `src/smt/*.rhn`, `std/`, `libs/json/`, `ProofKernel`, `SmtProofChecker`, `VerificationProver`, or `LLVMCodeGenerator` must pass both `make verify-fixed-point` (Stage 1 == Stage 2) and `make verify-certs` (Stage-4 strict-kernel self-verification + all 23 `.rhcert` certificates: 12 SMT + 8 `std.*` + 3 `libs/json/*`).
4. **Freestanding standard library boundary:** The six freestanding `std.*` modules (`std.{ascii,buf,fmt,math,span,utf8}`) and `libs/json/*` must never depend on `std.io`, `std.os`, or `runtime/rhenium_os.c`.
5. **Build-time generated builtins table (`spec/builtins.def`):** `BuiltinsCatalog.inc` is never committed to Git. If you add or modify a builtin, edit `spec/builtins.def`; the build runs host `tools/gen_builtins.cpp` to emit `build/generated/BuiltinsCatalog.inc` automatically, then verify with `make test-builtins_catalog_test`.
6. **Streaming frontend allocation budget:** `Lexer` and `Parser` must preserve zero-allocation lexing and bounded AST allocations (`make test-frontend_allocation_test`).
7. **Clean warnings:** Compiler targets build with `-Wall -Wextra -Wpedantic -fno-rtti` (pass `WERROR=1` to promote warnings to errors).

---

## Code Style

- C++ code follows `.clang-format` at the repository root.
- Rhenium `.rhn` files are formatted with `rhenium-fmt --in-place`.
- Keep PRs focused, include negative (rejecting) and positive regression tests for every soundness, type-checker, prover, or kernel change, and state clearly which tests you ran.

---

## Licensing of Contributions

See [GOVERNANCE.md](GOVERNANCE.md) for project stewardship. Unless you explicitly state otherwise, any contribution intentionally submitted for inclusion in Rhenium shall be dual-licensed under the [Apache License, Version 2.0](LICENSE-APACHE) and the [MIT License](LICENSE-MIT), without any additional terms or conditions.
