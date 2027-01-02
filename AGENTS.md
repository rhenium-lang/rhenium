# AGENTS.md

Contributor and AI-agent operating contract for `github.com/rhenium-lang/rhenium`.

## Repository Map

- `src/` — C++17 compiler, prover, proof kernel, formatter, LSP, and C importer (sources and colocated internal headers)
- `src/smt/` — 12-module verified Rhenium Tier-2 SMT solver (`smt.*`)
- `spec/` — `grammar.md` (canonical EBNF) and `builtins.def` (builtin metadata catalog)
- `std/` — Verified standard library (`std.*`): 6 freestanding modules (`std.{ascii,buf,fmt,math,span,utf8}` in `librhenium_std_core.a`) and 2 opt-in hosted modules (`std.io`, `std.os` in `librhenium_std_hosted.a`)
- `libs/json/` — Verified RFC 8259 JSON library (`json.{string,number,codec}`)
- `runtime/` — Opt-in portable C11 POSIX/Win32 OS shim (`rhenium_os.c`, `rhenium_os.h`)
- `tools/` — Build-time `gen_builtins.cpp`, zero-Python `rhenium_doctest.cpp`, 100%-Rhenium `rhenium-doc/`, and `vscode-rhenium/`
- `benchmarks/` — SMT parity, proof-checker, and editor benchmark harnesses
- `examples/` — Verified standalone Rhenium programs and C/C++ foreign-export example
- `tests/` — GoogleTest C++ suites, strict C11 OS API test, test bridges, and `tests/fuzz/rhenium_fuzz.py`
- `docs/` — Language, prover, SMT solver, standard library, tooling, and website sources (`docs/site/`)
- `.agents/skills/rhenium/SKILL.md` — Workflow guide for authoring and verifying `.rhn` programs

## Build and Test Commands (GNU Make, Zero Python)

`make`, `make check`, and `make docs` require zero network access, zero third-party
C/C++ libraries for the toolchain, and zero Python:

```bash
# Build Stage 0 -> Stage 1 (librhenium_smt.a) -> Stage 2 binaries + std + libs/json + rhenium-doc
make -j"$(nproc)"

# Run all GTest suites, C11 OS API test, Stage-2 fixed-point, 23 strict certs, docs + doctests, and VS Code tests
make check -j"$(nproc)"

# Run one GTest suite
make test-proof_kernel_test

# Run Stage-2 fixed-point and Stage-4 + std + json strict certificate verification
make verify-fixed-point -j"$(nproc)"
make verify-certs -j"$(nproc)"

# Build HTML + Agent Markdown docs and run 100% of extracted doctests via rhenium-doctest
make docs -j"$(nproc)"

# Build and test with ASan + UBSan (outputs to build-asan/)
make SANITIZE=1 -j"$(nproc)" check-gtest
```

Pass `WERROR=1` to promote C/C++ warnings to errors. Copy `config.mk.example` to
`config.mk` for persistent local compiler or LLVM path overrides.

## Non-Negotiable Architecture Invariants

1. **Four-stage non-circular bootstrap:**
   - **Stage 0 (`rheniumc_stage0`):** Solver-free C++17 seed linking `SmtBackendNone.o` (zero SMT solver code).
   - **Stage 1 (`librhenium_smt.a`):** `rheniumc_stage0 -O2 --smt-solver=none --no-abort-alloc` verifies and compiles all 12 `src/smt/*.rhn` modules into `librhenium_smt.a` and `rhenium_smt.h`.
   - **Stage 2 (`rheniumc`, `std/`, `libs/json/`, tools):** Links `librhenium_smt.a`, builds verified `std.*`, `libs/json/*`, `rhenium-lsp`, `rhenium-doc`, and `rhenium-doctest`. `make verify-fixed-point` asserts bit-exact Stage-1 == Stage-2 solver artifacts.
   - **Stage 4 (`make verify-certs`):** Recompiles `src/smt/*.rhn` with `rheniumc --smt-solver=rhenium --strict-kernel --verify-translation`, checks Stage-1 == Stage-4 parity, and verifies all 23 `.rhcert` v4 certificates (12 SMT + 8 `std.*` + 3 `libs/json/*`) with standalone `rhenium-verify-cert --strict`.
2. **Proof-kernel TCB isolation (`librhenium_proof_kernel.a`):** `src/ProofKernel.cpp` and `src/ProofKernel.h` may depend ONLY on `src/Source.{h,cpp}` and header-only `src/VerificationIR.h` — never on `VerificationProver`, `SmtSolver`, `Parser`, `Semantics`, `Json`, or LLVM.
3. **Freestanding standard library boundary:** The six freestanding `std.*` modules (`std.{ascii,buf,fmt,math,span,utf8}`) and `libs/json/*` must remain pure, zero-`unsafe`, zero-allocation, and independent of `std.io`, `std.os`, and `runtime/rhenium_os.c`.
4. **Build-time generated builtins table:** `BuiltinsCatalog.inc` is never committed to Git. Edit `spec/builtins.def`; the build runs host `tools/gen_builtins.cpp` to generate `$(BUILD_DIR)/generated/BuiltinsCatalog.inc` automatically. `rhenium-doc` is strictly a read-only documentation generator.
5. **Formatting and tests:** Format modified `.rhn` files with `./build/bin/rhenium-fmt --in-place` and modified C++ files per `.clang-format`. Add both positive and negative (compile-fail / rejection) regression tests for soundness, prover, or kernel changes.
