# Build Targets and Validation

Rhenium builds standalone with GNU Make 3.81+ (`Makefile`) and requires zero
network access, zero external SMT solvers, and zero Python for `make`,
`make check`, and `make docs`. Building requires only LLVM 19–22, plus
GoogleTest for `make check` and optional `libclang` for `rhenium-c-import`;
Python is used only by optional developer utilities (`make compile_commands.json`
and the differential fuzzer `tests/fuzz/rhenium_fuzz.py`). The build executes a
non-circular four-phase bootstrap:

1. **Phase 1 — Seed Compiler (`gen_builtins`, `rheniumc_stage0`):** Host
   `tools/gen_builtins.cpp` generates `build/generated/BuiltinsCatalog.inc`
   from `spec/builtins.def` (144 entries, never committed to Git). The
   solver-free C++17 seed (`SmtBackendNone.cpp`) builds with zero SMT solver
   implementations linked.
2. **Phase 2 — Initial Solver Build (`librhenium_smt.a`):**
   `rheniumc_stage0 -O2 --smt-solver=none --no-abort-alloc --allow-prover-steps --emit-certificate=...` verifies and
   compiles all 12 `src/smt/*.rhn` modules into a static archive (deterministic
   when GNU `ar` or `llvm-ar` supports `D`) and `rhenium_smt.h`.
3. **Phase 3 — Full Toolchain & Fixed-Point Parity (`make`, `make verify-fixed-point`):**
   `rheniumc` links `librhenium_smt.a`, then compiles the 8 verified
   standard-library modules (`std.{ascii,buf,fmt,math,span,utf8}`, `std.io`, `std.os`), the 3 verified
   RFC 8259 JSON modules (`libs/json/*`), 100%-Rhenium `rhenium-doc` (plus
   opt-in C11 `runtime/rhenium_os.c`), and the C++17 parallel doctest runner
   `rhenium-doctest`. `rhenium-lsp` links `Rhenium::JsonValue`
   (`librhenium_json.a`), while the isolated verifier `rhenium-verify-cert`
   links only `librhenium_proof_kernel.a` (`ProofKernel.o` and `Source.o`, zero
   LLVM/solver/JSON deps). `make verify-fixed-point` recompiles the solver with
   `--smt-solver=none` and checks byte-exact parity against Phase 2.
4. **Phase 4 — Kernel-Only Self-Verification (`make verify-certs`):**
   Recompiles all 12 `src/smt/*.rhn` modules with
   `rheniumc --smt-solver=rhenium --emit-certificate=... --verify-translation`,
   checks byte-exact parity against Phase 2 (26/26 with deterministic `ar`,
   25/25 objects/interfaces/header otherwise), and replays **23/23** `.rhcert`
   certificates (12 SMT + 8 `std.*` + 3 `libs/json/*`) with standalone
   `rhenium-verify-cert` (enforcing kernel-only witnesses by default).

## Building

```bash
make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
```

Copy `config.mk.example` to `config.mk` to persist overrides, or pass variables on the command line:
- `CXX=clang++ CC=clang AR=llvm-ar`
- `LLVM_CONFIG=llvm-config-20` / `LLVM_INCDIR=...` / `LLVM_LIBDIR=...`
- `STATIC_LLVM=0|1` (default `0` loads `libLLVM` via `dlopen`)
- `ENABLE_C_IMPORT=1|0` (auto-detected from `clang-c/Index.h`)
- `BUILD_DIR=build-custom` / `SANITIZE=1` / `DEBUG=1` / `OPT=-O0` / `WERROR=1`
- `PREFIX=/usr/local` / `DESTDIR=...`

## Common Tool Commands

```bash
./build/bin/rheniumc --version
./build/bin/rheniumc --check --emit-certificate=/tmp/source.rhcert source.rhn
./build/bin/rhenium-verify-cert /tmp/source.rhcert
./build/bin/rheniumc --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc source.rhn
./build/bin/rheniumc -g -O2 --verify-translation --no-abort-alloc --max-stack-bytes=8192 -o /tmp/app source.rhn
./build/bin/rhenium-c-import -o /tmp/posix.dirent.rhi dirent.capi
./build/bin/rhenium-fmt --check source.rhn
./build/bin/rhenium-lsp
```

## Running Tests & Documentation

```bash
# Run all configured GTest suites + C11 OS API test + Phase-3 fixed-point + 23 kernel-only certs + docs + VS Code tests
make check -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Run a single GTest suite
make test-proof_kernel_test

# Run Phase-4 kernel-only self-verification & all 23 standalone certificate checks only
make verify-certs -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Build HTML + Agent Markdown docs and verify 100% of extracted doctests
make docs -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Generate compile_commands.json for clangd (uses optional Python helper)
make compile_commands.json

# Run VS Code extension unit tests
make test-vscode
```
