# Build Targets and Validation

Rhenium builds standalone with GNU Make 3.81+ (`Makefile`) and requires zero
network access, zero Python, and zero third-party C/C++ libraries. The build
executes a non-circular four-stage bootstrap with zero external SMT solver
dependencies:

1. **Stage 0 (`gen_builtins`, `rheniumc_stage0`):** Host `tools/gen_builtins.cpp`
   generates `build/generated/BuiltinsCatalog.inc` from `spec/builtins.def`
   (never committed to Git). The solver-free C++17 seed (`SmtBackendNone.cpp`)
   builds with zero SMT solver implementations linked.
2. **Stage 1 (`librhenium_smt.a`):** `rheniumc_stage0 -O2 --smt-solver=none --no-abort-alloc`
   verifies and compiles all 12 `src/smt/*.rhn` modules into a static archive
   (deterministic when GNU `ar` or `llvm-ar` supports `D`) and `rhenium_smt.h`.
3. **Stage 2 Toolchain & Verified Libraries:** `rheniumc` links `librhenium_smt.a`,
   then compiles the 8 verified standard-library modules (`std.core.*`, `std.io`,
   `std.os`), the 3 verified RFC 8259 JSON modules (`libs/json/*`), 100%-Rhenium
   `rhenium-doc` (plus opt-in C11 `runtime/rhenium_os.c`), and the C++17 parallel
   doctest runner `rhenium-doctest`. `rhenium-lsp` links `Rhenium::JsonValue`
   (`librhenium_json.a`), while the isolated TCB verifier `rhenium-verify-cert`
   links only `librhenium_proof_kernel.a` (`ProofKernel.o` and `Source.o`, zero
   LLVM/solver/JSON deps).
4. **Stage 4 (`make verify-certs`):** Recompiles all 12 `src/smt/*.rhn` modules with
   `rheniumc --smt-solver=rhenium --minimal-tcb --verify-translation`, checks
   byte-exact parity against Stage 1 (26/26 with deterministic `ar`, 25/25
   objects/interfaces/header otherwise), and verifies **23/23** `.rhcert` v5
   certificates (12 Stage-4 SMT + 8 `std.*` + 3 `libs/json/*`) with standalone
   `rhenium-verify-cert --minimal-tcb`.

## Building

```bash
make -j4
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
./build/bin/rheniumc --check --minimal-tcb --emit-certificate=/tmp/source.rhcert source.rhn
./build/bin/rhenium-verify-cert --minimal-tcb /tmp/source.rhcert
./build/bin/rheniumc --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc source.rhn
./build/bin/rheniumc -g -O2 --verify-translation --no-abort-alloc --max-stack-bytes=8192 -o /tmp/app source.rhn
./build/bin/rhenium-c-import -o /tmp/posix.dirent.rhi dirent.capi
./build/bin/rhenium-fmt --check source.rhn
./build/bin/rhenium-lsp
```

## Running Tests & Documentation

```bash
# Run all configured GTest suites + C11 OS API test + Stage-2 fixed-point + 23 strict certs + docs + VS Code tests
make check -j4

# Run a single GTest suite
make test-proof_kernel_test

# Run Stage-4 strict-kernel self-verification & all 23 standalone certificate checks only
make verify-certs -j4

# Build HTML + Agent Markdown docs and verify 100% of extracted doctests
make docs -j4

# Generate compile_commands.json for clangd (no bear required)
make compile_commands.json

# Run VS Code extension unit tests
make test-vscode
```
