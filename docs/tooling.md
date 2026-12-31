# Build targets and validation

All targets are defined in `BUILD` and use the repository's
normal C++ rules.

## Libraries

| Target | Responsibility |
| --- | --- |
| `:rhenium_source` | source positions, spans, diagnostics, and RFC-8259 JSON diagnostic formatting |
| `:rhenium_proof_kernel` | isolated proof-certificate checking kernel and binary `.rhcert` codec (depends only on `:rhenium_source` and header-only `VerificationIR.h`; zero prover, SMT, parser, or LLVM dependency) |
| `:rhenium_frontend` | lexer, literals, AST, parser, type checker, `.rhi` module interfaces, VerificationIR lowering/verifier, prover, Tier-2 SMT backends, VC proof cache, hosted declarations |
| `:rhenium_translation_validator` | Alive2-style pre-opt vs post-`-O2` LLVM IR validator (zero `libLLVM` dependency so it is ASan-testable) |
| `:rhenium_codegen` | dynamic LLVM C API boundary, verified IR, optional translation validation, object emission |
| `:rhenium_formatter` | canonical token/AST formatter |
| `:rhenium_compiler` | full compile and link driver |
| `:rhenium_compiler_cli` | testable `rheniumc` option and stream adapter |
| `:rhenium_formatter_cli` | testable formatter option, file, and stream adapter |
| `:rhenium_lsp_lib` | document analysis, symbol index, JSON-RPC handlers, and stdio transport |
| `:rhenium_c_importer` | standalone `libclang`-backed `c_api` spec parser and target-stamped `.rhi` emitter (`dlopen`, not linked into `rheniumc` or `rhenium-lsp`) |

## Executables

| Target | Installed name |
| --- | --- |
| `:rheniumc` | `rheniumc` |
| `:rhenium_fmt` | `rhenium-fmt` |
| `:rhenium_lsp` | `rhenium-lsp` |
| `:rhenium_c_import` | `rhenium-c-import` |
| `:rhenium_verify_cert` | `rhenium-verify-cert` |

Build or run them with `make`:

```bash
make
rheniumc --check --minimal-tcb --emit-certificate=/tmp/source.rhcert ./source.rhn
rhenium-verify-cert --strict /tmp/source.rhcert
rheniumc --check --diagnostics=json --proof-cache=/tmp/rhenium.rvc ./source.rhn
rheniumc -g -O2 --verify-translation --no-abort-alloc --max-stack-bytes=8192 -o /tmp/app ./source.rhn
rhenium-c-import -o /tmp/posix.dirent.rhi ./dirent.capi
rhenium-fmt --check ./source.rhn
run rhenium_lsp
```

Relevant `rheniumc` flags:

- `--target TRIPLE`: select an LLVM target triple (x86-64 or AArch64).
- `--mcpu=CPU` / `--mattr=FEATURES`: select LLVM target CPU tuning (including
  `native` host detection) and explicit target features.
- `--cfg NAME[=true|false]` / `-D NAME[=true|false]`: set compile-time
  `cfg("NAME")` feature flags with dead-branch pruning.
- `--diagnostics=text|json`: select human-readable or RFC-8259 JSON diagnostic
  output (including `obligation`, verified `counterexample`, and `suggestion`).
- `--smt-solver=builtin|z3|cvc5|bitwuzla|none|<path>`: select the Tier-2 SMT
  fallback backend (default `builtin`).
- `--smt-rlimit=N`: deterministic SMT solver resource budget (default `20000`).
- `--proof-cache=PATH` (or `RHENIUM_PROOF_CACHE=PATH`): load/persist the
  content-addressed binary VC proof cache.
- `--emit-certificate[=PATH]`: write a binary `.rhcert` proof certificate
  re-checkable offline by `rhenium-verify-cert`.
- `--minimal-tcb` (legacy alias `--strict-kernel`): require 100% elementary kernel-verified witnesses (reject
  all non-elementary `DomainStep` entries).
- `--verify-translation` / `--translation-validator=builtin|alive-tv`: validate
  pre-opt against post-`-O2` LLVM IR under Alive2 poison/UB refinement
  semantics (formal SMT for scalar functions, concrete differential execution
  for scalar loops, structural safety invariants for memory/pointer/call
  functions, or external `alive-tv`) before emitting an object.
- `--require-formal-tv`: fail `--verify-translation` if any function falls back
  to structural-only auditing instead of formal SMT or concrete differential
  verification.
- `--no-abort-alloc`: reject bare infallible `T[n] buf;` runtime arrays and
  require explicit `T[n] buf else { ... };` OOM handlers.
- `--max-stack-bytes=N`: enforce a static call-graph worst-case stack frame
  budget across local and `.rhi`-imported functions.
- `-g`, `--debug-info`: emit DWARF debug metadata via `LLVMDIBuilder` (verified
  with `llvm-dwarfdump --verify` across `-O0` and `-O2`).

For AI-agent verification workflows, see [SKILL.md](../.agents/skills/rhenium/SKILL.md).

## Tests

The package has focused GoogleTest targets for:

- lexical coverage, zero-allocation million-line streaming, literal decoding,
  parser shape/recovery, and source diagnostics;
- exact typing, declaration validation, proof obligations, and proof-gated
  emission;
- deterministic VerificationIR lowering, malformed-IR rejection, CFG edge
  goldens, phi/dominance checks, exact provenance, exhaustive tiny-width
  arithmetic, generated programs, affine complementary bounds, known bits,
  congruences, recurrence/narrowing soundness, nonuniform-loop rejection,
  allocation-diagnostic independence, and bounded prover scaling;
- formatter behavior and every formatter CLI mode;
- LLVM lowering, C/Itanium-C++ symbol emission, generated headers, target
  selection, compiler CLI modes, archive/shared linking, and execution;
- every example program, including captured stdout/stderr;
- LSP lifecycle, diagnostics, UTF-16 ranges, formatting, symbols, hover,
  navigation, rename, completion, URI handling, limits, and framing.

Run the whole package:

```bash
make test
```

Useful focused commands include:

```bash
make test frontend_allocation_test
make test diagnostic_test
make test semantics_test
make test verification_prover_test
make test proof_cache_test
make test differential_fuzz_test
make test translation_validation_codegen_test
make test
make test foreign_abi_test
make test compiler_cli_test
make test
make test formatter_cli_test
make test examples_test
```

All C++ targets compile with `-Wall -Wextra -Wpedantic -Werror -fno-rtti`.

## VS Code extension

`//tools/vscode-rhenium:rhenium_vsix` packages syntax highlighting and a
dependency-free LSP client for `.rhn` files. Its integration test uses a fake
stdio server and covers diagnostics, completion, hover, navigation, rename,
hierarchical symbols, and formatting conversion.

```bash
make test //tools/vscode-rhenium:extension_test
make //tools/vscode-rhenium:rhenium_vsix --show-output
```

The extension prefers `rhenium-lsp`, then can build
`:rhenium_lsp` through `make` for a source-tree development workflow.

## System dependencies and package

`system-llvm` supplies LLVM headers and the runtime library location.
GoogleTest and backward-cpp are normal repository dependencies of their
respective test/server targets; JSON parsing and serialization are provided by
the in-tree verified Rhenium library `libs/json/`.

```bash
make
sudo dnf install -y /path/printed/for/rhenium_rpm.rpm
```

`make` only creates the package; it does not modify the host installation.
The documented package command uses the optimized mode so the installed
compiler and continuously running language server do not inherit development
code-generation overhead.
The RPM installs `rheniumc`, `rhenium-fmt`, `rhenium-lsp`,
`rhenium-c-import`, and `rhenium-verify-cert` under `/usr/local` and
bundles the VS Code extension at `/usr/local`. It
declares the system LLVM and platform runtime RPMs.

When rebuilding the same version/release during development, use `reinstall`
so DNF replaces the installed payload instead of reporting it as already
installed:

```bash
sudo dnf reinstall -y /path/printed/for/rhenium_rpm.rpm
rpm -q rhenium
rpm -V rhenium
rheniumc --help
```
