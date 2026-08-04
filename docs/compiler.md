# Compiler architecture

Rhenium is an ahead-of-time native compiler with a streaming parser,
AST, diagnostics, formatter, and language-server structure. The project began
as a complete copy so those patterns could be preserved while the language was
redesigned. The copied bytecode generator, opcode stream, VM, dynamic object
model, embedding runtime, script runner, and REPL have now been removed.

The retained streaming frontend is used only for auxiliary Starlark
editor features. It cannot execute source. Native `.rhn` files always take the
pipeline below.

```text
source text
    -> lossless token buffer
    -> recursive-descent parser and owned AST
    -> exact-width type checker
    -> contract/range prover
    -> LLVM C API lowering
    -> LLVM module verifier
    -> LLVM target-machine object writer
    -> native Clang linker driver
```

## Frontend and semantic model

`rhenium_native_frontend` contains:

- `Native::Lexer`, which retains trivia and stable byte/line/column spans;
- `Native::Parser`, which accepts canonical C-like function headers and
  left-to-right postfix type constructors;
- the owned native AST;
- `Native::TypeChecker`, responsible for exact types, names, mutability, and
  control-flow legality;
- `Native::Prover`, responsible for contracts, ranges, indexing, divisors,
  shifts, and loop invariants.

Semantic results are stored against AST nodes. Tooling and code generation use
the same resolved expression and local-declaration types and proof result
instead of re-deriving them.

The checker/prover split is intentional. A mixed-width expression such as
`u8 + u32` is a type error. Failure to establish `index < slice.len` is a proof
error. Both are fatal before code generation.

## Diagnostics

The command-line compiler renders every source-backed lexer, parser, type, and
proof diagnostic with its original source span:

```text
example.rhn:2:12: error[type]: integer operator requires operands of the same exact type
 2 |     return narrow + wide;
   |            ^~~~~~~~~~~~~
   = note: left is u8, right is u16
```

The renderer uses byte offsets retained by the native AST, expands tabs for
stable caret alignment, handles zero-width end-of-file errors, underlines
multiline spans, and elides the middle of unusually large spans. Driver errors
without a source location do not invent a `1:1` location. Terminal severity
and caret colors are enabled when stderr is a terminal; setting `NO_COLOR`
disables them.

The source-aware `FormatDiagnostic` overload is shared by `rheniumc`,
`rhenium-fmt`, and embedding tests. The LSP continues to publish the same
structured source ranges so editors can render diagnostics natively.

## Mandatory proof gate

The compiler performs lexing, parsing, exact type checking, and proof analysis
for every mode, including `--emit-ir` and `--emit-obj`. LLVM lowering requires
all three semantic completion flags and refuses direct backend calls with an
incomplete proof model. There is no relaxed or unchecked emission mode.

Function `requires` clauses are assumptions inside the callee and obligations
at every call site. Guards and branch conditions refine the current fact set;
loop invariants are checked at entry and across the backedge. Operations that
are outside the currently proved safe subset, including unchecked raw-pointer
dereferences, are rejected.

## LLVM backend

`rhenium_llvm_codegen` uses LLVM's C API, avoiding a
dependency on LLVM's C++ ABI. Important lowering rules include:

- `uN` and `iN` -> LLVM `iN` with declared-width semantics;
- `bool` -> `i1`;
- `T[N]` -> `[N x T]`;
- slice parameters -> pointer plus `usize` length;
- `out T` -> pointer to `T`;
- `noalias` -> LLVM `noalias` parameter attributes;
- read-only slices -> LLVM `readonly` parameter attributes;
- slice `for` loops -> pointer/end-pointer-style induction, with no iterator
  object or protocol;
- `lut` expressions -> ordinary constant LLVM arrays with no initializer;
- exhaustive `match` -> comparison branches and direct basic blocks;
- `bits[A..B]` -> logical shift and truncation;
- predeclared `write_stdout`/`write_stderr` and `print`/`eprint` -> direct
  calls to the host `write` function on file descriptors 1 and 2.

The backend verifies every module with `LLVMVerifyModule`. Object output comes
from `LLVMTargetMachineEmitToFile`; Clang is invoked only for final platform
linking and startup/runtime-library integration.

The C API is resolved from `libLLVM.so` through a checked function table. This
keeps a developer bootstrap build from recording a distro-specific LLVM SONAME
in `DT_NEEDED`; the deployable RPM instead has an explicit `system-llvm`
dependency. `RHENIUM_LLVM_LIBRARY` can select an exact library, and a missing
library or symbol produces a code-generation diagnostic before any LLVM handle
is created. X86 and AArch64 target registries are initialized explicitly, so
object-only cross compilation does not depend on the host target initializer.

## Driver and embedding API

`Native::Compiler::Compile` is the native embedding surface. It can stop after
checking, return verified LLVM IR, emit an object, or link an executable.
Temporary objects are cleaned up and the linker is launched with `posix_spawnp`
and an argument vector rather than a shell command.

`rheniumc` exposes that API. `RHENIUM_CC` selects the linker driver; the
default prefers the pinned stack's Clang and then `/usr/bin/clang` for bootstrap
developer hosts.

The hosted output lowering is the only current standard-library hook. It is a
small system ABI surface, not a Rhenium VM or object runtime; a program that
does not call it has no dependency on it.

## LLVM and RPM integration

`system-llvm` supplies headers and the shared LLVM library. The
`system-llvm` RPM pins LLVM, Clang, and LLD 22.1.7 under
`/usr>`, with X86 and AArch64 targets. The distro LLVM
configuration is a bootstrap path until that package is installed.

`rhenium_rpm` installs:

- `rheniumc`;
- `rhenium-fmt`;
- `rhenium-lsp`.

It requires `system-llvm`; it does not contain or install an interpreter.

## Editor tooling boundary

The formatter and LSP use the native token buffer, AST, checker, and prover for
`.rhn` files. They also preserve streaming parsing and semantic indexing
for repository Starlark files. That path is intentionally editor-only: it has
no bytecode generator, runtime values, execution API, runner, or REPL.

This split retains the valuable parser/LSP architecture without retaining the
execution model Rhenium was created to replace.
