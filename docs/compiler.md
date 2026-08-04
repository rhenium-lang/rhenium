# Compiler and migration architecture

Rhenium is an ahead-of-time compiler targeting LLVM.

## Why the complete copy remains

The project began as a literal copy of `projects/the streaming frontend`, including parser,
AST, formatter, LSP, tests, examples, bytecode generator, runtime, and VM. Names
were mechanically changed to Rhenium and all inherited tests were made green
before native work started.

Deleting the runtime first would make large parts of the copied parser and
tooling untestable. Instead, each native layer is introduced beside its
compatibility counterpart:

```text
legacy .sea path                    native .rhn path
----------------                    ---------------
Lexer / Parser / AST                Native::Lexer / Parser / AST
TypeChecker                         Native::TypeChecker + Prover
BytecodeGenerator                   LLVMCodeGenerator
Program / Runtime / Object / VM     native object + platform ABI
CodeFormatter                       shared CLI -> Native::Formatter
LSP                                 shared server -> native diagnostics/format
```

No native compiler target depends on `BytecodeGenerator`, `Program`, `Runtime`,
`Object`, `Stack`, or `OpCode`. Those files remain solely to keep the copied
compatibility surface operational while formatter/LSP/source users migrate.

## Native pipeline

```text
source text
    -> lossless token buffer
    -> recursive-descent parser
    -> owned AST
    -> exact type checker
    -> proof analysis
    -> LLVM C API code generation
    -> LLVM module verifier
    -> LLVM target-machine object writer
    -> native Clang linker driver
```

The token buffer owns source and trivia. AST nodes own declarations,
statements, expressions, and type syntax with stable source spans. Semantic
results are stored in maps keyed by AST node address; tooling and codegen query
the same inferred type/range rather than recalculating it.

## Frontend libraries

`rhenium_native_frontend` contains:

- `native/Lexer`: longest-token lexing, comments/trivia, byte strings, and
  stable 1-based line/column plus byte offsets;
- `native/Parser`: recursive descent with explicit precedence and recovery;
- `native/AST`: owned declarations, type syntax, statements, and expressions;
- `native/TypeChecker`: exact type/name/mutability/control-flow resolution;
- `native/Prover`: independent range and relational obligations.

The checker/prover split matters. “`u8 + u32` is not a legal expression” is a
type error. “This `usize` index has not been shown below `input.len`” is a proof
error. Combining them would produce poorer diagnostics and make optimization
facts difficult to audit.

## LLVM backend

`rhenium_llvm_codegen` uses LLVM's C API so the compiler is
not coupled to LLVM C++ ABI details. `system-llvm` supplies headers and a
shared LLVM library.

Lowering rules include:

- `uN`/`iN` -> LLVM `iN`;
- `bool` -> `i1`;
- `T[N]` -> `[N x T]`;
- slice parameters -> `ptr, usize`;
- `out T` -> pointer to `T`;
- `noalias` -> LLVM parameter `noalias`;
- read-only slices -> LLVM `readonly` parameter attribute;
- slice `for` -> integer induction and element GEP;
- `bits[A..B]` -> logical shift and truncation;
- augmented assignment -> load, selected arithmetic/bit operation, store;
- expression statement -> emitted side effects with no retained stack value.

The module must pass `LLVMVerifyModule` before text or an object can be emitted.
Before LLVM is initialized, the backend also requires a successful exact type
check and a completed proof pass with zero unresolved obligations. This is a
backend invariant, not merely a command-line-driver convention.
Object output comes from `LLVMTargetMachineEmitToFile`; source translation never
shells out to Clang. Clang is invoked only as the final platform linker driver
to provide startup objects and libc integration.

## LLVM packaging

The pinned package is `system-llvm` version 22.1.7. It installs LLVM, Clang, and
LLD into `/usr>`, builds X86 and AArch64 targets, and
links one LLVM shared library. Optional zlib, zstd, XML, curl, and terminfo
dependencies are disabled to keep the compiler dependency deterministic.

`system/llvm/BUILD` can use distro LLVM as a bootstrap. The distro compatibility
zlib input is explicit because the repository compiler's `/usr` search
path otherwise selects an ABI-compatible but non-symbol-versioned zlib before
the distro dependency. The pinned LLVM has no zlib reference, so the linker
drops that input with `--as-needed`.

## Driver

`Compiler::Compile` performs all frontend phases in process. It can stop after
proof analysis, return LLVM IR, emit an object, or link an executable. The
linker is executed with `posix_spawnp` and an argument vector, never by building
a shell command. Temporary objects are removed after a successful or failed
link.

`RHENIUM_CC` overrides the linker driver. The default prefers the Clang in the
pinned stack, then `/usr/bin/clang` for bootstrap hosts.

## Tool migration

The existing `rhenium-fmt` dispatches `.rhn` files to the native token/AST
path and other files to the inherited formatter. The existing LSP similarly
parses `.rhn` documents with the native frontend, publishes structured native
diagnostics, and uses the native formatter. Legacy hover/navigation remains
available for copied Starlark documents; native symbol navigation is the next
LSP migration step.

## Removal gates

Legacy VM files may be removed only after all of these are true:

1. canonical `.rhn` syntax covers the retained language features;
2. formatter and LSP tests no longer instantiate the compatibility AST;
3. all native examples compile, link, and run in automated tests;
4. embedding users have a native compiler API replacement;
5. RPM contents point at `rheniumc` and native tooling;
6. no `BUILD` target outside an explicitly archived compatibility target
   depends on VM headers.

This avoids architectural drift while honoring the full-copy migration model.
