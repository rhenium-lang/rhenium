# Rhenium

Rhenium is a native systems language with a streaming parser, AST,
formatter, diagnostics, and language-server architecture. Its execution model
is deliberately C-like: values have fixed layouts, slices are pointer/length
views, functions compile ahead of time, and LLVM emits ordinary native object
files. There is no garbage collector, hidden allocator, iterator protocol, or
dynamic object model in native Rhenium.

The complete the streaming frontend tree was copied into this directory before migration so
its parser and tooling structure could evolve in place. Rhenium no longer
contains the copied bytecode generator, VM, dynamic object runtime, script
runner, or REPL. The retained streaming parser and checker are auxiliary
editor infrastructure for Starlark documents; `.rhn` compilation always uses
the exact-width native frontend and proof pipeline.

Contracts are part of the ordinary function header and are mandatory proof
inputs, not optional documentation:

```rhenium
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0];
}
```

The callee assumes the condition; every call proves it. Failure to prove it is
a compile error and no LLVM IR is produced.

## Try it

Build the native compiler:

```bash
make
```

Compile and run one of the examples:

```bash
rheniumc \
  "./examples/native/wildcard_match.rhn" \
  -o /tmp/rhenium-wildcard
/tmp/rhenium-wildcard
```

Print verified LLVM IR:

```bash
rheniumc \
  --emit-ir "./examples/native/crc32.rhn"
```

Check every proof obligation without emitting code:

```bash
rheniumc \
  --check "./program.rhn"
```

Compiler errors include the source line and an exact caret/underline range.
Colors are automatic on a terminal and can be disabled with `NO_COLOR`.

Proof is mandatory for every native build. A `requires` clause is assumed in
its function and proved at every call; any unresolved index, contract, divisor,
shift, invariant, or raw-pointer obligation stops before LLVM IR generation.

The compiler supports `--emit-ir=PATH`, `--emit-obj[=PATH]`, `--target`, `-O0`,
and `-O2`. `RHENIUM_CC` selects the final linker driver.

## Current native pipeline

```text
.rhn source
  -> lossless native lexer
  -> recursive-descent parser and owned AST
  -> exact-width type checker
  -> range/contract prover
  -> verified LLVM IR
  -> LLVM target-machine object emission
  -> native Clang link
```

Important build targets:

- `:rhenium_native_frontend` — lexer, AST, parser, type checker, and prover.
- `:rhenium_native_formatter` — native formatter used by the shared CLI/LSP.
- `:rhenium_llvm_codegen` — LLVM C API backend.
- `:rhenium_native_compiler` — embeddable compile/link driver.
- `:rheniumc` — command-line native compiler.
- `:rhenium` — reusable parser/AST/checker support used by editor tooling.

LLVM is imported through `system-llvm`. The pinned RPM recipe is
`system/build_scripts/rpm/SPECS/llvm.spec`; distro LLVM is only a bootstrap for
developer machines where the pinned package has not yet been deployed. The
compiler resolves the LLVM C API from `libLLVM.so` at runtime, so a bootstrap
build does not encode the distro LLVM major-version SONAME. Set
`RHENIUM_LLVM_LIBRARY` to test or select an explicit shared library.
`rhenium_rpm` installs `rheniumc`, `rhenium-fmt`, and
`rhenium-lsp` and declares the `system-llvm` runtime dependency.

## Documentation

- [Language specification](docs/language.md)
- [Grammar](grammar.md)
- [Compiler architecture](docs/compiler.md)
- [Type checking and proof model](docs/proofs.md)
- [Hosted standard I/O](docs/standard_library.md)
- [Native examples](examples/native/README.md)

Source files use the `.rhn` extension. The name of the language and namespace is
Rhenium; “Stone” appears only when discussing the original design sketch.
