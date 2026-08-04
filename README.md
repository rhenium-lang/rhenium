# Rhenium

Rhenium is a native systems language with a streaming parser, AST,
formatter, diagnostics, and language-server architecture. Its execution model
is deliberately C-like: values have fixed layouts, slices are pointer/length
views, functions compile ahead of time, and LLVM emits ordinary native object
files. There is no garbage collector, hidden allocator, iterator protocol, or
dynamic object model in native Rhenium.

The complete the streaming frontend tree was copied into this directory before migration. The
inherited `.sea` frontend and tests remain as a compatibility baseline while
the `.rhn` frontend replaces each layer. This is intentional: files are removed
only after the corresponding parser, formatter, LSP, semantic, and native-code
paths have migrated.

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

Proof is mandatory for every native build. A `requires` clause is assumed in
its function and proved at every call; any unresolved index, contract, divisor,
shift, invariant, or raw-pointer obligation stops before LLVM IR generation.
`--strict-proofs` remains accepted only for migration compatibility.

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
- `:rhenium_llvm_codegen` — LLVM C API backend; no VM dependency.
- `:rhenium_native_compiler` — embeddable compile/link driver.
- `:rheniumc` — command-line native compiler.
- `:rhenium` — inherited compatibility library during migration.

LLVM is imported through `system-llvm`. The pinned RPM recipe is
`system/build_scripts/rpm/SPECS/llvm.spec`; distro LLVM is only a bootstrap for
developer machines where the pinned package has not yet been deployed.

## Documentation

- [Language specification](docs/language.md)
- [Grammar](grammar.md)
- [Compiler and migration architecture](docs/compiler.md)
- [Type checking and proof model](docs/proofs.md)
- [Native examples](examples/native/README.md)

Source files use the `.rhn` extension. The name of the language and namespace is
Rhenium; “Stone” appears only when discussing the original design sketch.
