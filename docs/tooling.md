# Tooling and workflows

## Build targets

Native compiler targets:

- `rhenium_native_frontend`
- `rhenium_native_formatter`
- `rhenium_llvm_codegen`
- `rhenium_native_compiler`
- `rheniumc`

Editor and packaging targets:

- `rhenium_fmt`
- `rhenium_lsp`
- `rhenium_lsp_lib`
- `rhenium_rpm`

The `rhenium` library contains the retained parser, AST,
formatter, and checker used for auxiliary Starlark editor support. It has no
execution API or runtime object model.

## Compile and run

Build the compiler:

```bash
make
```

Compile a native executable:

```bash
rheniumc \
  examples/native/wildcard_match.rhn \
  -o /tmp/rhenium-wildcard
/tmp/rhenium-wildcard
```

Other useful driver modes:

```bash
rheniumc --check program.rhn
rheniumc --emit-ir program.rhn
rheniumc --emit-obj=program.o program.rhn
```

All modes run mandatory type checking and proof analysis. Rhenium has no
script runner or interpreter; running a program means compiling and linking a
native executable.

`RHENIUM_LLVM_LIBRARY=/path/to/libLLVM.so` selects an explicit LLVM shared
library. Without it, the compiler resolves the unversioned `libLLVM.so` from
the configured runtime paths and then known bootstrap SONAMEs.

## Formatter and LSP

Format a Rhenium file in place:

```bash
rhenium-fmt --inplace program.rhn
```

Build the stdio language server:

```bash
make
```

For `.rhn` documents, both tools use the native parser and semantic pipeline.
The LSP publishes lexer, parser, type, and proof diagnostics; formatting is
performed from the native token buffer and AST. The same binaries retain
non-executing Starlark editor support for repository build files.

## Native examples

The corpus under `examples/native` contains ten programs covering arithmetic,
control flow, slices, indexing proofs, contracts, loop invariants, bit
operations, and native calls. `native_examples_test` compiles, links, and runs
every program rather than merely checking its source.

## Tests

```bash
make test
make test \
  native_semantics_test \
  native_llvm_codegen_test \
  native_compiler_test \
  native_examples_test
make test
```

## RPM

```bash
make
```

The package installs the compiler, formatter, language server, and Starlark
declaration stubs. It requires the pinned `system-llvm` package and the system
runtime package. It installs no VM, REPL, or interpreted-script runner.
