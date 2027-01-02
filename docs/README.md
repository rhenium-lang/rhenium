# Rhenium documentation

The documentation is split by responsibility so each fact has one canonical
home:

- [`building.md`](building.md) documents prerequisites, the four-phase verified
  bootstrap, `STATIC_LLVM=0` vs. `STATIC_LLVM=1`, and reproduction commands.
- [`language.md`](language.md) defines source-level semantics and the supported
  language surface.
- [`../spec/grammar.md`](../spec/grammar.md) is the parser-facing EBNF.
- [`proofs.md`](proofs.md) describes the type checker/prover boundary and the
  facts the current prover can establish.
- [`prover-architecture.md`](prover-architecture.md) documents the implemented
  four-tier prover architecture, VerificationIR, abstract domains, built-in
  SMT solver integration, and isolated proof-checking kernel.
- [`compiler.md`](compiler.md) describes the compilation pipeline, public C++
  API, LLVM boundary, object emission, and linking.
- [`foreign-exports.md`](foreign-exports.md) defines implemented C/C++ export
  linkage, generated headers, ABI types, and static/shared library commands.
- [`c-interop.md`](c-interop.md) describes `unsafe` foreign boundaries,
  target-stamped `.rhi` C bindings, and the standalone `rhenium-c-import` tool.
- [`smt-solver.md`](smt-solver.md) documents the built-in verified Rhenium SMT
  solver, four-phase bootstrap, and TCB boundaries.
- [`standard-library.md`](standard-library.md) defines the verified standard
  library (`std.{ascii,buf,fmt,math,span,utf8}`, `std.io`, `std.os`) and hosted
  byte-output functions.
- [`formatter.md`](formatter.md) defines formatting behavior and its CLI.
- [`lsp.md`](lsp.md) documents the JSON-RPC language server and its exact
  capabilities.
- [`../tools/vscode-rhenium/README.md`](../tools/vscode-rhenium/README.md)
  documents the `.rhn` VS Code extension.
- [`tooling.md`](tooling.md) lists build, bootstrap, verification, test, and
  documentation targets.
- [`../examples/README.md`](../examples/README.md) indexes the
  executable example corpus.

The language reference and grammar describe accepted syntax, not a roadmap.
Deliberately unavailable operations are documented as compiler restrictions in
the relevant semantic section. Foreign exports and `rhenium-c-import` C API
imports are both implemented and documented in their respective guides.
