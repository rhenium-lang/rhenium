# Rhenium documentation

The documentation is split by responsibility so each fact has one canonical
home:

- [`language.md`](language.md) defines source-level semantics and the supported
  language surface.
- [`../spec/grammar.md`](../spec/grammar.md) is the parser-facing EBNF.
- [`proofs.md`](proofs.md) describes the type checker/prover boundary and the
  facts the current prover can establish.
- [`prover-architecture.md`](prover-architecture.md) audits the current prover
  and defines the staged architecture for relational, interprocedural,
  solver-backed, and theorem-level reasoning.
  audit, verified defects checklist, fast-provable/C-closer design policy,
  defect-elimination ladder, and pass-by-pass roadmap.
- [`compiler.md`](compiler.md) describes the compilation pipeline, public C++
  API, LLVM boundary, object emission, and linking.
- [`foreign-exports.md`](foreign-exports.md) defines implemented C/C++ export
  linkage, generated headers, ABI types, and static/shared library commands.
- [`c-interop.md`](c-interop.md) describes `unsafe` foreign boundaries,
  target-stamped `.rhi` C bindings, and the standalone `rhenium-c-import` tool.
- [`smt-solver.md`](smt-solver.md) documents the built-in verified Rhenium SMT
  solver, four-stage bootstrap, and TCB boundaries.
- [`standard-library.md`](standard-library.md) defines the layered standard
  library (`std.core.*`, `std.io`, `std.os`) and hosted byte-output functions.
- [`formatter.md`](formatter.md) defines formatting behavior and its CLI.
- [`lsp.md`](lsp.md) documents the JSON-RPC language server and its exact
  capabilities.
- [`../tools/vscode-rhenium/README.md`](../tools/vscode-rhenium/README.md)
  documents the `.rhn` VS Code extension.
- [`tooling.md`](tooling.md) lists build, test, run, and package targets.
  correctness/editor audit, regression evidence and remaining qualification.
- [`../examples/README.md`](../examples/README.md) indexes the
  executable example corpus.

The language reference and grammar describe accepted syntax, not a roadmap.
Deliberately unavailable operations are documented as compiler restrictions in
the relevant semantic section. Foreign exports and `rhenium-c-import` C API
imports are both implemented and documented in their respective guides.
