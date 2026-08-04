# Rhenium documentation

Rhenium is migrating from a literal the streaming frontend copy to the native `.rhn`
language. Documentation is split deliberately so the copied implementation
remains usable as a regression baseline without being mistaken for the new
language.

## Native Rhenium (authoritative)

- [`language.md`](language.md) — exact-width language and canonical syntax.
- [`../grammar.md`](../grammar.md) — parser grammar, including postfix types.
- [`proofs.md`](proofs.md) — type checker, `requires`, guards, invariants, and
  the mandatory proof gate.
- [`compiler.md`](compiler.md) — native frontend, LLVM lowering, packaging, and
  migration boundaries.
- [`../examples/native/README.md`](../examples/native/README.md) — ten programs
  compiled, linked, and executed by the test suite.
  the streaming frontend and other toolchainsScript, and what was intentionally left behind.

Code and automated tests are the source of truth when implementation-status
details change.

## Shared tooling during migration

- [`formatter.md`](formatter.md)
- [`lsp.md`](lsp.md)
- [`tooling.md`](tooling.md)

The formatter and LSP dispatch `.rhn` documents through the native frontend;
their copied `.sea`/Starlark behavior remains available until migration gates
permit its removal.

## Frontend notes

The following copied documents describe the inherited dynamic AST, bytecode
VM, embedding API, and editor-oriented Starlark checker. They are retained as
historical/migration references and do not define native `.rhn` semantics:

- `design.md`
- `runtime_vm.md`
- `embedding_api.md`
- `type_checker.md`
- `builtins.md`
- the dated audit and coverage documents

Native compiler targets do not depend on the inherited VM/runtime layer.
