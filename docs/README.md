# Rhenium documentation

Rhenium began as a literal the streaming frontend copy and now has a native `.rhn` compiler.
The bytecode generator, VM, dynamic runtime, runner, and REPL have been removed
from this tree; `projects/the streaming frontend` remains the historical implementation.

## Native Rhenium (authoritative)

- [`language.md`](language.md) — exact-width language and canonical syntax.
- [`../grammar.md`](../grammar.md) — parser grammar, including postfix types.
- [`proofs.md`](proofs.md) — type checker, `requires`, guards, invariants, and
  the mandatory proof gate.
- [`standard_library.md`](standard_library.md) — hosted stdout/stderr byte
  output and the current `print`/`eprint` surface.
- [`compiler.md`](compiler.md) — native frontend, LLVM lowering, packaging, and
  migration boundaries.
- [`../examples/native/README.md`](../examples/native/README.md) — ten programs
  compiled, linked, and executed by the test suite.
  the streaming frontend and other toolchainsScript, and what was intentionally left behind.

Code and automated tests are the source of truth when implementation-status
details change.

## Editor tooling

- [`formatter.md`](formatter.md)
- [`lsp.md`](lsp.md)
- [`tooling.md`](tooling.md)

The formatter and LSP dispatch `.rhn` documents through the native frontend.
They also retain parser/checker support for Starlark documents because the same
server is used by repository build-file tooling. That auxiliary support has no
execution engine and is not part of Rhenium language semantics.

## Auxiliary Starlark references

These copied documents describe the editor-oriented Starlark path and do not
define native `.rhn` semantics:

- `type_checker.md`
- `builtins.md`
