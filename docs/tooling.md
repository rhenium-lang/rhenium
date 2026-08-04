# Tooling and Workflows

## Build Targets

Main library:

- `rhenium`

Binaries:

- `rhenium_fmt`
- `rhenium_repl`
- `rhenium_run`
- `rhenium_lsp`
- `rhenium_lsp_lib`
- `rhenium_rpm`

Examples:

- `vec_example`
- `end2end_example`
- additional example binaries under `examples/`

## Common Commands

Build:

- `make`
- `make`
- `make`

Run:

- REPL:
  `run rhenium_repl`
- Script runner:
  `rhenium-run examples/demo.sea`
- Formatter:
  `rhenium-fmt --inplace <file>`

Tests:

- all Rhenium tests:
  `make test`
- LSP-only tests:
  `make test`
- type-checker-only tests:
  `make test`

## RPM

`rhenium_rpm` packages the tool bundle as:

- `rhenium-lsp`
- `rhenium-fmt`
- `rhenium-run`
- `rhenium-repl`

The package owns `/usr/local` and `/usr/local`, has no config files or
systemd units, and requires `system-runtime-linux-x86_64`.

## Real-World Formatter Test

Example command:

- `rhenium-fmt "$(pwd)/build_defs/cc/internal/impl.bzl" > /tmp/impl.formatted.bzl`

Then inspect:

- `diff -u build_defs/cc/internal/impl.bzl /tmp/impl.formatted.bzl`

## LSP + VSCode Practical Notes

- LSP server binary path can be obtained with:
  `make`
- Installable server path from the RPM:
  `rhenium-lsp`
- run server in stdio mode (default main).
- workspace should contain `.buckconfig` so cell resolution works.
- repo-local VS Code extension:
  `tools/vscode-bk`

## Example Scripts

Runtime `load` example files:

- `examples/demo.sea`
- `examples/math_utils.sea`

Run with:

- `run rhenium_run`

## REPL Behavior and Limitations

`rhenium_repl` currently uses a single-line read/eval loop:

- each submitted line is parsed/executed as a standalone unit.
- multiline block UX is not implemented (`def`, `if`, `for`, `while` blocks cannot be entered interactively across multiple prompts).
- use `rhenium_run` for realistic multi-line/module workflows.

Practical usage:

- quick expression checks and small assignments work well.
- for anything block-structured, place code in a `.sea`/`.bzl` file and run via:
  `rhenium-run <path>`.

## Feature-to-Test Map

This is the fastest map from feature area to the validating test targets/files.

Parser and lexer:

- `tests/ExampleLexer_test.cpp`
  tokenization, inline comments, escaped string quotes.
- `tests/ExampleParser_test.cpp`
  baseline parse on sample input.
- `tests/ParserSemantics_test.cpp`
  precedence, annotations, multiline `load`, comprehension grammar, formatter-preservation checks.

VM and runtime execution:

- `tests/ExampleProgram_test.cpp`
  end-to-end bytecode run sanity.
- `tests/ProgramContainers_test.cpp`
  list/tuple/dict/subscript behavior, negative index wrapping.
- `tests/ProgramLanguageFeatures_test.cpp`
  loops, comprehensions, functions/defaults/kwargs, slicing, `load`.
- `tests/StackConversions_test.cpp`
  stack conversion/error paths used by VM/binder boundary.

Embedding/module API:

- `tests/ModuleApi_test.cpp`
  `Module::def`, builtins, record semantics, signature metadata.
- `tests/VecExample_test.cpp`
  class/type binding and overloaded operator behavior.
- `tests/ExampleLarkC_API_test.cpp`
  C API baseline behavior.

LSP:

- `tests/RheniumLsp_test.cpp`
  initialize/capabilities, definition/hover/references/completion, cross-file `load` resolution, diagnostics publication/caps.

Type checker:

- `tests/TypeChecker_test.cpp`
  assignment/return/call checking, collection annotations, dotted annotations,
  and Starlark-compatible flow checks backported from the streaming frontend.

Formatting and integrated workflow:

- `tests/ParserSemantics_test.cpp`
  formatter stability around annotations/tuple expressions/comments.
- `tests/ExampleEnd2End_test.cpp`
  parse -> format -> execute workflow sanity.
