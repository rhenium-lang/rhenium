# Language Server (LSP)

Primary file:

- `src/rhenium-lsp.cpp`

Build split:

- `rhenium_lsp_lib` builds the server implementation and
  exposes `src/rhenium_lsp_api.h`.
- `rhenium_lsp` is a small main wrapper with crash handling
  enabled through `backward_cpp`.
- `lsp_server_test` links `rhenium_lsp_lib`; it does not
  include the server `.cpp` directly.

Installed layout:

- the Rhenium RPM installs the server at `rhenium-lsp`.
- the bk VS Code extension prefers that installed server before falling back to
  an auto-built `rhenium_lsp`.
- builtin stubs are installed under `/usr/local` and are also searched
  from the repository checkout during local development.
- the same source stubs are embedded as base64 in
  `src/generated/builtin_stubs_base64.h` for static/WASM deployments where a
  filesystem stub bundle is not available.

## Supported LSP Methods

Implemented request/notification surface:

- `initialize`
- `shutdown`
- `exit`
- `textDocument/didOpen`
- `textDocument/didChange` (full text sync)
- `textDocument/didClose`
- `textDocument/formatting`
- `textDocument/definition`
- `textDocument/hover`
- `textDocument/references`
- `textDocument/prepareRename`
- `textDocument/rename`
- `textDocument/codeAction`
- `textDocument/completion`

Advertised capabilities include formatting, definition, hover, references,
rename with prepare support, quick-fix code actions, and completion.

## Workspace and Cell Resolution

Initialization:

- detects repo root by walking upward until `.buckconfig`.
- loads `[cells]` from `.buckconfig`.
- always registers `root` cell for repo root.

`load(...)` path resolver supports:

- `@cell//pkg:file`
- `//pkg:file`
- absolute paths
- relative module paths from current file directory

This is used for symbol resolution and diagnostics across loaded modules.

## Troubleshooting

### Workspace root requirements

- open the repository root as VSCode workspace root.
- ensure `.buckconfig` exists at workspace root.
- ensure `.buckconfig` has `[cells]` entries expected by your `load(...)` statements.

If root/cells are wrong, cross-file definition/hover may fail even if single-file parsing works.

### Typical failure modes

- bad `load(...)` target syntax for resolver form in use (`@cell//pkg:file` vs `//pkg:file` vs relative path).
- missing or moved loaded file (resolver cannot read module).
- parse errors in transitive loaded files causing diagnostic cascades.
- opening a subdirectory instead of repo root, so cell aliases are unavailable.

### Logging tips

- run/build LSP with build target:
  `make`
- use VSCode Output panel for language client/server logs.
- when debugging protocol flow, inspect raw JSON-RPC framing (`Content-Length` headers + payload).
- for crash triage, run server directly in terminal with stdio-driven repro payloads to isolate offending request.

## Symbol Services

Definition/hover/references/completion use:

- AST-based top-level definition collection.
- lexical scope scanning at cursor offset.
- token-aware locations from lexer token spans.
- import resolution through `load(...)` and exported symbol lookup.
- runtime builtin metadata from `Rhenium::Module::GlobalSymbols()`.
- Rhenium type-checker inference for hover type text and type diagnostics.
- source comment blocks immediately preceding variable/function definitions.

Language constants (`True`, `False`, `None`) are recognized from token type.

## Diagnostics Model

Diagnostics include:

- parser errors (with parsed location when available)
- semantic checks:
  undefined symbols, unresolved module loads, missing imported symbols
- type-checker checks:
  assignment mismatches, return mismatches, call argument errors, collection
  annotation errors, and related Starlark-compatible type diagnostics

Structured diagnostic codes are emitted for semantic load failures:

- `SL1001`: unresolved/unreadable loaded module
- `SL1002`: loaded module does not export the requested symbol

Cross-file behavior:

- server computes a closure from open files through recursive `load(...)`.
- diagnostics are published for files in this closure, including unopened loaded files.

Caps:

- max diagnostics per document: `4096`
- max diagnostic message size: `2048` bytes
- max published docs per pass: `512`

## Safety and Robustness Notes

- message parser handles `Content-Length` case-insensitively.
- LSP payload size guard: up to 16 MiB per message.
- token ownership is maintained so token spans remain valid while producing locations/references.
- edit-producing features share existing structural data:
  - rename uses the same resolved-symbol identity path as references.
  - unresolved-load quick fixes use lexer tokens and module/export resolution,
    not diagnostic message parsing.
- unsupported edit requests return empty/null LSP results rather than guessing.

## Edit Features

Rename support is deliberately conservative:

- only same-file symbols are renamed.
- builtins, language constants, types, members, and imported symbols are rejected.
- edits are generated from the same resolved-symbol/reference traversal used by
  `textDocument/references`.

Imported symbol rename is not attempted yet because a correct implementation must
also update `load(..., "symbol")` strings and possibly aliases.

Code action support currently exposes one quick fix:

- remove the full `load(...)` statement line for an unresolved module load.

The quick fix uses the same unresolved-load condition as diagnostics: a module is
actionable when path resolution fails, or when the resolved file cannot provide
exports.

## Test Coverage

`lsp_server_test` is the regression suite for server
behavior. It covers:

- capability advertisement for formatting, definition, hover, references,
  completion, rename, and quick fixes.
- `load(...)` module/symbol definition and hover behavior.
- hover signatures, type text, builtin docs, record constructors, and leading
  source-comment documentation.
- reference traversal and conservative same-file rename workspace edits.
- unresolved-load diagnostics with stable diagnostic code `SL1001`.
- unresolved-load quick-fix workspace edits.
- parser, semantic, and type-checker diagnostics, including diagnostic caps.

Extension-side stdio/client plumbing is covered by
`//tools/vscode-bk:extension_test`; that fake-server test verifies conversion
between VS Code objects and LSP JSON for diagnostics, hover, definition,
references, rename, code actions, and formatting.

Recommended validation after LSP or extension changes:

```bash
node --check tools/vscode-bk/extension.js
python3 -m json.tool tools/vscode-bk/package.json >/dev/null
make test
make test //tools/vscode-bk:extension_test
make //tools/vscode-bk:bk_vsix rhenium_lsp rhenium_rpm --show-output
```

## Current Limitations

- formatting request uses fixed line length 120 (no per-client formatting options yet).
- semantic symbol diagnostics are scope-based, and type diagnostics use the
  Rhenium type checker. The type checker is useful for annotated Starlark, but
  it is still conservative and does not execute modules. See
  `docs/type_checker.md` for architecture and extension
  guidance.
- scope precision is lexical/AST-based and best-effort; it is not a full control-flow or type-aware symbol resolver.
- cross-file resolution depends on successful `load(...)` parsing/resolution and does not execute modules.

## Feature Limitations (Definition/Hover/References)

Precision boundaries to expect:

- local shadowing is handled in common patterns, but complex dynamic flow is not modeled.
- symbol meaning is parse/AST-based; runtime rebinding side effects across execution paths are not simulated.
- hover details come from registered symbol metadata, syntax context, and
  `TypeChecker::InferredType`, not from runtime evaluation.
- new hover type inference should generally be added to `TypeChecker` or its
  builtin/context inputs, not as LSP-local special cases.
- builtin docs and signatures should be edited in `stubs/*.bzl`;
  regenerate `src/generated/builtin_stubs_base64.h` after changing those stubs.
