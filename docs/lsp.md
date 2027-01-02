# Rhenium language server

`rhenium-lsp` is a stdio JSON-RPC language server for `.rhn` source. It uses
the compiler's lexer, AST, parser, type checker, prover, formatter, literal
rules, hosted declarations, and diagnostic phases directly.

Start it with:

```bash
rhenium-lsp
```

The repo-local [VS Code extension](../tools/vscode-rhenium/README.md)
connects this protocol surface to `.rhn` documents and prefers the server
installed on `PATH` (or configured via `rhenium.serverPath`). Building `rhenium-lsp` does not install it into your `PATH`; see
[building.md](building.md) for `make install` commands.

The executable speaks framed LSP messages on stdin/stdout. Logs and protocol
payloads are never mixed.

## Advertised capabilities

The server advertises only handlers it implements:

- UTF-16 positions;
- full-document open/change/close synchronization;
- document formatting;
- hierarchical document symbols;
- hover;
- definition;
- references;
- prepare-rename and rename;
- completion, with `.` as a trigger character.

It does not advertise incremental edits, code actions, semantic tokens, or
background workspace-wide indexing (cross-file module imports are resolved on
demand from `.rhi` interfaces and sibling `.rhn` files).

## Document analysis

Every open or changed document is rebuilt as one coherent snapshot:

```text
text -> streaming lexer/parser -> AST -> semantic model -> VerificationIR
     -> IR verification/proof diagnostics -> symbol index
```

Tokens are transient source views. A document does not retain a duplicate
source string or a token array after parsing.

Lexer/parser errors stop semantic analysis. Type errors stop proof analysis.
All available diagnostics are published in source order and labeled with their
phase (`lexer`, `parser`, `type`, or `proof`). Closing a document removes its
snapshot and publishes an empty diagnostic list.

Proof analysis runs asynchronously on a dedicated background worker in
`rhenium-lsp` (`RunLspServer` and `LspSession(true)`):

1. On `didOpen` or `didChange`, the foreground thread runs the streaming lexer,
   parser, `TypeChecker`, `SymbolIndex`, and `BuildVerificationIR` synchronously
   (typically `< 1 ms`) and immediately publishes parse/type diagnostics.
2. Any queued or in-flight proof job for that document URI is cancelled via its
   per-version atomic cancellation flag, so stale edits never publish outdated
   diagnostics.
3. The background worker proves the immutable `VerificationModule` snapshot
   using a per-document `FunctionProofCache` (keyed by structural IR + opaque
   `ensures` contract fingerprints, independent of source line shifts), a
   session-wide VC `ProofCache`, and up to 4 worker threads (configurable via
   `--threads=N` or `initializationOptions.maxThreads`). When the client
   advertises `window.workDoneProgress`, `rhenium-lsp` emits `$/progress`
   begin/end notifications while background proving runs. Editing a single
   function body re-proves only that function—and editing a callee with
   explicit `ensures` without changing its contract invalidates zero callers—
   keeping single-function re-verification well under 50 ms (~1–2 ms in
   optimized builds).
4. Multi-module imports are resolved automatically from `.rhi` interfaces
   (via CLI `-I` / `--module-path` flags, `initializationOptions.modulePaths`,
   workspace roots, and sibling `ifaces/` directories) with a bounded sibling /
   workspace `.rhn` source fallback when `.rhi` artifacts are not built yet
   (synthesizing the exact `pub`-only contract interface in memory). Hover and
   Go-to-Definition resolve both local declarations and cross-file imported
   modules, functions (with full rendered `requires`/`ensures`/`modifies`/
   `reads`/`decreases`/`stack_limit` contracts), structs, fields, enums,
   unions, type aliases, and globals. Compile-time flags can be passed via
   `--cfg` / `-D` or `initializationOptions.cfgFlags`, and `.` completion
   inspects the receiver type (struct fields, slice `.len`, integer
   `.min`/`.max`, enum/union variants, and imported module exports).
5. Proof diagnostics use the exact same compiler spans, explanations, and
   verified concrete counterexamples as command-line diagnostics. When
   available, `Diagnostic.data` carries structured `{obligation, counterexample,
   suggestion}` fields in addition to the human-readable `message`.

For deterministic single-turn unit tests, default `LspSession()` runs the same
incremental per-function cache synchronously; `LspSession(true)` exposes
`WaitForIdle()`, `DrainAsyncMessages()`, and `ProofStats()` for testing async
publication and cancellation directly.

This includes runtime-array obligations. While editing `u64[count] values;`,
an unbounded `usize count` is underlined at the extent until a contract or
reaching `if` proves that the allocation byte count fits `usize`.

Contextual integer-literal failures are also immediate type diagnostics. For
example, `return 256;` in a function returning `u8` underlines `256` because it
does not fit, while a standalone `1 + 2;` underlines the whole expression
because no concrete integer context exists. The language server uses the same
AST specialization as command-line compilation; it does not guess a separate
editor-only literal type.

LSP locations are computed from byte-based compiler spans with explicit UTF-8
to UTF-16 conversion. Astral Unicode characters therefore occupy two LSP
character units, while the compiler continues to preserve byte-exact source
offsets. Positions clamp to line content, excluding CRLF/LF, and never split a
valid code point. Malformed UTF-8 advances one byte/replacement unit at a time
in position mapping; this does not add source validation to the language.
Empty compiler spans, including end-of-file errors, remain empty protocol ranges.

To keep responses bounded, one publication contains at most 256 diagnostics
and each message is limited to 2048 bytes.

## Symbols and navigation

The symbol index records functions, structs and fields, unions and variants,
enums and enum cases, type aliases, globals, parameters, local bindings,
range-`for` variables, C-style `for` initializer bindings, `///` doc comments,
and function-local labels. Declaration
name spans are stored separately from whole declarations, allowing document
symbols, selections, hover ranges, definition locations, and rename
preparation to underline the identifier itself. A `goto` reference resolves to
its label even when the target appears later in the function.
Names inside runtime array extents are ordinary expression references: hover,
definition, references, and rename resolve `count` in `u8[count]` to the same
parameter or local identity used elsewhere.

Resolution follows lexical scope and declaration order. References and rename
are tied to the resolved symbol identity, so two equal spellings in different
scopes are not conflated. Hover and Go-to-Definition resolve both local declarations and imported
`.rhi`/`.rhidoc`/sibling `.rhn` symbols; references and public-symbol rename
resolve within the active document and across open caller documents (closed
workspace files on disk are not indexed; rename returns a `WorkspaceEdit`
covering all affected open documents). Invalid identifiers and hosted/type builtins cannot be renamed.

Hover reports exact declarations and types for source symbols. It also covers
the canonical hosted functions, `bool`, `void`, `usize`, `isize`,
`float16`/`float32`/`float64`/`float128`, and valid `uN`/`iN` type names.
Completion combines visible lexical declarations, hosted functions, builtin
types, and language keywords without exposing names declared later in the same
scope.

## Incomplete-edit completion

When normal parsing reports syntax errors, completion may use the parser's retained
partial AST for a temporary declaration index. It does not reparse a copied source,
execute code, type-check the partial tree, or run the prover. Parameters, preceding
locals and module declarations can remain available through missing expressions,
unfinished calls/ranges, a trailing member separator and missing block closers.
Inner declarations take precedence over equal outer names in both normal and
recovered completion.

Recovery borrows the current snapshot only for one request. Lexing the prefix
identifies active scopes and rejects edits inside comments or unfinished quoted
literals. Only scopes whose opening brace is still active at the cursor can extend
to that cursor, including trailing whitespace at EOF. The extension belongs to the
temporary index; stored AST spans and text never change. Parser placeholder names
are excluded. Published diagnostics, formatting acceptance, definitions and rename
continue to use the authoritative document analysis.

Additional recovery is limited to 1 MiB of source, 16,384 prefix lexer steps,
64 open delimiters, 16,384 AST traversal steps (including nullable child slots),
and AST traversal depth 64. Actual AST depth is checked, so flat operator chains
cannot bypass the recursion guard. Exceeding a bound, malformed prefix delimiters
or prefix lexical errors leaves the existing builtin/keyword fallback. Syntax-error
completion results set `isIncomplete`, whether recovery succeeds or falls back.
These limits do not cap ordinary document parsing, type checking or proof work;
they are not a process memory or wall-time budget.

The temporary index is released before completion returns. There is no retained
recovery cache or new document field. Repeated requests recompute recovery; future
caching needs explicit revision/ownership and memory measurements.

## Owning protocol messages

Internal message delivery transfers owned JSON values under a wire mutex so
foreground responses and background proof publications never interleave.
`LspSession::HandleMessage` separates synchronous responses from background
notifications (`DrainAsyncMessages()`), moving each vector directly into JSON
serialization and releasing it on return. `shutdown` and `~LspServer` cancel
pending proof jobs and join the worker thread cleanly before exit.

## Formatting

Formatting requires a valid token stream and AST but does not require successful
type checking or proof. The server returns one whole-document edit only when
the canonical formatter changes the text. Syntax-invalid documents receive no
formatting edits.

The optional `rheniumLineLength` formatting setting defaults to 120 and is
clamped to 40–400.

## Protocol behavior

The server implements the normal `initialize`, `initialized`, `shutdown`, and
`exit` lifecycle. Unknown requests receive JSON-RPC `-32601`; malformed request
objects receive `-32600`; invalid parameters receive `-32602`; parse failures
receive `-32700`. Unknown notifications remain silent as required by JSON-RPC.

Header names are matched case-insensitively. Frames larger than 16 MiB are
discarded and reported as invalid input. File URIs are percent-decoded for disk
access and generated URIs percent-encode reserved path characters.

For unit tests and embeddings, `LspSession::HandleMessage` accepts one raw
JSON-RPC payload and returns a JSON array containing every response and
notification it emitted. `RunLspServer(std::istream&, std::ostream&)` exposes
the framed transport without requiring process pipes.
