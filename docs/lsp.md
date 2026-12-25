# Rhenium language server

`rhenium-lsp` is a stdio JSON-RPC language server for `.rhn` source. It uses
the compiler's lexer, AST, parser, type checker, prover, formatter, literal
rules, hosted declarations, and diagnostic phases directly.

Start it with:

```bash
run rhenium_lsp
```

The repo-local [VS Code extension](../../../tools/vscode-rhenium/README.md)
connects this protocol surface to `.rhn` documents and prefers the server
installed on `PATH` (or configured via `rhenium.serverPath`). Building
that target does not install it; see [tooling.md](tooling.md) for install and
same-version reinstall commands.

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
workspace-wide indexing.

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

Proof analysis runs synchronously for every full-document `didOpen` and
`didChange` snapshot. Proof failures therefore use the same exact compiler span
as command-line diagnostics and are published as error-severity underlines; the
diagnostic message includes the failed obligation and its remediation detail.
Publications carry the source version, allowing clients to discard results from
an older edit during rapid typing.

This includes runtime-array obligations. While editing `var u64[count] values;`,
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

The symbol index records functions, globals, enums and enum cases, parameters,
local bindings, range-`for` variables, C-style `for` initializer bindings, and
function-local labels. Declaration
name spans are stored separately from whole declarations, allowing document
symbols, selections, hover ranges, definition locations, and rename
preparation to underline the identifier itself. A `goto` reference resolves to
its label even when the target appears later in the function.
Names inside runtime array extents are ordinary expression references: hover,
definition, references, and rename resolve `count` in `u8[count]` to the same
parameter or local identity used elsewhere.

Resolution follows lexical scope and declaration order. References and rename
are tied to the resolved symbol identity, so two equal spellings in different
scopes are not conflated. Current definition/reference/rename operations are
same-document operations; rename returns one `WorkspaceEdit` entry for that
document. Invalid identifiers and hosted/type builtins cannot be renamed.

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

Internal message delivery transfers owned JSON values. `LspSession::HandleMessage`
moves its collected message array into serialization and releases it on return.
It no longer deep-copies two response trees or retains the last tree until the next
request. The public API still returns one owning string containing an array of
responses/notifications. Framed stdio delivery consumes messages synchronously.
No borrowed message escapes its callback, and the session remains thread-confined.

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
