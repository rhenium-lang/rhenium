# Rhenium formatter

`rhenium-fmt` is the canonical formatter for `.rhn` files. It uses the same
lexer, token kinds, AST, parser, source spans, and diagnostic renderer as the
compiler. Formatting is syntax-gated but not type-gated: a syntactically valid
file can be formatted while its type or proof errors are still being edited.

## Commands

Print one formatted file:

```bash
rhenium-fmt program.rhn
```

Read from standard input:

```bash
rhenium-fmt -
```

Replace files atomically:

```bash
rhenium-fmt --in-place first.rhn $PWD/second.rhn
```

Check formatting without writing:

```bash
rhenium-fmt --check first.rhn $PWD/second.rhn
```

Read additional paths from a file, one complete path per line:

```bash
rhenium-fmt --check --files sources.txt
```

Spaces in paths are preserved. Empty lines are ignored. `--` ends option
parsing, and `--line-length N` changes the preferred width from its default of
120 columns.

## Modes and exit status

- Default mode accepts exactly one input and writes formatted text to stdout.
- `--in-place` accepts multiple files, writes a same-directory temporary file,
  preserves permission bits, and atomically renames it over the source.
- `--check` accepts multiple inputs, writes nothing, and reports each file that
  differs.
- `--in-place` and `--check` are mutually exclusive. Standard input cannot be
  used in place and may occur only once.

Exit status is `0` for success, `1` for malformed source, I/O failure, or a
check that found changes, and `2` for invalid command-line usage.

## Canonical layout

The formatter applies four-space block indentation and emits a final newline.
It normalizes:

- spacing between declaration types and names while preserving postfix type
  composition such as `u8*[64] table` and `u8[64]* block`;
- spaces around binary, conditional, and assignment operators;
- compact unary operators such as `-value`, `~mask`, `&object`, and `*pointer`;
- floating literals, exponents, digit separators, and exact-width suffixes as
  atomic tokens;
- one space after commas and colons where they are not line-broken;
- braces and semicolon-terminated statements onto stable lines;
- every function contract clause (`requires`, `ensures`, `modifies`, `reads`,
  `decreases`, `stack_limit`) onto its own line, with the function body
  brace on the line after the final contract;
- C-style `for` separators within one header, wrapping the clauses only when
  the configured line length requires it;
- labels onto their own indented lines and `goto` as an ordinary simple
  statement;
- lexical `wrapping { ... }` regions as ordinary nested blocks;
- long parenthesized parameter and argument groups into one item per line, in
  the same open-group/item/close-group shape used by Black; a function body
  brace follows a vertically wrapped parameter list on its own line;
- lookup-table entries, ranges, match arms, and control-flow headers.

Leading line and block comments are retained as source-backed lexer trivia and
placed at a stable indentation. The formatter consumes the lexer incrementally;
it does not build or retain a token buffer. Formatting the formatter's output
again produces identical text for the tested language surface.

If lexing or parsing fails, no rewrite occurs. The formatter prints the same
file/line/source/caret diagnostic form as `rheniumc`, so an in-place request
cannot replace malformed input with a partial rendering.

## Library and LSP use

The formatter library (`Formatter.h`) exposes:

```cpp
std::string Formatter::Format(
    std::string_view source,
    const Module& module,
    unsigned max_line_length = 120
) const;
```

The command-line adapter is separately testable through `RunFormatterCLI`.
The language server calls the same `Formatter`; its custom
`rheniumLineLength` option is clamped to 40–400 columns.
