# Formatter

Primary files:

- `include/CodeFormatter.h`
- `src/rhenium-fmt.cpp`

## Overview

Rhenium formatter is AST-based:

1. parse source into AST
2. emit canonical formatting from AST

This means it is syntax-aware, not text-edit based.

## CLI: `rhenium_fmt`

Build/run:

- `rhenium-fmt <args>`

Options:

- `--help`, `-h`
- `--dry-run`, `-n`
- `--inplace`, `-i`
- `--files=<filelist>`
- `--output-replacements-json` (currently accepted flag; output remains full formatted text flow)
- `--line-length=<n>` or `--line-length <n>` (default `120`)

Input style:

- pass files directly as arguments
- or pass file list via `--files=...` (one filename per line)

## Formatting Rules

Core style behavior:

- 4-space indentation.
- line-length-aware wrapping (`m_maxLineLength`).
- preserve/emit explicit `elif` chains (no `else: if` rewrite).
- keep augmented assignments (`+=`, etc.) as augmented operators.
- preserve tuple semantics in binary expressions (avoid extra tuple parens).
- format inline comments with two spaces before `#` when attached inline.
- ensure at least one space after `#` for standalone comment node output.

Multiline behavior:

- call args, tuple/list/dict elements, load args, and def parameters wrap when width exceeds max or comments force multiline.
- multiline tuple/call/load parameter lists emit trailing commas.

## Load Formatting

`load(...)` is kept single-line if under width threshold, otherwise rewritten as multiline block with trailing commas.

## Style Examples (Before/After)

### Multiline `load(...)` with trailing commas

Before:

```starlark
load("system-llvm", "CcInfo", "ObjectArtifact", "SharedLibraryInfo",)
```

After:

```starlark
load(
    "system-llvm",
    "CcInfo",
    "ObjectArtifact",
    "SharedLibraryInfo",
)
```

### Call wrapping at configured line length

Before:

```starlark
dep_include_dirs, dep_headers, dep_archives, dep_shared_libs, dep_link_flags, dep_compile_flags, dep_uses_cxx = _gather_dep_info(ctx.attrs.deps)
```

After (line-length aware, wrapped):

```starlark
dep_include_dirs, dep_headers, dep_archives, dep_shared_libs, dep_link_flags, dep_compile_flags, dep_uses_cxx = _gather_dep_info(
    ctx.attrs.deps,
)
```

### Trailing commas in multiline tuple/call

Before:

```starlark
values = (
    a,
    b
)
result = fn(
    x,
    y
)
```

After:

```starlark
values = (
    a,
    b,
)
result = fn(
    x,
    y,
)
```

### Inline comment spacing normalization

Before:

```starlark
x = 1#note
y = 2    #ok
```

After:

```starlark
x = 1  # note
y = 2  # ok
```

## Formatter Limits / Notes

- Formatting command exits with parse error if source is unsupported by parser.
- LSP formatting endpoint currently always uses line length `120`.
- Formatter is AST round-trip oriented; lexical trivia outside represented AST may be normalized.

## Non-goals and Caveats

Rhenium formatter is intentionally AST-normalizing, not token-preserving.

Non-goals:

- preserving exact original whitespace layout when AST-equivalent normalized output is preferred.
- preserving all trivia placement exactly as typed.
- acting as a no-op text rewriter for syntactically unusual but equivalent forms.

Caveats:

- comments are preserved where represented by parser nodes, but exact placement around rewritten multiline structures can change.
- formatting can rewrite expression layout to satisfy line length and canonical structure rules.
- output may differ from input even when semantics are unchanged; this is expected behavior.
