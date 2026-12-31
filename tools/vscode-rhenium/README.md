# Rhenium VS Code Extension

Zero-dependency Visual Studio Code support for Rhenium (`.rhn`) files backed by `rhenium-lsp` and a Rhenium TextMate grammar.

## Features

- Syntax highlighting for Rhenium source, contracts (`requires`, `ensures`, `invariant`, `decreases`, `spec`, `lemma`), `secret` types, SIMD types, and `export c` / `export c++`
- Live lexer, parser, type-checker, and asynchronous proof diagnostics with counterexamples
- Completion (including receiver-typed `.` completions and `.rhi` imported symbols), hover with full contracts and `///` doc comments, go to definition, references, and same-document rename
- Hierarchical document symbols
- Canonical formatting via `rhenium-fmt` rules with configurable line length

## Requirements

Install `rhenium-lsp` from a [Rhenium release](https://github.com/rhenium-lang/rhenium/releases) or build it from source with GNU Make (`make`), and ensure `rhenium-lsp` is on your `PATH` (or configure `rhenium.serverPath`).

## Installation

Install from the Visual Studio Code Marketplace or Open VSX (`rhenium-lang.rhenium`), or install a local `.vsix` package:

```bash
code --install-extension rhenium-0.1.0.vsix
```

## Settings

```json
{
  "rhenium.serverPath": "",
  "rhenium.serverArgs": [],
  "rhenium.trace": "off",
  "rhenium.format.lineLength": 120
}
```

## Development & Testing

```bash
# Run unit tests (Node.js >= 18, zero npm dependencies)
node test/extension.test.js

# Launch in an Extension Development Host
code --extensionDevelopmentPath="$PWD" ../..

# Package a .vsix
npx @vscode/vsce package --no-dependencies
```

## License

Dual-licensed under Apache-2.0 OR MIT.
