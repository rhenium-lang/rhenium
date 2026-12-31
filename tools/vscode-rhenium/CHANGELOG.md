# Changelog

All notable changes to the Rhenium VS Code extension are documented in this file.

## [0.1.0]

Initial public release of Rhenium Language Support (`rhenium-lang.rhenium`).

### Added

- Language registration and editor configuration for Rhenium (`.rhn`) files, including line/block comments, bracket matching, auto-closing pairs, indentation rules, and region folding markers.
- TextMate syntax highlighting for Rhenium source, verification contracts (`requires`, `ensures`, `invariant`, `decreases`, `reads`, `modifies`, `spec`, `lemma`, `forall`, `old`, `result`), constant-time qualifiers (`secret`, `declassify`), ownership and safety keywords (`consume`, `defer`, `noalias`, `out`, `must_use`, `wrapping`, `unsafe`), `target_feature`, `cfg`, `export c` / `export c++`, fixed-width integer and floating-point types, C FFI aliases, and portable SIMD vector and mask types.
- Zero-dependency Language Server Protocol (LSP) client backed by `rhenium-lsp` with live lexer, parser, type-checker, and asynchronous proof diagnostics.
- Code completion (including `.` receiver-typed completions), hover with contracts and `///` doc comments, go to definition, find references, prepare/apply rename, hierarchical document symbols, and formatting via `rhenium-fmt` rules.
- Extension commands (`Rhenium: Show Language Server Output`, `Rhenium: Restart Language Server`, `Rhenium: Treat Current File as Rhenium`) and configuration settings (`rhenium.serverPath`, `rhenium.serverArgs`, `rhenium.trace`, `rhenium.format.lineLength`).
