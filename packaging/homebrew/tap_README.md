# Rhenium Homebrew Tap (`rhenium-lang/homebrew-tap`)

Official Homebrew tap for the [Rhenium](https://rhenium-lang.org) programming language toolchain.

## Install

```bash
brew install rhenium-lang/tap/rhenium
```

Installing by the fully qualified name `rhenium-lang/tap/rhenium` works out of the box on Homebrew 6.0+ Tap Trust (it trusts only this formula without trusting the entire tap).

If you prefer tapping the repository first and installing by short name (`brew install rhenium`), grant explicit trust to the tap on Homebrew 6.0+:

```bash
brew tap rhenium-lang/tap
brew trust rhenium-lang/tap
brew install rhenium
```

Upgrade to a new release:

```bash
brew update
brew upgrade rhenium-lang/tap/rhenium
```

## Verify the Installation

```bash
rheniumc --version
```

Prove a snippet, replay its offline certificate with the standalone TCB checker, and compile an executable:

```bash
cat <<'EOF' > safe_add.rhn
module demo;
u64 safe_add(u64 a, u64 b)
requires a <= 1000
requires b <= 1000
ensures result == a + b
{
    return a + b;
}

i32 main() {
    assert safe_add(20, 22) == 42;
    return 0;
}
EOF

rheniumc --check --emit-certificate=safe_add.rhcert safe_add.rhn
rhenium-verify-cert safe_add.rhcert
rheniumc -O2 safe_add.rhn -o safe_add && ./safe_add
```

## Supported Platforms

Prebuilt `STATIC_LLVM=1` archives (statically linked LLVM — LLVM 20 on macOS arm64, LLVM 22 on Linux — and built-in verified SMT solver; no external LLVM or Z3/cvc5 installation required; macOS arm64 binaries are signed with Apple Developer ID and notarized):

| Platform | Architecture | Minimum OS | Status |
| --- | --- | --- | --- |
| macOS | Apple Silicon (`arm64`) | macOS 15 Sequoia | Prebuilt binary (signed & notarized) |
| Linux (Homebrew on Linux) | x86-64 (`x86_64`) | glibc 2.28+ (`manylinux_2_28`: Ubuntu 20.04+, Debian 11+, EL8+) | Prebuilt binary |
| Linux (Homebrew on Linux) | AArch64 (`aarch64`) | glibc 2.28+ (`manylinux_2_28`: Ubuntu 20.04+, Debian 11+, EL8+) | Prebuilt binary |
| macOS | Intel (`x86_64`) | — | [Build from source](https://github.com/rhenium-lang/rhenium/blob/main/docs/building.md) |
| macOS | Apple Silicon (`arm64`) | macOS 14 Sonoma or older | [Build from source](https://github.com/rhenium-lang/rhenium/blob/main/docs/building.md) |

## What Is Installed

All six Rhenium toolchain executables are linked into `$(brew --prefix)/bin`:

- `rheniumc` — compiler, static verifier, and LLVM native/cross-target code generator
- `rhenium-verify-cert` — standalone isolated proof-certificate checker (zero LLVM or solver code)
- `rhenium-fmt` — canonical source formatter
- `rhenium-lsp` — Language Server Protocol server for editors
- `rhenium-doc` — verified documentation generator
- `rhenium-c-import` — C header importer (loads `libclang` lazily from Xcode Command Line Tools, Homebrew `llvm`, or `RHENIUM_LIBCLANG`)

License and notice files (`LICENSE-APACHE`, `LICENSE-MIT`, `THIRD_PARTY_NOTICES.md`, `GOVERNANCE.md`, `README.md`) are installed under `$(brew --prefix rhenium)/share/doc/rhenium`.

### System Linker Note

`rheniumc --check` and `rheniumc --emit-obj` run standalone with no external tools. Linking a standalone executable (`rheniumc file.rhn -o out`) invokes the system C compiler (`clang` / `cc`, provided by Xcode Command Line Tools on macOS, which Homebrew already installs).

## Maintenance

`Formula/rhenium.rb` is generated automatically from each published release's `SHA256SUMS.txt` by [`packaging/homebrew/render_formula.sh`](https://github.com/rhenium-lang/rhenium/blob/main/packaging/homebrew/render_formula.sh). Report compiler and formula issues in [rhenium-lang/rhenium](https://github.com/rhenium-lang/rhenium/issues).

## License

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT), at your option. Installed binary packages include `LICENSE-APACHE`, `LICENSE-MIT`, and `THIRD_PARTY_NOTICES.md` under `$(brew --prefix rhenium)/share/doc/rhenium`.
