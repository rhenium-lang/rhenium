---
title: Installation & Building
section: Get Started
---

# Installation & Building

Rhenium `v0.1.0` ships prebuilt, self-contained binaries (`STATIC_LLVM=1` — zero host `libLLVM` dependency) for Linux, macOS Apple Silicon, and Windows x86-64.

| Platform | Minimum requirement | Install with |
| --- | --- | --- |
| **Linux** (`x86_64`, `aarch64`) | `glibc 2.28+` (Ubuntu 20.04+, Debian 11+, RHEL/Rocky/Alma 8+, Fedora 38+) | [Shell script](#quick-install), [APT](#debian-and-ubuntu), [DNF](#fedora-rhel-rocky-almalinux), Linuxbrew, `.tar.xz` |
| **macOS** (`arm64`) | macOS 15+ on Apple Silicon | [Homebrew](#macos), [Shell script](#quick-install), `.pkg`, `.tar.xz` |
| **Windows** (`x86_64`) | Windows 10 1903+ or Windows 11 | [PowerShell](#windows), `.msi`, `.zip`, Scoop |

Not covered by prebuilt binaries: Intel Macs (`x86_64`), macOS 14 and earlier, Windows ARM64, 32-bit systems, and `musl`-based Linux (such as Alpine). Build from source on those hosts where supported, or try the verifier directly in your browser in the [Playground](../../playground/) with nothing to install.

## Quick Install

### Linux and macOS (no `sudo`)

```sh
curl -fsSL https://rhenium-lang.org/install.sh | sh
```

Detects your OS and CPU, downloads the matching `v0.1.0` release archive, checks its SHA-256 against `SHA256SUMS.txt`, and unpacks all six binaries into `~/.local/bin` without `sudo`. If `~/.local/bin` is not already on your `PATH`, the script prints the exact `export PATH="$HOME/.local/bin:$PATH"` line for your shell.

To inspect the script before running it, pin a version, or choose a custom prefix:

```sh
curl -fsSL https://rhenium-lang.org/install.sh -o install.sh
less install.sh
sh install.sh --version 0.1.0 --prefix "$HOME/.rhenium"
```

### Windows PowerShell (no UAC prompt)

```powershell
irm https://rhenium-lang.org/install.ps1 | iex
```

Downloads `rhenium-0.1.0-windows-x86_64.zip`, verifies its SHA-256 checksum, installs into `%LOCALAPPDATA%\Rhenium\bin`, and updates your User `PATH`. See [Windows](#windows) for the `.msi` installer, Scoop, and checksum verification.

## macOS

### Homebrew (Apple Silicon & Linuxbrew)

```sh
brew install rhenium-lang/tap/rhenium
```

### Native `.pkg` Installer & Archive

Download from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases):

- **`rhenium-0.1.0-macos-arm64.pkg`** — Native macOS 15+ Apple Silicon installer (verified via `SHA256SUMS.txt` SHA-256).
- **`rhenium-0.1.0-macos-arm64.tar.xz`** — Portable archive:

```sh
tar -xJf rhenium-0.1.0-macos-arm64.tar.xz
export PATH="$PWD/rhenium-0.1.0-macos-arm64/bin:$PATH"
```

`rhenium-c-import` loads `libclang` lazily at runtime from Xcode Command Line Tools or Homebrew LLVM.

## Debian and Ubuntu

### Signed APT Repository (`amd64` & `arm64`)

```sh
sudo install -d -m 0755 /etc/apt/keyrings
sudo curl -fsSL https://packages.rhenium-lang.org/rhenium.gpg -o /etc/apt/keyrings/rhenium.asc && sudo chmod 0644 /etc/apt/keyrings/rhenium.asc
echo "deb [signed-by=/etc/apt/keyrings/rhenium.asc] https://packages.rhenium-lang.org/apt stable main" | sudo tee /etc/apt/sources.list.d/rhenium.list >/dev/null
sudo apt-get update && sudo apt-get install -y rhenium
```

The ASCII-armored release key is scoped strictly to `packages.rhenium-lang.org/apt` via `signed-by` (it is not added to system-wide trusted keys).

### Direct `.deb` Package

Download `rhenium_0.1.0-1_amd64.deb` or `rhenium_0.1.0-1_arm64.deb` from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases) and install with:

```sh
sudo dpkg -i rhenium_0.1.0-1_amd64.deb
```

## Fedora, RHEL, Rocky, AlmaLinux

### Signed DNF / YUM Repository (`x86_64` & `aarch64`)

```sh
sudo curl -fsSL https://packages.rhenium-lang.org/rpm/rhenium.repo -o /etc/yum.repos.d/rhenium.repo
sudo dnf install -y rhenium
```

The repository enables both `gpgcheck=1` and `repo_gpgcheck=1` (tested across `dnf4` on AlmaLinux 8 and `dnf5` on Fedora 41).

### Direct `.rpm` Package & Portable `.tar.xz`

Download `rhenium-0.1.0-1.x86_64.rpm`, `rhenium-0.1.0-1.aarch64.rpm`, or `rhenium-0.1.0-linux-x86_64.tar.xz` from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases):

```sh
sudo dnf install ./rhenium-0.1.0-1.x86_64.rpm
```

All Linux binaries are built on `manylinux_2_28` (`glibc >= 2.28`, zero external `libLLVM`/`libstdc++`/`libzstd` runtime dependencies).

## Windows

Requires Windows 10 version 1903+ or Windows 11 (`x86_64`).

### PowerShell One-Liner (Recommended)

```powershell
irm https://rhenium-lang.org/install.ps1 | iex
```

Installs to `%LOCALAPPDATA%\Rhenium\bin` without a UAC prompt, verifies SHA-256 against `SHA256SUMS.txt`, and registers User `PATH`. Pin a version or choose a custom directory:

```powershell
$env:RHENIUM_VERSION = "0.1.0"; irm https://rhenium-lang.org/install.ps1 | iex
& ([scriptblock]::Create((irm https://rhenium-lang.org/install.ps1))) -InstallDir "$env:LOCALAPPDATA\Rhenium"
```

### Native `.msi` Installer

Download **`rhenium-0.1.0-windows-x86_64.msi`** from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases) and double-click, or run silently from PowerShell:

```powershell
# Per-user default (%LocalAppData%\Programs\Rhenium, no UAC prompt)
msiexec /i rhenium-0.1.0-windows-x86_64.msi /qn /norestart

# Machine-wide (C:\Program Files\Rhenium, elevated terminal)
msiexec /i rhenium-0.1.0-windows-x86_64.msi ALLUSERS=1 /qn /norestart
```

### Scoop, WinGet, and Portable `.zip`

- **Scoop:**

```powershell
scoop bucket add rhenium https://github.com/rhenium-lang/scoop-bucket
scoop install rhenium/rhenium
```

- **WinGet** (once `Rhenium.Rhenium` is published in `microsoft/winget-pkgs`):

```powershell
winget install --id Rhenium.Rhenium --exact --source winget
```

- **Portable `.zip`** (zero registry changes): download `rhenium-0.1.0-windows-x86_64.zip` from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases), unpack, and add its `bin` folder to `PATH`.

> **Windows binaries are unsigned.** Microsoft Defender SmartScreen may display an "Unknown publisher" warning on browser-downloaded `.msi` or `.zip` files. Verify the SHA-256 checksum against `SHA256SUMS.txt` on the release page before installing:

```powershell
Get-FileHash .\rhenium-0.1.0-windows-x86_64.msi -Algorithm SHA256
```

## Verify Your Installation

Open a new terminal if your `PATH` was updated, then check the version and run a standalone bounds/overflow proof (no repository checkout required):

```rhenium check
module smoke;

pub u32 inc(u32 n)
requires n < u32.max
{
    return n + 1;
}
```

Save the file above as `smoke.rhn` and run it in Linux/macOS (`sh`):

```sh
rheniumc --version
rheniumc --check smoke.rhn
```

Or in Windows PowerShell (verify, compile an object, and replay the proof certificate offline):

```powershell
rheniumc --version
"module smoke;`npub u32 inc(u32 n)`nrequires n < u32.max`n{`n    return n + 1;`n}" | Set-Content -Encoding ascii smoke.rhn
rheniumc --check smoke.rhn
rheniumc -O2 --emit-obj=smoke.obj --emit-certificate=smoke.rhcert smoke.rhn
rhenium-verify-cert smoke.rhcert
```

`rheniumc --check` exits `0` once every obligation is proved. Delete the `requires n < u32.max` line and run it again: the compiler rejects the build and prints the overflow counterexample `n = 4294967295`.

## Included Tools

Every package and archive ships all six tools from a single unified frontend:

| Binary | Purpose |
| --- | --- |
| `rheniumc` | Compiler, multi-tier verifier, `.rhi` interface emitter, `.rhcert` certificate emitter, and C/C++ header generator |
| `rhenium-verify-cert` | Standalone isolated `.rhcert` proof-certificate checker (links only `ProofKernel.o` and `Source.o`; zero prover, SMT, or LLVM dependencies) |
| `rhenium-fmt` | Canonical formatter preserving `///` and `//!` documentation comments |
| `rhenium-lsp` | Language Server Protocol daemon (diagnostics, contract hover, go-to-definition, completions, formatting) |
| `rhenium-doc` | Verified-Rhenium static HTML, Agent Markdown, and `llms.txt` documentation generator |
| `rhenium-c-import` | C header importer (`libclang`) generating target-stamped `.rhi` bindings |

## Uninstall

- **Shell script (`install.sh`):** `curl -fsSL https://rhenium-lang.org/install.sh | sh -s -- --uninstall`
- **Homebrew:** `brew uninstall rhenium`
- **APT:** `sudo apt-get remove -y rhenium && sudo rm -f /etc/apt/sources.list.d/rhenium.list /etc/apt/keyrings/rhenium.asc`
- **DNF:** `sudo dnf remove -y rhenium && sudo rm -f /etc/yum.repos.d/rhenium.repo`
- **PowerShell (`install.ps1`):** `& ([scriptblock]::Create((irm https://rhenium-lang.org/install.ps1))) -Uninstall`
- **Windows `.msi`:** Settings → Apps → Installed apps → Rhenium → Uninstall
- **Scoop:** `scoop uninstall rhenium`
- **Direct `.pkg` / `.deb` / `.rpm`:** remove `/usr/local/bin/rhenium*` and any installed docs/data under `/usr/local/share/rhenium` and `/usr/local/share/doc/rhenium` (and forget the receipt via `sudo pkgutil --forget org.rhenium-lang.rhenium`) for macOS `.pkg`; `sudo dpkg -r rhenium` for `.deb`; or `sudo dnf remove -y rhenium` for `.rpm`

## Building from Source with GNU Make

### Prerequisites

- **OS:** Linux x86-64, Linux AArch64, macOS 15+ Apple Silicon (`arm64`), or Windows x86-64 (MSYS2 `CLANG64` / MinGW64). Freestanding 64-bit ELF targets (`aarch64-none-elf`, `riscv64-unknown-elf`, `x86_64-unknown-none-elf`) are supported cross-compilation targets.
- **Toolchain:** GNU Make >= 3.81, C++17 compiler (`clang++` or `g++`), C11 compiler (`clang` or `cc`), and `llvm-ar` (or GNU `ar`).
- **LLVM:** LLVM 19–22 development headers (`llvm-c/*.h`) and `libLLVM` (`libclang` headers optional, needed only for `rhenium-c-import`). Source builds default to `STATIC_LLVM=0` (`dlopen`ing system `libLLVM`; set `RHENIUM_LLVM_LIBRARY=/path/to/libLLVM.so` if it lives in a non-standard directory) and also support `STATIC_LLVM=1` where static LLVM archives are installed.
- **No external SMT solver and no Python for `make`, `make check`, and `make docs`:** Rhenium's built-in SMT solver (`src/smt/`), standard library (`std/`), JSON library (`libs/json/`), and documentation generator (`rhenium-doc`) are written in verified Rhenium, while `tools/gen_builtins.cpp`, `rhenium-doctest`, and `rhenium-lsp-annotate` are plain C++17. GoogleTest is needed only for `make check` (auto-detected from system packages or `/usr/src/googletest`, or fetched via `./scripts/fetch-gtest.sh`).

### Build, Test, and Install

```bash
git clone https://github.com/rhenium-lang/rhenium.git
cd rhenium

# Runs the non-circular bootstrap (seed compiler -> built-in SMT solver -> full toolchain + std + libs/json + rhenium-doc)
make -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Run all unit/integration tests, fixed-point parity, 23 kernel-only certificates, docs + doctests, and extension tests
make check -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"

# Optional: install binaries into /usr/local/bin (or PREFIX=~/.local)
make install PREFIX=~/.local
```

Copy `config.mk.example` to `config.mk` to save persistent overrides (`CXX`, `LLVM_CONFIG`, `LLVM_INCDIR`, `GTEST_DIR`, `STATIC_LLVM`, `PREFIX`), or pass variables inline (`make CXX=clang++ CC=clang LLVM_CONFIG=llvm-config-21 -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"`).

For the full four-phase bootstrap architecture, `STATIC_LLVM=0` vs. `STATIC_LLVM=1`, sanitizer builds (`SANITIZE=1`), and reproducing `make verify-fixed-point` / `make verify-certs`, see [docs/building.md](https://github.com/rhenium-lang/rhenium/blob/main/docs/building.md) in the repository.

## No Rhenium Runtime Library

Rhenium has no garbage collector, unwinder, or language support library to link. Verified modules compile to ordinary native `.o` files that link directly into C or C++ builds; dynamic allocation (`T[n]`), hosted I/O, and the opt-in C11 OS shim (`runtime/rhenium_os.c`) are pulled in only when used. See [Portable Verified Assembly](../concepts/04-portable-assembly-model.html) for the complete object-symbol table.

## Building Documentation & Static Hover Cards

`rhenium-doc` is built automatically by `make` from its verified Rhenium modules (`tools/rhenium-doc/src/*.rhn`), `std.*`, `json.string`, and `runtime/rhenium_os.c`. Running `make docs` executes a completely zero-Python pipeline that renders the HTML and Agent Markdown site, runs `rhenium-lsp-annotate` to precompute static hover cards from `rhenium-lsp`, and verifies 100% of documentation doctests with `rhenium-doctest`:

```bash
make docs -j"$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
```

## Built-In Tier-2 SMT Solver, Optional External Oracles, and Alive2

Rhenium's Tier-1 SSA abstract interpreter discharges the bulk of local bounds, overflow, shift, and loop obligations in microseconds, and resolves remaining bitvector, linear/nonlinear arithmetic, array, UF, and bounded-quantifier obligations in-process using its **built-in SMT solver written in verified Rhenium** (`src/smt/`, `--smt-solver=rhenium`, the default under `--smt-solver=auto` when `RHENIUM_SMT_SOLVER` is unset). **Zero external SMT binaries are required on `PATH`.**

Compilation fails if any required obligation remains unproved; exported proof certificates carry elementary `ProofKernel` witnesses replayed offline without trusting proof search. During `make verify-certs`, the finished compiler recompiles all 12 `src/smt/*.rhn` modules with `--smt-solver=rhenium --verify-translation`, checks byte-identical parity against the seed build, and replays all 23 `.rhcert` certificates through `rhenium-verify-cert`.

For offline cross-checking against external SMT-LIB2 solvers (`z3`, `cvc5`, or `bitwuzla`), explicitly opt in via `--smt-solver` or `RHENIUM_SMT_SOLVER`:

```bash
# Default zero-dependency in-process mode (built-in verified Rhenium SMT solver)
rheniumc --check my_module.rhn

# Opt-in external solver cross-check with deterministic step limit
rheniumc --check --smt-solver=z3 --smt-rlimit=500000 my_module.rhn
```

For formal LLVM `-O2` validation, `--verify-translation` uses Rhenium's built-in `QF_BV` + `QF_AUFBV` validator with zero external dependencies, or you can opt into Alive2 via `--translation-validator=alive-tv`.

## Editor Setup (`rhenium-lsp`)

`rhenium-lsp` speaks standard Language Server Protocol over stdio (diagnostics, contract hover, go-to-definition, references, document symbols, completions, rename, and formatting) and works with any LSP-capable editor (Neovim, Helix, Emacs, Zed, or VS Code):

1. Ensure `rhenium-lsp` is on your `PATH`.
2. Configure your editor's LSP client to launch `rhenium-lsp` for `.rhn` files (or package the bundled zero-dependency VS Code client locally from `tools/vscode-rhenium/`).
3. Hovering over any local declaration, imported `.rhi`/`.rhidoc` symbol, or compiler builtin displays its verified signature, contracts (`requires`/`ensures`/`modifies`), and normalized `///` documentation.
