# macOS Packaging, Codesigning & Notarization Guide

## Install Paths (v0.1.0)

1. **Homebrew (lowest-friction macOS CLI install):**
   ```bash
   brew install rhenium-lang/tap/rhenium
   ```
2. **Signed & Notarized macOS Installer (`.pkg`):**
   Download `rhenium-0.1.0-macos-arm64.pkg` from [GitHub Releases](https://github.com/rhenium-lang/rhenium/releases) and double-click (installs all six tools into `/usr/local/bin` and documentation into `/usr/local/share/doc/rhenium`).
3. **Shell installer (`curl | sh`):**
   ```bash
   curl -fsSL https://rhenium-lang.org/install.sh | sh
   ```

## Signing, Hardened Runtime, and Notarization Architecture

When Apple Developer ID secrets are configured in GitHub Actions, `build-macos-arm64` signs and notarizes **both** the tarball binaries (used by Homebrew and `curl | sh`) **and** the `.pkg` product archive:

1. **Ephemeral CI Keychain:** Creates a throwaway macOS keychain in `$RUNNER_TEMP` with a random `openssl rand -base64 32` password, imports the `Developer ID Application` and `Developer ID Installer` `.p12` certificate(s), configures `set-key-partition-list -S apple-tool:,apple:,codesign:`, and destroys the keychain + decoded `.p12`/`.p8` files in an `if: always()` step.
2. **Binary Signing (`sign_and_notarize_stage.sh`):**
   - `rheniumc`, `rhenium-fmt`, `rhenium-lsp`, `rhenium-verify-cert`, `rhenium-doc`: signed with `codesign --force --options runtime --timestamp` under strict Hardened Runtime (full Library Validation; zero non-system dylib dependencies).
   - `rhenium-c-import`: signed with `--options runtime --timestamp --entitlements packaging/macos/entitlements-c-import.plist`, granting only `com.apple.security.cs.disable-library-validation` so `dlopen()` can load Homebrew's ad-hoc signed `libclang.dylib` or a user-specified `RHENIUM_LIBCLANG` in addition to Apple's Xcode Command Line Tools `libclang.dylib`.
   - Submits a `ditto` `.zip` of the six signed binaries to `xcrun notarytool submit --wait` so Apple registers all six Mach-O CDHashes online before repacking `rhenium-<ver>-macos-arm64.tar.xz`. Even browser-downloaded tarballs carrying `com.apple.quarantine` pass Gatekeeper cleanly.
3. **Signed & Stapled `.pkg` (`build_pkg.sh`):**
   - Packages the already-signed binaries into `/usr/local/bin` and docs/licenses into `/usr/local/share/doc/rhenium` (plus `share/rhenium/` and `lib/rhenium/` when present), refusing to target `/opt/homebrew`.
   - Enforces Apple Silicon (`hostArchitectures="arm64"`) and macOS 15.0+ (`<os-version min="15.0"/>`) in `distribution.xml`.
   - Signs the product archive with `Developer ID Installer`, submits to `xcrun notarytool submit --wait`, staples the notarization ticket with `xcrun stapler staple`, and verifies `pkgutil --check-signature` and `spctl --assess -vv --type install`.

## Gatekeeper Tradeoff Without Signing Secrets

On fork/PR builds where Apple signing secrets are absent, CI gracefully skips signing, notarization, and `.pkg` generation:

- Unsigned `.pkg` installers must **never** be distributed for browser downloads on macOS 15 Sequoia (Safari/Chrome attach `com.apple.quarantine`, macOS 15 applies a hard Gatekeeper block in Installer.app, and the legacy Control-click -> Open shortcut was removed).
- Homebrew (`brew install`) and `curl | sh` never attach `com.apple.quarantine`, so even ad-hoc signed arm64 binaries run without Gatekeeper prompts on development/fork builds.
- If **any** Apple signing secret is configured, CI fails loudly on missing secrets or signing/notarization errors rather than publishing an unsigned `.pkg`.

## Required GitHub Actions Secrets

| Secret | Purpose |
| --- | --- |
| `APPLE_DEVELOPER_ID_APP_P12_B64` | Base64-encoded `Developer ID Application` `.p12` (or combined Application + Installer `.p12`) |
| `APPLE_DEVELOPER_ID_INST_P12_B64` | Optional separate base64-encoded `Developer ID Installer` `.p12` (leave unset if combined above) |
| `APPLE_DEVELOPER_ID_P12_PASSWORD` | Password protecting the `.p12` archive(s) |
| `APPLE_NOTARY_KEY_B64` | Base64-encoded App Store Connect API key (`AuthKey_<ID>.p8`) |
| `APPLE_NOTARY_KEY_ID` | 10-character App Store Connect Key ID |
| `APPLE_NOTARY_ISSUER_ID` | App Store Connect Issuer UUID |
| `HOMEBREW_TAP_TOKEN` | Fine-grained PAT scoped only to `rhenium-lang/homebrew-tap` (`Contents: Read and write`) |

## macOS Deployment Target (`15.0` Sequoia)

Release binaries are linked on `macos-15` against Homebrew `arm64_sequoia` static archives (`llvm@20` and `zstd`), whose object files carry `LC_BUILD_VERSION minos 15.0`. Lowering `MACOSX_DEPLOYMENT_TARGET` to `14.0` without rebuilding LLVM 20 and zstd from source for macOS 14.0 would produce binaries that claim `minos 14.0` while referencing macOS 15 SDK/libc++ symbols. Both the Homebrew formula (`depends_on macos: :sequoia`) and `build_pkg.sh` (`--min-macos 15.0`) therefore enforce the honest `15.0` floor. Users on macOS 14 Sonoma or Intel Macs can build natively from source (`docs/building.md`).

## Workflow Snippets

See [`RELEASE_WORKFLOW_SNIPPET.yml`](RELEASE_WORKFLOW_SNIPPET.yml) for both the `build-macos-arm64` signing/notarization/`.pkg` drop-in steps and the standalone `.github/workflows/homebrew-tap.yml` workflow.
