#!/bin/sh
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Render Scoop (`rhenium.json`) and WinGet multi-file manifests (schema 1.9.0)
# directly from a release `SHA256SUMS.txt`.
#
# Usage:
#   packaging/windows/render_manifests.sh \
#     --version 0.1.0 \
#     --sums dist/SHA256SUMS.txt \
#     --out-dir dist/windows-manifests \
#     [--repo rhenium-lang/rhenium] \
#     [--release-date YYYY-MM-DD] \
#     [--product-code "{GUID}"] \
#     [--no-c-import]
set -eu

VERSION=""
SUMS_FILE=""
OUT_DIR=""
REPO="rhenium-lang/rhenium"
RELEASE_DATE=""
PRODUCT_CODE=""
INCLUDE_C_IMPORT="1"
UPGRADE_CODE="{A9C7E4B2-75F1-4D8E-9A3C-6E2F5B814075}"

usage() {
  cat >&2 <<'EOF'
Usage: render_manifests.sh --version VER --sums SHA256SUMS.txt --out-dir DIR [OPTIONS]

Options:
  --version VER          Release version (e.g. 0.1.0 or v0.1.0)
  --sums FILE            Path to release SHA256SUMS.txt
  --out-dir DIR          Output directory for rendered scoop/ and winget/ manifests
  --repo OWNER/NAME      GitHub repository (default: rhenium-lang/rhenium)
  --release-date DATE    Optional ISO date YYYY-MM-DD for WinGet ReleaseDate
  --product-code GUID    Optional MSI ProductCode (e.g. {XXXXXXXX-...}) for WinGet
  --no-c-import          Omit rhenium-c-import.exe from manifest bin/command lists
EOF
  exit 2
}

reject_control_chars() {
  rcc_label="$1"
  rcc_val="$2"
  rcc_nl='
'
  rcc_cr="$(printf '\r')"
  case "$rcc_val" in
    *"$rcc_nl"*|*"$rcc_cr"*)
      printf 'ERROR: %s must not contain newline or carriage-return characters\n' "$rcc_label" >&2
      exit 1
      ;;
  esac
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version)
      [ "$#" -ge 2 ] || usage
      VERSION="${2#v}"
      shift 2
      ;;
    --sums)
      [ "$#" -ge 2 ] || usage
      SUMS_FILE="$2"
      shift 2
      ;;
    --out-dir)
      [ "$#" -ge 2 ] || usage
      OUT_DIR="$2"
      shift 2
      ;;
    --repo)
      [ "$#" -ge 2 ] || usage
      REPO="$2"
      shift 2
      ;;
    --release-date)
      [ "$#" -ge 2 ] || usage
      RELEASE_DATE="$2"
      shift 2
      ;;
    --product-code)
      [ "$#" -ge 2 ] || usage
      PRODUCT_CODE="$2"
      shift 2
      ;;
    --no-c-import)
      INCLUDE_C_IMPORT="0"
      shift
      ;;
    -h|--help)
      usage
      ;;
    *)
      printf 'ERROR: unknown option: %s\n' "$1" >&2
      usage
      ;;
  esac
done

if [ -z "$VERSION" ] || [ -z "$SUMS_FILE" ] || [ -z "$OUT_DIR" ]; then
  usage
fi
[ -r "$SUMS_FILE" ] || { printf 'ERROR: cannot read %s\n' "$SUMS_FILE" >&2; exit 1; }

reject_control_chars "--version" "$VERSION"
reject_control_chars "--repo" "$REPO"
reject_control_chars "--release-date" "$RELEASE_DATE"
reject_control_chars "--product-code" "$PRODUCT_CODE"

if ! printf '%s\n' "$VERSION" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
  printf 'ERROR: invalid semantic version: %s\n' "$VERSION" >&2
  exit 1
fi
if ! printf '%s\n' "$REPO" | grep -Eq '^[A-Za-z0-9._-]+/[A-Za-z0-9._-]+$'; then
  printf 'ERROR: invalid GitHub repository: %s\n' "$REPO" >&2
  exit 1
fi
if [ -n "$RELEASE_DATE" ] && ! printf '%s\n' "$RELEASE_DATE" | grep -Eq '^[0-9]{4}-[0-9]{2}-[0-9]{2}$'; then
  printf 'ERROR: invalid --release-date (expected YYYY-MM-DD): %s\n' "$RELEASE_DATE" >&2
  exit 1
fi
if [ -n "$PRODUCT_CODE" ] && ! printf '%s\n' "$PRODUCT_CODE" | grep -Eq '^\{[0-9A-Fa-f]{8}-([0-9A-Fa-f]{4}-){3}[0-9A-Fa-f]{12}\}$'; then
  printf 'ERROR: invalid --product-code (expected {XXXXXXXX-XXXX-XXXX-XXXX-XXXXXXXXXXXX}): %s\n' "$PRODUCT_CODE" >&2
  exit 1
fi

# Portable across gawk, nawk, and mawk 1.3.4 (avoids {64} interval regexes).
extract_sha256() {
  target_file="$1"
  matches="$(awk -v target="$target_file" '
    {
      gsub(/\r$/, "")
      if (length($1) == 64 && $1 !~ /[^0-9A-Fa-f]/) {
        rest = substr($0, 65)
        if (rest ~ /^[ \t]+\*?.+$/) {
          sub(/^[ \t]+\*?/, "", rest)
          sub(/[ \t]+$/, "", rest)
          if (rest == target) {
            print tolower($1)
          }
        }
      }
    }
  ' "$SUMS_FILE")"
  count="$(printf '%s\n' "$matches" | sed '/^$/d' | wc -l | tr -d ' ')"
  if [ "$count" -ne 1 ]; then
    printf 'ERROR: expected exactly 1 SHA-256 entry for %s in %s (found %s)\n' \
      "$target_file" "$SUMS_FILE" "$count" >&2
    exit 1
  fi
  printf '%s\n' "$matches"
}

TAG="v${VERSION}"
IS_PRERELEASE=0
case "$VERSION" in
  *-*) IS_PRERELEASE=1 ;;
esac
MSI_DISPLAY_VER="${VERSION%%-*}.0"
ZIP_ASSET="rhenium-${VERSION}-windows-x86_64.zip"
MSI_ASSET="rhenium-${VERSION}-windows-x86_64.msi"
ZIP_SHA_LOWER="$(extract_sha256 "$ZIP_ASSET")"

BASE_DL="https://github.com/${REPO}/releases/download/${TAG}"
ZIP_URL="${BASE_DL}/${ZIP_ASSET}"
MSI_URL="${BASE_DL}/${MSI_ASSET}"

# -------------------------------------------------------------------------
# 1. Scoop Bucket Manifest (`scoop/bucket/rhenium.json`)
# -------------------------------------------------------------------------
SCOOP_DIR="${OUT_DIR}/scoop/bucket"
mkdir -p "$SCOOP_DIR"
{
  cat <<EOF
{
    "version": "${VERSION}",
    "description": "Verified systems programming language and toolchain with mathematical memory, overflow, and bounds safety proofs",
    "homepage": "https://rhenium-lang.org/",
    "license": "Apache-2.0|MIT",
    "architecture": {
        "64bit": {
            "url": "${ZIP_URL}",
            "hash": "${ZIP_SHA_LOWER}"
        }
    },
    "extract_dir": "rhenium-${VERSION}-windows-x86_64",
    "bin": [
        "bin/rheniumc.exe",
        "bin/rhenium-fmt.exe",
        "bin/rhenium-lsp.exe",
        "bin/rhenium-verify-cert.exe",
EOF
  if [ "$INCLUDE_C_IMPORT" = "1" ]; then
    cat <<'EOF'
        "bin/rhenium-doc.exe",
        "bin/rhenium-c-import.exe"
EOF
  else
    cat <<'EOF'
        "bin/rhenium-doc.exe"
EOF
  fi
  cat <<EOF
    ],
    "checkver": {
        "github": "https://github.com/${REPO}"
    },
    "autoupdate": {
        "architecture": {
            "64bit": {
                "url": "https://github.com/${REPO}/releases/download/v\$version/rhenium-\$version-windows-x86_64.zip"
            }
        },
        "extract_dir": "rhenium-\$version-windows-x86_64",
        "hash": {
            "url": "https://github.com/${REPO}/releases/download/v\$version/SHA256SUMS.txt",
            "mode": "extract",
            "regex": "([a-fA-F0-9]{64})\\\\s+\\\\*?\$basename"
        }
    }
}
EOF
} > "${SCOOP_DIR}/rhenium.json"

printf 'Rendered Scoop manifest:  %s\n' "${SCOOP_DIR}/rhenium.json"

# -------------------------------------------------------------------------
# 2. WinGet Multi-File Manifests (Schema 1.9.0; stable releases only so
#    prerelease tags never collide with final MSI ProductVersion X.Y.Z.0)
# -------------------------------------------------------------------------
if [ "$IS_PRERELEASE" = "1" ]; then
  printf 'Skipping WinGet manifests for prerelease version %s.\n' "$VERSION"
  exit 0
fi

MSI_SHA_LOWER="$(extract_sha256 "$MSI_ASSET")"
MSI_SHA_UPPER="$(printf '%s' "$MSI_SHA_LOWER" | tr '[:lower:]' '[:upper:]')"

WINGET_DIR="${OUT_DIR}/winget/manifests/r/Rhenium/Rhenium/${VERSION}"
mkdir -p "$WINGET_DIR"

cat > "${WINGET_DIR}/Rhenium.Rhenium.yaml" <<EOF
# Created by packaging/windows/render_manifests.sh
# yaml-language-server: \$schema=https://aka.ms/winget-manifest.version.1.9.0.schema.json

PackageIdentifier: Rhenium.Rhenium
PackageVersion: ${VERSION}
DefaultLocale: en-US
ManifestType: version
ManifestVersion: 1.9.0
EOF

{
  cat <<EOF
# Created by packaging/windows/render_manifests.sh
# yaml-language-server: \$schema=https://aka.ms/winget-manifest.installer.1.9.0.schema.json

PackageIdentifier: Rhenium.Rhenium
PackageVersion: ${VERSION}
Platform:
  - Windows.Desktop
MinimumOSVersion: 10.0.18362.0
InstallerType: msi
Scope: user
InstallModes:
  - interactive
  - silent
  - silentWithProgress
InstallerSwitches:
  InstallLocation: INSTALLFOLDER="<INSTALLPATH>"
UpgradeBehavior: install
Commands:
  - rheniumc
  - rhenium-fmt
  - rhenium-lsp
  - rhenium-verify-cert
  - rhenium-doc
EOF
  if [ "$INCLUDE_C_IMPORT" = "1" ]; then
    printf '  - rhenium-c-import\n'
  fi
  cat <<EOF
FileExtensions:
  - rhn
  - rhi
  - rhcert
EOF
  if [ -n "$RELEASE_DATE" ]; then
    printf 'ReleaseDate: %s\n' "$RELEASE_DATE"
  fi
  cat <<EOF
Installers:
  - Architecture: x64
    InstallerUrl: ${MSI_URL}
    InstallerSha256: ${MSI_SHA_UPPER}
EOF
  if [ -n "$PRODUCT_CODE" ]; then
    printf '    ProductCode: "%s"\n' "$PRODUCT_CODE"
  fi
  cat <<EOF
    AppsAndFeaturesEntries:
      - DisplayName: Rhenium Toolchain
        Publisher: Stanislav Pidhorskyi
        DisplayVersion: ${MSI_DISPLAY_VER}
        UpgradeCode: "${UPGRADE_CODE}"
ManifestType: installer
ManifestVersion: 1.9.0
EOF
} > "${WINGET_DIR}/Rhenium.Rhenium.installer.yaml"

cat > "${WINGET_DIR}/Rhenium.Rhenium.locale.en-US.yaml" <<EOF
# Created by packaging/windows/render_manifests.sh
# yaml-language-server: \$schema=https://aka.ms/winget-manifest.defaultLocale.1.9.0.schema.json

PackageIdentifier: Rhenium.Rhenium
PackageVersion: ${VERSION}
PackageLocale: en-US
Publisher: Stanislav Pidhorskyi
PublisherUrl: https://rhenium-lang.org/
PublisherSupportUrl: https://github.com/${REPO}/issues
Author: Stanislav Pidhorskyi
PackageName: Rhenium Toolchain
PackageUrl: https://rhenium-lang.org/
License: Apache-2.0 OR MIT
LicenseUrl: https://github.com/${REPO}/blob/${TAG}/LICENSE-APACHE
Copyright: Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
ShortDescription: Verified systems programming language and toolchain with compile-time proofs.
Description: >-
  Rhenium is a systems programming language and compiler toolchain that proves
  memory safety, bounds safety, arithmetic overflow safety, and contract
  obligations at compile time using an embedded verified SMT solver and
  independent proof-certificate kernel. Includes rheniumc, rhenium-fmt,
  rhenium-lsp, rhenium-verify-cert, rhenium-doc, rhenium-c-import, and std/.
Moniker: rhenium
Tags:
  - compiler
  - formal-verification
  - language
  - llvm
  - programming-language
  - rhenium
  - systems-programming
  - toolchain
ReleaseNotesUrl: https://github.com/${REPO}/releases/tag/${TAG}
Documentations:
  - DocumentLabel: Documentation
    DocumentUrl: https://rhenium-lang.org/docs/
  - DocumentLabel: Third-Party Notices
    DocumentUrl: https://github.com/${REPO}/blob/${TAG}/THIRD_PARTY_NOTICES.md
ManifestType: defaultLocale
ManifestVersion: 1.9.0
EOF

printf 'Rendered WinGet manifests: %s/\n' "${WINGET_DIR}"
