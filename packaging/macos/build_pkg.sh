#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Build a macOS Apple Silicon (.pkg) product archive for Rhenium using
# `pkgbuild` + `productbuild`, with first-class Developer ID code signing,
# Apple notarization (`xcrun notarytool`), stapling (`xcrun stapler`), and
# `pkgutil`/`spctl` verification.
#
# Usage:
#   build_pkg.sh --input <tarball-or-stage-dir> --version <ver> --output <out.pkg> \
#     [--prefix /usr/local] [--min-macos 15.0] [--identifier org.rhenium-lang.rhenium] \
#     [--keychain <path>] [--entitlements-c-import <plist>] \
#     [--sign-app-identity <id> | --skip-bin-sign] \
#     [--sign-installer-identity <id>] \
#     [--notarize] [--notary-key <p8> --notary-key-id <id> --notary-issuer-id <uuid>] \
#     [--notary-profile <profile>] [--dump-distribution-xml <path>] [--dry-run]
set -eu
umask 022

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"

usage() {
  cat >&2 <<'EOF'
Usage: build_pkg.sh --input <tarball-or-stage-dir> --version <ver> --output <out.pkg> [OPTIONS]

Build a macOS Apple Silicon (arm64) .pkg installer from a staged Rhenium prefix
or release tarball (`rhenium-<ver>-macos-arm64.tar.xz`).

Options:
  --input <path>                    Release .tar.xz/.tar.gz archive or staged prefix dir [required]
  --version <ver>                   Release version (e.g. 0.1.0 or v0.1.0) [required]
  --output <path>                   Destination .pkg file path [required]
  --prefix <dir>                    Install location on target Mac (default: /usr/local)
  --min-macos <ver>                 Minimum macOS version in distribution.xml (default: 15.0)
  --identifier <bundle-id>          Package identifier (default: org.rhenium-lang.rhenium)
  --keychain <path>                 Keychain path containing Developer ID certificates
  --entitlements-c-import <plist>   Entitlements plist for rhenium-c-import
                                    (default: <script_dir>/entitlements-c-import.plist)
  --sign-app-identity <id>          Developer ID Application identity for Mach-O codesign
                                    (default: $APPLE_DEVELOPER_ID_APPLICATION)
  --skip-bin-sign                   Input binaries are already Developer ID signed & verified;
                                    verify existing signatures instead of re-signing
  --sign-installer-identity <id>    Developer ID Installer identity for productbuild
                                    (default: $APPLE_DEVELOPER_ID_INSTALLER)
  --notarize                        Submit signed .pkg via `xcrun notarytool`, staple, and verify
  --notary-key <path>               Path to App Store Connect AuthKey_<ID>.p8
                                    (default: $APPLE_NOTARY_KEY_PATH)
  --notary-key-id <id>              10-char App Store Connect Key ID
                                    (default: $APPLE_NOTARY_KEY_ID)
  --notary-issuer-id <uuid>         App Store Connect Issuer UUID
                                    (default: $APPLE_NOTARY_ISSUER_ID)
  --notary-profile <name>           Keychain profile for notarytool
                                    (default: $APPLE_NOTARY_KEYCHAIN_PROFILE)
  --dump-distribution-xml <path>    Copy generated distribution.xml to <path> (for testing/audit)
  --dry-run                         Stage payload and generate distribution.xml without running
                                    macOS pkgbuild/productbuild/codesign/notarytool
  -h, --help                        Show this help
EOF
}

# Validate that $1 contains no CR/LF newlines and matches ERE $2 in full.
# Portable across mawk 1.3.4, gawk, and BSD awk (avoids `{N}` intervals and
# line-by-line `grep` multiline bypasses).
validate_single_line() {
  awk 'BEGIN {
    v = ARGV[1]
    pat = ARGV[2]
    if (index(v, "\n") != 0 || index(v, "\r") != 0) exit 1
    if (v !~ pat) exit 1
    exit 0
  }' "$1" "$2"
}

reject_multiline() {
  awk 'BEGIN {
    v = ARGV[1]
    if (index(v, "\n") != 0 || index(v, "\r") != 0) exit 1
    exit 0
  }' "$1"
}

xml_escape() {
  awk 'BEGIN {
    s = ARGV[1]
    gsub(/&/, "\\&amp;", s)
    gsub(/</, "\\&lt;", s)
    gsub(/>/, "\\&gt;", s)
    gsub(/"/, "\\&quot;", s)
    gsub(/\047/, "\\&apos;", s)
    printf("%s", s)
  }' "$1"
}

input_path=""
version=""
output_path=""
install_prefix="/usr/local"
min_macos="15.0"
pkg_id="org.rhenium-lang.rhenium"
keychain_path=""
entitlements_c_import="${SCRIPT_DIR}/entitlements-c-import.plist"
sign_app_id="${APPLE_DEVELOPER_ID_APPLICATION:-}"
skip_bin_sign=0
sign_installer_id="${APPLE_DEVELOPER_ID_INSTALLER:-}"
do_notarize=0
notary_key="${APPLE_NOTARY_KEY_PATH:-}"
notary_key_id="${APPLE_NOTARY_KEY_ID:-}"
notary_issuer_id="${APPLE_NOTARY_ISSUER_ID:-}"
notary_profile="${APPLE_NOTARY_KEYCHAIN_PROFILE:-}"
dump_dist_xml=""
dry_run=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --input)
      [ "$#" -ge 2 ] || { printf 'ERROR: --input requires a path\n' >&2; exit 2; }
      input_path="$2"
      shift 2
      ;;
    --input=*)
      input_path="${1#--input=}"
      shift
      ;;
    --version)
      [ "$#" -ge 2 ] || { printf 'ERROR: --version requires a version\n' >&2; exit 2; }
      version="$2"
      shift 2
      ;;
    --version=*)
      version="${1#--version=}"
      shift
      ;;
    --output|-o)
      [ "$#" -ge 2 ] || { printf 'ERROR: %s requires a path\n' "$1" >&2; exit 2; }
      output_path="$2"
      shift 2
      ;;
    --output=*)
      output_path="${1#--output=}"
      shift
      ;;
    --prefix)
      [ "$#" -ge 2 ] || { printf 'ERROR: --prefix requires an absolute path\n' >&2; exit 2; }
      install_prefix="$2"
      shift 2
      ;;
    --prefix=*)
      install_prefix="${1#--prefix=}"
      shift
      ;;
    --min-macos)
      [ "$#" -ge 2 ] || { printf 'ERROR: --min-macos requires a version\n' >&2; exit 2; }
      min_macos="$2"
      shift 2
      ;;
    --min-macos=*)
      min_macos="${1#--min-macos=}"
      shift
      ;;
    --identifier)
      [ "$#" -ge 2 ] || { printf 'ERROR: --identifier requires a bundle identifier\n' >&2; exit 2; }
      pkg_id="$2"
      shift 2
      ;;
    --identifier=*)
      pkg_id="${1#--identifier=}"
      shift
      ;;
    --keychain)
      [ "$#" -ge 2 ] || { printf 'ERROR: --keychain requires a path\n' >&2; exit 2; }
      keychain_path="$2"
      shift 2
      ;;
    --keychain=*)
      keychain_path="${1#--keychain=}"
      shift
      ;;
    --entitlements-c-import)
      [ "$#" -ge 2 ] || { printf 'ERROR: --entitlements-c-import requires a plist path\n' >&2; exit 2; }
      entitlements_c_import="$2"
      shift 2
      ;;
    --entitlements-c-import=*)
      entitlements_c_import="${1#--entitlements-c-import=}"
      shift
      ;;
    --sign-app-identity)
      [ "$#" -ge 2 ] || { printf 'ERROR: --sign-app-identity requires an identity\n' >&2; exit 2; }
      sign_app_id="$2"
      shift 2
      ;;
    --sign-app-identity=*)
      sign_app_id="${1#--sign-app-identity=}"
      shift
      ;;
    --skip-bin-sign)
      skip_bin_sign=1
      shift
      ;;
    --sign-installer-identity)
      [ "$#" -ge 2 ] || { printf 'ERROR: --sign-installer-identity requires an identity\n' >&2; exit 2; }
      sign_installer_id="$2"
      shift 2
      ;;
    --sign-installer-identity=*)
      sign_installer_id="${1#--sign-installer-identity=}"
      shift
      ;;
    --notarize)
      do_notarize=1
      shift
      ;;
    --notary-key)
      [ "$#" -ge 2 ] || { printf 'ERROR: --notary-key requires a path\n' >&2; exit 2; }
      notary_key="$2"
      shift 2
      ;;
    --notary-key=*)
      notary_key="${1#--notary-key=}"
      shift
      ;;
    --notary-key-id)
      [ "$#" -ge 2 ] || { printf 'ERROR: --notary-key-id requires a key ID\n' >&2; exit 2; }
      notary_key_id="$2"
      shift 2
      ;;
    --notary-key-id=*)
      notary_key_id="${1#--notary-key-id=}"
      shift
      ;;
    --notary-issuer-id)
      [ "$#" -ge 2 ] || { printf 'ERROR: --notary-issuer-id requires an issuer UUID\n' >&2; exit 2; }
      notary_issuer_id="$2"
      shift 2
      ;;
    --notary-issuer-id=*)
      notary_issuer_id="${1#--notary-issuer-id=}"
      shift
      ;;
    --notary-profile)
      [ "$#" -ge 2 ] || { printf 'ERROR: --notary-profile requires a keychain profile name\n' >&2; exit 2; }
      notary_profile="$2"
      shift 2
      ;;
    --notary-profile=*)
      notary_profile="${1#--notary-profile=}"
      shift
      ;;
    --dump-distribution-xml)
      [ "$#" -ge 2 ] || { printf 'ERROR: --dump-distribution-xml requires a path\n' >&2; exit 2; }
      dump_dist_xml="$2"
      shift 2
      ;;
    --dump-distribution-xml=*)
      dump_dist_xml="${1#--dump-distribution-xml=}"
      shift
      ;;
    --dry-run)
      dry_run=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      printf 'ERROR: unknown option: %s\n' "$1" >&2
      usage
      exit 2
      ;;
  esac
done

if [ -z "$input_path" ] || [ -z "$version" ] || [ -z "$output_path" ]; then
  printf 'ERROR: --input, --version, and --output are required\n' >&2
  usage
  exit 2
fi

version="${version#v}"
if ! validate_single_line "$version" '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
  printf 'ERROR: invalid version "%s" (expected single-line X.Y.Z[-prerelease])\n' "$version" >&2
  exit 1
fi

if ! validate_single_line "$min_macos" '^[0-9]+\.[0-9]+(\.[0-9]+)?$'; then
  printf 'ERROR: invalid --min-macos "%s" (expected e.g. 15.0)\n' "$min_macos" >&2
  exit 1
fi

if ! validate_single_line "$pkg_id" '^[A-Za-z0-9][A-Za-z0-9.-]*$'; then
  printf 'ERROR: invalid --identifier "%s"\n' "$pkg_id" >&2
  exit 1
fi

if ! reject_multiline "$install_prefix"; then
  printf 'ERROR: --prefix must not contain newlines\n' >&2
  exit 1
fi

case "$install_prefix" in
  /*) ;;
  *)
    printf 'ERROR: --prefix must be an absolute path (got "%s")\n' "$install_prefix" >&2
    exit 1
    ;;
esac

# Normalize trailing slashes on prefix (refuse root `/`, `..`, `//`, and `/./`
# so non-normalized paths like `//opt/homebrew` or `/opt/./homebrew` cannot bypass
# prefix guards).
install_prefix="$(awk 'BEGIN { s = ARGV[1]; sub(/\/+$/, "", s); printf("%s", s) }' "$install_prefix")"
if [ -z "$install_prefix" ]; then
  printf 'ERROR: --prefix must not be "/"\n' >&2
  exit 1
fi
case "${install_prefix}/" in
  *//*|*/./*|*/../*)
    printf 'ERROR: --prefix must be a normalized absolute path without "//", ".", or ".." (got "%s")\n' "$install_prefix" >&2
    exit 1
    ;;
esac

# Never allow a .pkg to clobber Homebrew-managed prefixes.
case "$install_prefix" in
  /opt/homebrew|/opt/homebrew/*)
    printf 'ERROR: refusing to build a .pkg targeting Homebrew prefix "%s" (use /usr/local or /Library/Rhenium)\n' "$install_prefix" >&2
    exit 1
    ;;
esac

if [ -n "$sign_app_id" ] && ! reject_multiline "$sign_app_id"; then
  printf 'ERROR: --sign-app-identity must not contain newlines\n' >&2
  exit 1
fi
if [ -n "$sign_installer_id" ] && ! reject_multiline "$sign_installer_id"; then
  printf 'ERROR: --sign-installer-identity must not contain newlines\n' >&2
  exit 1
fi

if [ "$do_notarize" = "1" ]; then
  if [ "$skip_bin_sign" = "0" ] && [ -z "$sign_app_id" ]; then
    printf 'ERROR: --notarize requires --sign-app-identity (or --skip-bin-sign for pre-signed binaries)\n' >&2
    exit 1
  fi
  if [ -z "$sign_installer_id" ]; then
    printf 'ERROR: --notarize requires --sign-installer-identity (Developer ID Installer)\n' >&2
    exit 1
  fi
  if [ -n "$notary_profile" ]; then
    reject_multiline "$notary_profile" || { printf 'ERROR: invalid --notary-profile\n' >&2; exit 1; }
  elif [ -n "$notary_key" ] || [ -n "$notary_key_id" ] || [ -n "$notary_issuer_id" ]; then
    if [ -z "$notary_key" ] || [ -z "$notary_key_id" ] || [ -z "$notary_issuer_id" ]; then
      printf 'ERROR: App Store Connect API notarization requires --notary-key, --notary-key-id, and --notary-issuer-id\n' >&2
      exit 1
    fi
    if [ "$dry_run" = "0" ] && [ ! -r "$notary_key" ]; then
      printf 'ERROR: notary API key file not readable: %s\n' "$notary_key" >&2
      exit 1
    fi
    reject_multiline "$notary_key_id" || { printf 'ERROR: invalid --notary-key-id\n' >&2; exit 1; }
    reject_multiline "$notary_issuer_id" || { printf 'ERROR: invalid --notary-issuer-id\n' >&2; exit 1; }
  else
    printf 'ERROR: --notarize requires --notary-profile OR (--notary-key, --notary-key-id, --notary-issuer-id)\n' >&2
    exit 1
  fi
fi

if [ "$skip_bin_sign" = "0" ] && [ -n "$sign_app_id" ]; then
  if [ ! -r "$entitlements_c_import" ] || [ ! -f "$entitlements_c_import" ]; then
    printf 'ERROR: entitlements plist not readable: %s\n' "$entitlements_c_import" >&2
    exit 1
  fi
fi

if [ "$dry_run" = "0" ]; then
  if [ "$(uname -s)" != "Darwin" ]; then
    printf 'ERROR: building a macOS .pkg requires macOS (Darwin); pass --dry-run to validate staging and distribution.xml on non-macOS hosts\n' >&2
    exit 1
  fi
  for tool in pkgbuild productbuild pkgutil lipo otool; do
    command -v "$tool" >/dev/null 2>&1 || {
      printf 'ERROR: required macOS tool not found: %s\n' "$tool" >&2
      exit 1
    }
  done
  if [ -n "$sign_app_id" ] || [ "$skip_bin_sign" = "1" ]; then
    command -v codesign >/dev/null 2>&1 || {
      printf 'ERROR: codesign not found\n' >&2
      exit 1
    }
  fi
  if [ "$do_notarize" = "1" ]; then
    for tool in xcrun spctl; do
      command -v "$tool" >/dev/null 2>&1 || {
        printf 'ERROR: required notarization/verification tool not found: %s\n' "$tool" >&2
        exit 1
      }
    done
  fi
fi

work_dir="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-pkg.XXXXXX")"
cleanup() {
  rm -rf "$work_dir"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

src_root=""
if [ -d "$input_path" ]; then
  src_root="$input_path"
elif [ -f "$input_path" ]; then
  extract_dir="$work_dir/extract"
  mkdir -p "$extract_dir"
  case "$input_path" in
    *.tar.xz) tar -C "$extract_dir" -xJf "$input_path" ;;
    *.tar.gz|*.tgz) tar -C "$extract_dir" -xzf "$input_path" ;;
    *.tar) tar -C "$extract_dir" -xf "$input_path" ;;
    *)
      printf 'ERROR: unsupported input archive format: %s\n' "$input_path" >&2
      exit 1
      ;;
  esac
  if [ -d "$extract_dir/bin" ]; then
    src_root="$extract_dir"
  else
    # Expect a single top-level directory such as rhenium-0.1.0-macos-arm64/.
    top_count=0
    top_dir=""
    for entry in "$extract_dir"/*; do
      if [ -d "$entry" ]; then
        top_count=$((top_count + 1))
        top_dir="$entry"
      fi
    done
    if [ "$top_count" -ne 1 ] || [ ! -d "$top_dir/bin" ]; then
      printf 'ERROR: archive %s does not contain a single top-level prefix with bin/\n' "$input_path" >&2
      exit 1
    fi
    src_root="$top_dir"
  fi
else
  printf 'ERROR: --input path does not exist: %s\n' "$input_path" >&2
  exit 1
fi

payload_root="$work_dir/payload"
stage_prefix="${payload_root}${install_prefix}"
mkdir -p "$stage_prefix/bin" "$stage_prefix/share/doc/rhenium"

STRICT_BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc"
REQUIRED_BINS="$STRICT_BINS rhenium-c-import"

for bin_name in $REQUIRED_BINS; do
  src_bin="$src_root/bin/$bin_name"
  if [ ! -f "$src_bin" ] || [ ! -x "$src_bin" ]; then
    printf 'ERROR: missing executable binary in input: %s\n' "$src_bin" >&2
    exit 1
  fi
  if [ "$dry_run" = "0" ]; then
    archs="$(lipo -archs "$src_bin")"
    if [ "$archs" != "arm64" ]; then
      printf 'ERROR: expected arm64 Mach-O for %s (got "%s")\n' "$bin_name" "$archs" >&2
      exit 1
    fi
  fi
  install -m 0755 "$src_bin" "$stage_prefix/bin/$bin_name"
done

# Copy documentation, examples, and license notices.
if [ -d "$src_root/share/doc/rhenium" ]; then
  cp -R "$src_root/share/doc/rhenium/." "$stage_prefix/share/doc/rhenium/"
else
  for doc_name in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md GOVERNANCE.md README.md; do
    if [ -f "$src_root/$doc_name" ]; then
      install -m 0644 "$src_root/$doc_name" "$stage_prefix/share/doc/rhenium/$doc_name"
    fi
  done
fi

# Forward-compatible copy of std/, examples/, and static libraries if shipped.
if [ -d "$src_root/share/rhenium" ]; then
  mkdir -p "$stage_prefix/share/rhenium"
  cp -R "$src_root/share/rhenium/." "$stage_prefix/share/rhenium/"
fi
if [ -d "$src_root/std" ] && [ ! -d "$stage_prefix/share/rhenium/std" ]; then
  mkdir -p "$stage_prefix/share/rhenium/std"
  cp -R "$src_root/std/." "$stage_prefix/share/rhenium/std/"
fi
if [ -d "$src_root/lib/rhenium" ]; then
  mkdir -p "$stage_prefix/lib/rhenium"
  cp -R "$src_root/lib/rhenium/." "$stage_prefix/lib/rhenium/"
fi

# Strip any extended attributes from staged payload before signing/packaging.
if [ "$dry_run" = "0" ] && command -v xattr >/dev/null 2>&1; then
  xattr -rc "$payload_root" || true
fi

# Sign or verify the 6 Mach-O binaries.
if [ "$skip_bin_sign" = "1" ]; then
  # Enforce Developer ID Application origin (Apple OID 1.2.840.113635.100.6.1.13)
  # rather than accepting ad-hoc signatures.
  DEV_ID_REQ='anchor apple generic and certificate leaf[field.1.2.840.113635.100.6.1.13] exists'
  for bin_name in $REQUIRED_BINS; do
    target_bin="$stage_prefix/bin/$bin_name"
    if [ "$dry_run" = "1" ]; then
      printf '[dry-run] codesign --verify --deep --strict --verbose=2 -R="%s" "%s"\n' \
        "$DEV_ID_REQ" "$target_bin"
    else
      codesign --verify --deep --strict --verbose=2 -R="$DEV_ID_REQ" "$target_bin"
    fi
  done
elif [ -n "$sign_app_id" ]; then
  sign_macho() {
    t_bin="$1"
    t_ent="$2"
    if [ "$dry_run" = "1" ]; then
      printf '[dry-run] codesign --force --options runtime --timestamp'
      [ -n "$keychain_path" ] && printf ' --keychain "%s"' "$keychain_path"
      [ -n "$t_ent" ] && printf ' --entitlements "%s"' "$t_ent"
      printf ' --sign "%s" "%s"\n' "$sign_app_id" "$t_bin"
      printf '[dry-run] codesign --verify --deep --strict --verbose=2 "%s"\n' "$t_bin"
      return 0
    fi
    set -- --force --options runtime --timestamp
    if [ -n "$keychain_path" ]; then
      set -- "$@" --keychain "$keychain_path"
    fi
    if [ -n "$t_ent" ]; then
      set -- "$@" --entitlements "$t_ent"
    fi
    codesign "$@" --sign "$sign_app_id" "$t_bin"
    codesign --verify --deep --strict --verbose=2 "$t_bin"
  }
  for bin_name in $STRICT_BINS; do
    sign_macho "$stage_prefix/bin/$bin_name" ""
  done
  sign_macho "$stage_prefix/bin/rhenium-c-import" "$entitlements_c_import"
else
  printf 'WARNING: no Developer ID Application identity provided; binaries retain ad-hoc signatures and will be blocked by Gatekeeper if downloaded via a browser.\n' >&2
fi

# Build installer resources (welcome + license + conclusion) and distribution.xml.
res_dir="$work_dir/resources"
mkdir -p "$res_dir"

cat > "$res_dir/welcome.txt" <<EOF
Rhenium ${version} (macOS Apple Silicon)

Installs the Rhenium statically verified systems language toolchain into:
  ${install_prefix}/bin

Included tools:
  - rheniumc (compiler, verifier, static LLVM 20 backend)
  - rhenium-verify-cert (standalone isolated proof-certificate checker)
  - rhenium-fmt (canonical formatter)
  - rhenium-lsp (Language Server Protocol server)
  - rhenium-doc (documentation generator)
  - rhenium-c-import (C header importer)

To uninstall later, inspect installed files with:
  pkgutil --files ${pkg_id}
EOF

{
  printf 'Rhenium is dual-licensed under Apache-2.0 OR MIT, at your option.\n'
  printf 'This distribution also includes statically linked third-party software (LLVM and Zstandard). Full third-party copyright and license notices are installed in:\n'
  printf '  %s/share/doc/rhenium/THIRD_PARTY_NOTICES.md\n\n' "$install_prefix"
  if [ -f "$stage_prefix/share/doc/rhenium/LICENSE-MIT" ]; then
    cat "$stage_prefix/share/doc/rhenium/LICENSE-MIT"
    printf '\n---\n\n'
  fi
  if [ -f "$stage_prefix/share/doc/rhenium/LICENSE-APACHE" ]; then
    cat "$stage_prefix/share/doc/rhenium/LICENSE-APACHE"
  fi
} > "$res_dir/license.txt"

cat > "$res_dir/conclusion.txt" <<EOF
Rhenium ${version} has been installed into ${install_prefix}/bin.

Verify the installation in Terminal:
  rheniumc --version

Documentation and getting-started guide:
  https://rhenium-lang.org/docs/
EOF

# Numeric pkg version (strip optional -prerelease suffix for pkgbuild metadata).
pkg_numeric_ver="${version%%-*}"
component_pkg="$work_dir/rhenium-component.pkg"
dist_xml="$work_dir/distribution.xml"

version_xml="$(xml_escape "$version")"
pkg_id_xml="$(xml_escape "$pkg_id")"
min_macos_xml="$(xml_escape "$min_macos")"
pkg_numeric_ver_xml="$(xml_escape "$pkg_numeric_ver")"

cat > "$dist_xml" <<EOF
<?xml version="1.0" encoding="utf-8"?>
<installer-gui-script minSpecVersion="2">
  <title>Rhenium ${version_xml}</title>
  <organization>${pkg_id_xml}</organization>
  <domains enable_localSystem="true" enable_currentUserHome="false" enable_anywhere="false"/>
  <options customize="never" require-scripts="false" hostArchitectures="arm64"/>
  <volume-check>
    <allowed-os-versions>
      <os-version min="${min_macos_xml}"/>
    </allowed-os-versions>
  </volume-check>
  <welcome file="welcome.txt" mime-type="text/plain"/>
  <license file="license.txt" mime-type="text/plain"/>
  <conclusion file="conclusion.txt" mime-type="text/plain"/>
  <choices-outline>
    <line choice="default">
      <line choice="${pkg_id_xml}"/>
    </line>
  </choices-outline>
  <choice id="default"/>
  <choice id="${pkg_id_xml}" visible="false">
    <pkg-ref id="${pkg_id_xml}"/>
  </choice>
  <pkg-ref id="${pkg_id_xml}" version="${pkg_numeric_ver_xml}" onConclusion="none">rhenium-component.pkg</pkg-ref>
</installer-gui-script>
EOF

if [ -n "$dump_dist_xml" ]; then
  mkdir -p "$(dirname "$dump_dist_xml")"
  cp "$dist_xml" "$dump_dist_xml"
fi

if [ "$dry_run" = "1" ]; then
  printf '[dry-run] staged payload binaries (%s) under %s\n' "$REQUIRED_BINS" "$stage_prefix/bin"
  printf '[dry-run] generated %s\n' "$dist_xml"
  printf '[dry-run] pkgbuild --root "%s" --identifier "%s" --version "%s" --install-location "/" --ownership recommended "%s"\n' \
    "$payload_root" "$pkg_id" "$pkg_numeric_ver" "$component_pkg"
  if [ -n "$sign_installer_id" ]; then
    printf '[dry-run] productbuild --distribution "%s" --resources "%s" --package-path "%s"' \
      "$dist_xml" "$res_dir" "$work_dir"
    [ -n "$keychain_path" ] && printf ' --keychain "%s"' "$keychain_path"
    printf ' --sign "%s" --timestamp "%s"\n' "$sign_installer_id" "$output_path"
  else
    printf '[dry-run] productbuild --distribution "%s" --resources "%s" --package-path "%s" "%s"\n' \
      "$dist_xml" "$res_dir" "$work_dir" "$output_path"
  fi
  if [ "$do_notarize" = "1" ]; then
    if [ -n "$notary_profile" ]; then
      printf '[dry-run] xcrun notarytool submit "%s" --keychain-profile "%s" --wait && xcrun stapler staple "%s" && spctl --assess -vv --type install "%s"\n' \
        "$output_path" "$notary_profile" "$output_path" "$output_path"
    else
      printf '[dry-run] xcrun notarytool submit "%s" --key "%s" --key-id "%s" --issuer "%s" --wait && xcrun stapler staple "%s" && spctl --assess -vv --type install "%s"\n' \
        "$output_path" "$notary_key" "$notary_key_id" "$notary_issuer_id" "$output_path" "$output_path"
    fi
  fi
  exit 0
fi

out_dir="$(dirname "$output_path")"
mkdir -p "$out_dir"
tmp_out="$work_dir/rhenium-product.pkg"

COPYFILE_DISABLE=1 pkgbuild \
  --root "$payload_root" \
  --identifier "$pkg_id" \
  --version "$pkg_numeric_ver" \
  --install-location "/" \
  --ownership recommended \
  "$component_pkg"

if [ -n "$sign_installer_id" ]; then
  set -- --distribution "$dist_xml" --resources "$res_dir" --package-path "$work_dir"
  if [ -n "$keychain_path" ]; then
    set -- "$@" --keychain "$keychain_path"
  fi
  productbuild "$@" --sign "$sign_installer_id" --timestamp "$tmp_out"
  pkgutil --check-signature "$tmp_out"
else
  printf 'WARNING: no Developer ID Installer identity provided; producing an UNSIGNED .pkg (not suitable for browser download distribution on macOS 15+).\n' >&2
  productbuild \
    --distribution "$dist_xml" \
    --resources "$res_dir" \
    --package-path "$work_dir" \
    "$tmp_out"
fi

if [ "$do_notarize" = "1" ]; then
  notary_json="$work_dir/notary-pkg-result.json"
  notary_rc=0
  if [ -n "$notary_profile" ]; then
    xcrun notarytool submit "$tmp_out" \
      --keychain-profile "$notary_profile" \
      --output-format json \
      --wait > "$notary_json" || notary_rc=$?
  else
    xcrun notarytool submit "$tmp_out" \
      --key "$notary_key" \
      --key-id "$notary_key_id" \
      --issuer "$notary_issuer_id" \
      --output-format json \
      --wait > "$notary_json" || notary_rc=$?
  fi
  cat "$notary_json"
  if [ "$notary_rc" -ne 0 ] || ! grep -Eq '"status"[[:space:]]*:[[:space:]]*"Accepted"' "$notary_json"; then
    sub_id="$(sed -n 's/.*"id"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "$notary_json" | head -n 1 || true)"
    if [ -n "$sub_id" ]; then
      printf 'Fetching Apple notarization log for submission %s...\n' "$sub_id" >&2
      if [ -n "$notary_profile" ]; then
        xcrun notarytool log "$sub_id" --keychain-profile "$notary_profile" >&2 || true
      else
        xcrun notarytool log "$sub_id" \
          --key "$notary_key" \
          --key-id "$notary_key_id" \
          --issuer "$notary_issuer_id" >&2 || true
      fi
    fi
    printf 'ERROR: .pkg notarization failed (status was not Accepted)\n' >&2
    exit 1
  fi
  xcrun stapler staple "$tmp_out"
  xcrun stapler validate "$tmp_out"
  spctl --assess -vv --type install "$tmp_out"
fi

mv -f "$tmp_out" "$output_path"
printf 'Built macOS installer package: %s\n' "$output_path"
