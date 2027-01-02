#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Sign all 6 macOS arm64 Rhenium binaries in a staged prefix (`<stage>/bin`)
# with Apple Developer ID Application + Hardened Runtime, verify every signature,
# and optionally submit a temporary `ditto` .zip archive to Apple's notarization
# service (`xcrun notarytool submit --wait`) so Apple records all 6 Mach-O CDHashes
# online before packing `rhenium-<ver>-macos-arm64.tar.xz` and `.pkg`.
#
# Usage:
#   sign_and_notarize_stage.sh --stage <dir> --sign-app-identity <id> \
#     [--keychain <path>] [--entitlements-c-import <plist>] \
#     [--notarize] [--notary-key <AuthKey.p8> --notary-key-id <id> --notary-issuer-id <uuid>] \
#     [--notary-profile <name>] [--dry-run]
set -eu

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"

usage() {
  cat >&2 <<'EOF'
Usage: sign_and_notarize_stage.sh --stage <dir> --sign-app-identity <id> [OPTIONS]

Sign all six Rhenium macOS arm64 executables under <stage>/bin using Hardened
Runtime (granting `com.apple.security.cs.disable-library-validation` ONLY to
`rhenium-c-import` so it can dlopen Homebrew or user-supplied libclang.dylib),
and optionally submit a ditto .zip of the signed binaries to `xcrun notarytool`.

Options:
  --stage <dir>                     Staged prefix containing bin/ [required]
  --sign-app-identity <id>          Developer ID Application identity or SHA-1 [required]
  --keychain <path>                 Keychain path containing the signing identity
  --entitlements-c-import <plist>   Entitlements plist for rhenium-c-import
                                    (default: <script_dir>/entitlements-c-import.plist)
  --notarize                        Submit ditto .zip of signed binaries via notarytool
  --notary-key <path>               Path to App Store Connect AuthKey_<ID>.p8
                                    (default: $APPLE_NOTARY_KEY_PATH)
  --notary-key-id <id>              10-char App Store Connect Key ID
                                    (default: $APPLE_NOTARY_KEY_ID)
  --notary-issuer-id <uuid>         App Store Connect Issuer UUID
                                    (default: $APPLE_NOTARY_ISSUER_ID)
  --notary-profile <name>           Keychain profile name for notarytool
                                    (default: $APPLE_NOTARY_KEYCHAIN_PROFILE)
  --dry-run                         Validate inputs and print signing/notarization commands
  -h, --help                        Show this help
EOF
}

reject_multiline() {
  awk 'BEGIN {
    v = ARGV[1]
    if (index(v, "\n") != 0 || index(v, "\r") != 0) exit 1
    exit 0
  }' "$1"
}

stage_dir=""
sign_app_id="${APPLE_DEVELOPER_ID_APPLICATION:-}"
keychain_path=""
entitlements_c_import="${SCRIPT_DIR}/entitlements-c-import.plist"
do_notarize=0
notary_key="${APPLE_NOTARY_KEY_PATH:-}"
notary_key_id="${APPLE_NOTARY_KEY_ID:-}"
notary_issuer_id="${APPLE_NOTARY_ISSUER_ID:-}"
notary_profile="${APPLE_NOTARY_KEYCHAIN_PROFILE:-}"
dry_run=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --stage)
      [ "$#" -ge 2 ] || { printf 'ERROR: --stage requires a directory\n' >&2; exit 2; }
      stage_dir="$2"
      shift 2
      ;;
    --stage=*)
      stage_dir="${1#--stage=}"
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
      [ "$#" -ge 2 ] || { printf 'ERROR: --notary-profile requires a profile name\n' >&2; exit 2; }
      notary_profile="$2"
      shift 2
      ;;
    --notary-profile=*)
      notary_profile="${1#--notary-profile=}"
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

if [ -z "$stage_dir" ] || [ -z "$sign_app_id" ]; then
  printf 'ERROR: --stage and --sign-app-identity are required\n' >&2
  usage
  exit 2
fi

if ! reject_multiline "$sign_app_id"; then
  printf 'ERROR: --sign-app-identity must not contain newlines\n' >&2
  exit 1
fi

if [ ! -d "$stage_dir/bin" ]; then
  printf 'ERROR: staged bin/ directory not found: %s/bin\n' "$stage_dir" >&2
  exit 1
fi

if [ ! -r "$entitlements_c_import" ] || [ ! -f "$entitlements_c_import" ]; then
  printf 'ERROR: entitlements plist not readable: %s\n' "$entitlements_c_import" >&2
  exit 1
fi

if [ "$do_notarize" = "1" ]; then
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

if [ "$dry_run" = "0" ]; then
  if [ "$(uname -s)" != "Darwin" ]; then
    printf 'ERROR: signing and notarizing macOS binaries requires macOS (Darwin)\n' >&2
    exit 1
  fi
  for tool in codesign lipo ditto; do
    command -v "$tool" >/dev/null 2>&1 || {
      printf 'ERROR: required macOS tool not found: %s\n' "$tool" >&2
      exit 1
    }
  done
  if [ "$do_notarize" = "1" ]; then
    command -v xcrun >/dev/null 2>&1 || {
      printf 'ERROR: xcrun not found (Xcode Command Line Tools required for notarization)\n' >&2
      exit 1
    }
  fi
fi

STRICT_BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc"
ALL_BINS="$STRICT_BINS rhenium-c-import"

for bin_name in $ALL_BINS; do
  bin_path="$stage_dir/bin/$bin_name"
  if [ ! -f "$bin_path" ] || [ ! -x "$bin_path" ]; then
    printf 'ERROR: missing executable binary: %s\n' "$bin_path" >&2
    exit 1
  fi
  if [ "$dry_run" = "0" ]; then
    archs="$(lipo -archs "$bin_path")"
    if [ "$archs" != "arm64" ]; then
      printf 'ERROR: expected arm64 Mach-O for %s (got "%s")\n' "$bin_name" "$archs" >&2
      exit 1
    fi
  fi
done

sign_one() {
  target_bin="$1"
  ent_plist="$2"
  if [ "$dry_run" = "1" ]; then
    printf '[dry-run] codesign --force --options runtime --timestamp'
    [ -n "$keychain_path" ] && printf ' --keychain "%s"' "$keychain_path"
    [ -n "$ent_plist" ] && printf ' --entitlements "%s"' "$ent_plist"
    printf ' --sign "%s" "%s"\n' "$sign_app_id" "$target_bin"
    printf '[dry-run] codesign --verify --deep --strict --verbose=2 "%s"\n' "$target_bin"
    return 0
  fi

  set -- --force --options runtime --timestamp
  if [ -n "$keychain_path" ]; then
    set -- "$@" --keychain "$keychain_path"
  fi
  if [ -n "$ent_plist" ]; then
    set -- "$@" --entitlements "$ent_plist"
  fi
  codesign "$@" --sign "$sign_app_id" "$target_bin"
  codesign --verify --deep --strict --verbose=2 "$target_bin"
}

if [ "$dry_run" = "0" ] && command -v xattr >/dev/null 2>&1; then
  xattr -rc "$stage_dir/bin" || true
fi

for bin_name in $STRICT_BINS; do
  sign_one "$stage_dir/bin/$bin_name" ""
done
sign_one "$stage_dir/bin/rhenium-c-import" "$entitlements_c_import"

if [ "$do_notarize" = "1" ]; then
  work_dir="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-notarize-bins.XXXXXX")"
  cleanup() {
    rm -rf "$work_dir"
  }
  trap cleanup EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM

  notary_zip="$work_dir/rhenium-macos-arm64-binaries.zip"
  if [ "$dry_run" = "1" ]; then
    printf '[dry-run] ditto -c -k --keepParent "%s/bin" "%s"\n' "$stage_dir" "$notary_zip"
    if [ -n "$notary_profile" ]; then
      printf '[dry-run] xcrun notarytool submit "%s" --keychain-profile "%s" --wait\n' \
        "$notary_zip" "$notary_profile"
    else
      printf '[dry-run] xcrun notarytool submit "%s" --key "%s" --key-id "%s" --issuer "%s" --wait\n' \
        "$notary_zip" "$notary_key" "$notary_key_id" "$notary_issuer_id"
    fi
    exit 0
  fi

  ditto -c -k --keepParent "$stage_dir/bin" "$notary_zip"
  notary_json="$work_dir/notary-result.json"
  notary_rc=0
  if [ -n "$notary_profile" ]; then
    xcrun notarytool submit "$notary_zip" \
      --keychain-profile "$notary_profile" \
      --output-format json \
      --wait > "$notary_json" || notary_rc=$?
  else
    xcrun notarytool submit "$notary_zip" \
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
    printf 'ERROR: binary notarization failed (status was not Accepted)\n' >&2
    exit 1
  fi
  printf 'Apple notarization accepted for all 6 signed binaries in %s/bin\n' "$stage_dir"
fi
