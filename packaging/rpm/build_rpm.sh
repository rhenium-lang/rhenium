#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Build a portable .rpm package for Rhenium (x86_64 or aarch64) using rpmbuild.
#
# Usage:
#   build_rpm.sh --version VER --arch x86_64|aarch64 --bin-dir DIR
#                [--repo-root DIR] [--out-dir DIR] [--release REV]
#                [--min-glibc 2.28]
set -eu
umask 022

VERSION=""
ARCH=""
BIN_DIR=""
STD_IFACES_DIR=""
LIB_DIR=""
SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH='' cd -- "${SCRIPT_DIR}/../.." && pwd)"
OUT_DIR=""
RELEASE="1"
MIN_GLIBC="2.28"

BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import"

usage() {
  cat >&2 <<'EOF'
Usage: build_rpm.sh --version VER --arch x86_64|aarch64 --bin-dir DIR [OPTIONS]

Options:
  --version VER         Upstream version (e.g. 0.1.0)
  --arch ARCH           Target RPM arch: x86_64 (or amd64) / aarch64 (or arm64)
  --bin-dir DIR         Directory containing the 6 built Rhenium ELF binaries
  --std-ifaces-dir DIR  Optional directory containing compiled std/*.rhi interfaces
  --lib-dir DIR         Optional directory containing librhenium_{std_core,std_hosted,os_runtime}.a
  --repo-root DIR       Rhenium source tree root (default: auto-detected)
  --out-dir DIR         Output directory for .rpm file (default: ./dist)
  --release REV         RPM release number (default: 1)
  --min-glibc VER       Minimum glibc symbol version requirement (default: 2.28)
  -h, --help            Show this help
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version)          VERSION="$2"; shift 2 ;;
    --version=*)        VERSION="${1#--version=}"; shift ;;
    --arch)             ARCH="$2"; shift 2 ;;
    --arch=*)           ARCH="${1#--arch=}"; shift ;;
    --bin-dir)          BIN_DIR="$2"; shift 2 ;;
    --bin-dir=*)        BIN_DIR="${1#--bin-dir=}"; shift ;;
    --std-ifaces-dir)   STD_IFACES_DIR="$2"; shift 2 ;;
    --std-ifaces-dir=*) STD_IFACES_DIR="${1#--std-ifaces-dir=}"; shift ;;
    --lib-dir)          LIB_DIR="$2"; shift 2 ;;
    --lib-dir=*)        LIB_DIR="${1#--lib-dir=}"; shift ;;
    --repo-root)        REPO_ROOT="$2"; shift 2 ;;
    --repo-root=*)      REPO_ROOT="${1#--repo-root=}"; shift ;;
    --out-dir)          OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)        OUT_DIR="${1#--out-dir=}"; shift ;;
    --release)          RELEASE="$2"; shift 2 ;;
    --release=*)        RELEASE="${1#--release=}"; shift ;;
    --min-glibc)        MIN_GLIBC="$2"; shift 2 ;;
    --min-glibc=*)      MIN_GLIBC="${1#--min-glibc=}"; shift ;;
    -h|--help)          usage; exit 0 ;;
    *)                  printf 'ERROR: unknown option: %s\n' "$1" >&2; usage; exit 2 ;;
  esac
done

[ -n "$VERSION" ] || { printf 'ERROR: --version is required\n' >&2; exit 2; }
[ -n "$ARCH" ]    || { printf 'ERROR: --arch is required\n' >&2; exit 2; }
[ -n "$BIN_DIR" ] || { printf 'ERROR: --bin-dir is required\n' >&2; exit 2; }

command -v rpmbuild >/dev/null 2>&1 || {
  printf 'ERROR: rpmbuild is required (install rpm-build / rpm)\n' >&2
  exit 1
}

VERSION="${VERSION#v}"
case "${VERSION}${RELEASE}${MIN_GLIBC}" in
  *"
"*) printf 'ERROR: version/release/min-glibc must not contain newlines\n' >&2; exit 2 ;;
esac
if ! printf '%s\n' "$VERSION" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+([~.-][0-9A-Za-z.]+)?$'; then
  printf 'ERROR: invalid version: %s\n' "$VERSION" >&2
  exit 2
fi
if ! printf '%s\n' "$RELEASE" | grep -Eq '^[0-9A-Za-z._]+$'; then
  printf 'ERROR: invalid release: %s\n' "$RELEASE" >&2
  exit 2
fi
if ! printf '%s\n' "$MIN_GLIBC" | grep -Eq '^[0-9]+\.[0-9]+(\.[0-9]+)?$'; then
  printf 'ERROR: invalid --min-glibc: %s\n' "$MIN_GLIBC" >&2
  exit 2
fi

# RPM Version field cannot contain '-'; translate prerelease `-rc.1` to `~rc.1`
RPM_VERSION="$(printf '%s\n' "$VERSION" | sed 's/-/~/')"

case "$ARCH" in
  x86_64|amd64)  RPM_ARCH="x86_64" ;;
  aarch64|arm64) RPM_ARCH="aarch64" ;;
  *)
    printf 'ERROR: unsupported arch: %s (expected x86_64 or aarch64)\n' "$ARCH" >&2
    exit 2
    ;;
esac

BIN_DIR="$(CDPATH='' cd -- "$BIN_DIR" && pwd -P)"
REPO_ROOT="$(CDPATH='' cd -- "$REPO_ROOT" && pwd -P)"

BIN_PARENT=""
if [ -d "${BIN_DIR}/.." ]; then
  BIN_PARENT="$(CDPATH='' cd -- "${BIN_DIR}/.." && pwd -P)"
fi
if [ -z "$STD_IFACES_DIR" ] && [ -n "$BIN_PARENT" ]; then
  if [ -d "${BIN_PARENT}/share/rhenium/std/ifaces" ]; then
    STD_IFACES_DIR="${BIN_PARENT}/share/rhenium/std/ifaces"
  elif [ -d "${BIN_PARENT}/std/ifaces" ]; then
    STD_IFACES_DIR="${BIN_PARENT}/std/ifaces"
  fi
fi
if [ -z "$LIB_DIR" ] && [ -n "$BIN_PARENT" ]; then
  if [ -d "${BIN_PARENT}/lib/rhenium" ]; then
    LIB_DIR="${BIN_PARENT}/lib/rhenium"
  elif [ -d "${BIN_PARENT}/lib" ]; then
    LIB_DIR="${BIN_PARENT}/lib"
  fi
fi
if [ -n "$STD_IFACES_DIR" ] && [ -d "$STD_IFACES_DIR" ]; then
  STD_IFACES_DIR="$(CDPATH='' cd -- "$STD_IFACES_DIR" && pwd -P)"
fi
if [ -n "$LIB_DIR" ] && [ -d "$LIB_DIR" ]; then
  LIB_DIR="$(CDPATH='' cd -- "$LIB_DIR" && pwd -P)"
fi

if [ -z "$OUT_DIR" ]; then
  OUT_DIR="${REPO_ROOT}/dist"
fi
mkdir -p -- "$OUT_DIR"
OUT_DIR="$(CDPATH='' cd -- "$OUT_DIR" && pwd -P)"

for bin in $BINS; do
  if [ ! -f "${BIN_DIR}/${bin}" ] || [ ! -x "${BIN_DIR}/${bin}" ]; then
    printf 'ERROR: missing executable binary: %s/%s\n' "$BIN_DIR" "$bin" >&2
    exit 1
  fi
done

SPEC_FILE="${SCRIPT_DIR}/rhenium.spec"
[ -f "$SPEC_FILE" ] || { printf 'ERROR: spec file missing: %s\n' "$SPEC_FILE" >&2; exit 1; }

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-rpm.XXXXXX")"
cleanup() {
  rm -rf -- "$TMP_DIR"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

mkdir -p -- \
  "${TMP_DIR}/BUILD" \
  "${TMP_DIR}/BUILDROOT" \
  "${TMP_DIR}/RPMS" \
  "${TMP_DIR}/SOURCES" \
  "${TMP_DIR}/SPECS" \
  "${TMP_DIR}/SRPMS"

rpmbuild -bb \
  --target "${RPM_ARCH}-linux" \
  --define "_topdir ${TMP_DIR}" \
  --define "rhenium_version ${RPM_VERSION}" \
  --define "rhenium_release ${RELEASE}" \
  --define "rhenium_bin_dir ${BIN_DIR}" \
  --define "rhenium_std_ifaces_dir ${STD_IFACES_DIR}" \
  --define "rhenium_lib_dir ${LIB_DIR}" \
  --define "rhenium_src_dir ${REPO_ROOT}" \
  --define "rhenium_min_glibc ${MIN_GLIBC}" \
  "${SPEC_FILE}"

BUILT_RPM="${TMP_DIR}/RPMS/${RPM_ARCH}/rhenium-${RPM_VERSION}-${RELEASE}.${RPM_ARCH}.rpm"
if [ ! -f "$BUILT_RPM" ]; then
  BUILT_RPM="$(find "${TMP_DIR}/RPMS" -type f -name 'rhenium-*.rpm' | head -n 1)"
fi
[ -f "$BUILT_RPM" ] || { printf 'ERROR: rpmbuild did not produce an .rpm file\n' >&2; exit 1; }

OUT_RPM="${OUT_DIR}/$(basename -- "$BUILT_RPM")"
cp -f -- "$BUILT_RPM" "$OUT_RPM"
printf 'Built RPM package: %s\n' "$OUT_RPM"
