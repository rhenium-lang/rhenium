#!/usr/bin/env sh
# Download and SHA-256-verify GoogleTest v1.16.0 into .deps/googletest
# for environments where system GoogleTest headers/sources are not installed.
#
# Requirements: POSIX sh, curl or wget, sha256sum or shasum, gzip-capable tar, mktemp.
#
# Usage:
#   ./scripts/fetch-gtest.sh [DEST_DIR]
set -eu

if [ "$#" -gt 1 ]; then
  printf 'Usage: %s [DEST_DIR]\n' "$0" >&2
  exit 2
fi

GTEST_VER="1.16.0"
GTEST_URL="https://github.com/google/googletest/releases/download/v${GTEST_VER}/googletest-${GTEST_VER}.tar.gz"
GTEST_SHA256="78c676fc63881529bf97bf9d45948d905a66833fbfa5318ea2cd7478cb98f399"
MARKER_FILE=".rhenium-gtest-version"

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "${SCRIPT_DIR}/.." && pwd)"

if [ "$#" -eq 1 ]; then
  if [ -z "$1" ]; then
    printf 'ERROR: DEST_DIR must not be empty\n' >&2
    exit 2
  fi
  DEST_DIR="$1"
else
  DEST_DIR="${REPO_ROOT}/.deps/googletest"
fi

# Normalize option-like relative paths (e.g. -foo -> ./-foo) and strip trailing slashes
case "${DEST_DIR}" in
  -*) DEST_DIR="./${DEST_DIR}" ;;
esac
DEST_DIR="$(printf '%s\n' "${DEST_DIR}" | sed 's:/*$::')"
if [ -z "${DEST_DIR}" ]; then
  printf 'ERROR: refusing to install into filesystem root\n' >&2
  exit 2
fi

is_valid_managed_install() {
  dir="$1"
  [ -f "${dir}/googletest/src/gtest-all.cc" ] &&
    [ -f "${dir}/googletest/src/gtest_main.cc" ] &&
    [ -f "${dir}/googletest/include/gtest/gtest.h" ] &&
    [ -f "${dir}/${MARKER_FILE}" ] &&
    [ "$(cat "${dir}/${MARKER_FILE}" 2>/dev/null || true)" = "${GTEST_VER}" ]
}

if is_valid_managed_install "${DEST_DIR}"; then
  printf 'GoogleTest v%s already present at %s\n' "${GTEST_VER}" "${DEST_DIR}"
  exit 0
fi

if [ -e "${DEST_DIR}" ] && [ ! -f "${DEST_DIR}/${MARKER_FILE}" ]; then
  printf 'ERROR: destination already exists and is not a Rhenium-managed GoogleTest install: %s\n' "${DEST_DIR}" >&2
  printf 'Remove it manually or pass a fresh DEST_DIR.\n' >&2
  exit 1
fi

DEST_PARENT="$(dirname -- "${DEST_DIR}")"
mkdir -p -- "${DEST_PARENT}"

# Per-destination lock directory to serialize concurrent invocations
LOCK_DIR="${DEST_DIR}.lock"
LOCK_ACQUIRED=0
TMP_DIR=""
BACKUP_DIR=""

cleanup() {
  if [ -n "${TMP_DIR}" ] && [ -d "${TMP_DIR}" ]; then
    rm -rf -- "${TMP_DIR}"
  fi
  if [ "${LOCK_ACQUIRED}" -eq 1 ]; then
    rmdir -- "${LOCK_DIR}" 2>/dev/null || true
  fi
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

tries=0
while ! mkdir -- "${LOCK_DIR}" 2>/dev/null; do
  tries=$((tries + 1))
  if [ "${tries}" -ge 120 ]; then
    printf 'ERROR: timed out waiting for lock %s\n' "${LOCK_DIR}" >&2
    exit 1
  fi
  sleep 1
done
LOCK_ACQUIRED=1

# Re-check after acquiring lock in case a concurrent invocation just completed
if is_valid_managed_install "${DEST_DIR}"; then
  printf 'GoogleTest v%s already present at %s\n' "${GTEST_VER}" "${DEST_DIR}"
  exit 0
fi

# Stage on the same filesystem as DEST_DIR so final publication is an atomic rename
TMP_DIR="$(mktemp -d "${DEST_PARENT}/.rhenium-gtest-stage.XXXXXX")"
ARCHIVE="${TMP_DIR}/googletest-${GTEST_VER}.tar.gz"

printf 'Downloading GoogleTest v%s...\n' "${GTEST_VER}"
if command -v curl >/dev/null 2>&1; then
  curl -fsSL --proto '=https' --tlsv1.2 -o "${ARCHIVE}" "${GTEST_URL}"
elif command -v wget >/dev/null 2>&1; then
  wget -qO "${ARCHIVE}" "${GTEST_URL}"
else
  printf 'ERROR: neither curl nor wget is available\n' >&2
  exit 1
fi

printf 'Verifying SHA-256 checksum...\n'
if command -v sha256sum >/dev/null 2>&1; then
  SHA_LINE="$(sha256sum "${ARCHIVE}")"
  ACTUAL_SHA256="${SHA_LINE%% *}"
elif command -v shasum >/dev/null 2>&1; then
  SHA_LINE="$(shasum -a 256 "${ARCHIVE}")"
  ACTUAL_SHA256="${SHA_LINE%% *}"
else
  printf 'ERROR: neither sha256sum nor shasum is available to verify %s\n' "${ARCHIVE}" >&2
  exit 1
fi

if [ "${ACTUAL_SHA256}" != "${GTEST_SHA256}" ]; then
  printf 'ERROR: SHA-256 mismatch for %s\n' "${GTEST_URL}" >&2
  printf '  expected: %s\n' "${GTEST_SHA256}" >&2
  printf '  actual:   %s\n' "${ACTUAL_SHA256}" >&2
  exit 1
fi

tar -xzf "${ARCHIVE}" -C "${TMP_DIR}"
SRC_EXTRACTED="${TMP_DIR}/googletest-${GTEST_VER}"
if [ ! -f "${SRC_EXTRACTED}/googletest/src/gtest-all.cc" ] ||
   [ ! -f "${SRC_EXTRACTED}/googletest/src/gtest_main.cc" ] ||
   [ ! -f "${SRC_EXTRACTED}/googletest/include/gtest/gtest.h" ]; then
  printf 'ERROR: unexpected archive layout in %s\n' "${ARCHIVE}" >&2
  exit 1
fi

printf '%s\n' "${GTEST_VER}" > "${SRC_EXTRACTED}/${MARKER_FILE}"

# Atomic replacement of a previously managed installation (never deletes unmanaged dirs)
if [ -e "${DEST_DIR}" ]; then
  BACKUP_DIR="${TMP_DIR}/old-managed-gtest"
  mv -- "${DEST_DIR}" "${BACKUP_DIR}"
fi
if ! mv -- "${SRC_EXTRACTED}" "${DEST_DIR}"; then
  if [ -n "${BACKUP_DIR}" ] && [ -e "${BACKUP_DIR}" ]; then
    mv -- "${BACKUP_DIR}" "${DEST_DIR}" || true
  fi
  printf 'ERROR: failed to move verified GoogleTest into %s\n' "${DEST_DIR}" >&2
  exit 1
fi

printf 'Verified and installed GoogleTest v%s into %s\n' "${GTEST_VER}" "${DEST_DIR}"
