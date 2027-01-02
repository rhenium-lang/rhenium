#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Build a native Debian/Ubuntu .deb package for Rhenium (amd64 or arm64).
#
# Works cleanly with `dpkg-deb` when available, and falls back seamlessly to
# standard GNU `ar` + `tar` + `xz` on non-Debian hosts (Fedora, RHEL, AlmaLinux,
# CentOS) with zero external Debian packaging dependencies.
#
# Usage:
#   build_deb.sh --version VER --arch amd64|arm64 --bin-dir DIR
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
Usage: build_deb.sh --version VER --arch amd64|arm64 --bin-dir DIR [OPTIONS]

Options:
  --version VER         Upstream version (e.g. 0.1.0)
  --arch ARCH           Target Debian arch: amd64 (or x86_64) / arm64 (or aarch64)
  --bin-dir DIR         Directory containing the 6 built Rhenium ELF binaries
  --std-ifaces-dir DIR  Optional directory containing compiled std/*.rhi interfaces
  --lib-dir DIR         Optional directory containing librhenium_{std_core,std_hosted,os_runtime}.a
  --repo-root DIR       Rhenium source tree root (default: auto-detected)
  --out-dir DIR         Output directory for .deb file (default: ./dist)
  --release REV         Debian package revision (default: 1)
  --min-glibc VER       Minimum libc6 version dependency (default: 2.28)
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

VERSION="${VERSION#v}"
case "${VERSION}${RELEASE}${MIN_GLIBC}" in
  *"
"*) printf 'ERROR: version/release/min-glibc must not contain newlines\n' >&2; exit 2 ;;
esac
if ! printf '%s\n' "$VERSION" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+([~.-][0-9A-Za-z.]+)?$'; then
  printf 'ERROR: invalid version: %s\n' "$VERSION" >&2
  exit 2
fi
if ! printf '%s\n' "$RELEASE" | grep -Eq '^[0-9A-Za-z.+~]+$'; then
  printf 'ERROR: invalid release revision: %s\n' "$RELEASE" >&2
  exit 2
fi
if ! printf '%s\n' "$MIN_GLIBC" | grep -Eq '^[0-9]+\.[0-9]+(\.[0-9]+)?$'; then
  printf 'ERROR: invalid --min-glibc: %s\n' "$MIN_GLIBC" >&2
  exit 2
fi

# Debian sorts prereleases (`-rc.1`) below release when written as `~rc.1`
DEB_UPSTREAM_VER="$(printf '%s\n' "$VERSION" | sed 's/-/~/')"
DEB_VERSION="${DEB_UPSTREAM_VER}-${RELEASE}"

case "$ARCH" in
  amd64|x86_64)  DEB_ARCH="amd64" ;;
  arm64|aarch64) DEB_ARCH="arm64" ;;
  *)
    printf 'ERROR: unsupported arch: %s (expected amd64/x86_64 or arm64/aarch64)\n' "$ARCH" >&2
    exit 2
    ;;
esac

[ -d "$BIN_DIR" ]   || { printf 'ERROR: --bin-dir not found: %s\n' "$BIN_DIR" >&2; exit 1; }
[ -d "$REPO_ROOT" ] || { printf 'ERROR: --repo-root not found: %s\n' "$REPO_ROOT" >&2; exit 1; }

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

if [ -z "$OUT_DIR" ]; then
  OUT_DIR="${REPO_ROOT}/dist"
fi
mkdir -p -- "$OUT_DIR"

for bin in $BINS; do
  if [ ! -f "${BIN_DIR}/${bin}" ] || [ ! -x "${BIN_DIR}/${bin}" ]; then
    printf 'ERROR: missing executable binary: %s/%s\n' "$BIN_DIR" "$bin" >&2
    exit 1
  fi
done

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-deb.XXXXXX")"
cleanup() {
  rm -rf -- "$TMP_DIR"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

STAGE="${TMP_DIR}/pkg"
mkdir -p -- \
  "${STAGE}/DEBIAN" \
  "${STAGE}/usr/bin" \
  "${STAGE}/usr/share/rhenium/std/core" \
  "${STAGE}/usr/share/rhenium/runtime" \
  "${STAGE}/usr/share/doc/rhenium/examples"

# 1. Install binaries
for bin in $BINS; do
  install -m 0755 -- "${BIN_DIR}/${bin}" "${STAGE}/usr/bin/${bin}"
done

# 2. Install standard library sources, compiled `.rhi` interfaces, runtime archives & C11 OS shim
if [ -d "${REPO_ROOT}/std" ]; then
  for f in "${REPO_ROOT}/std/"*.rhn; do
    [ -f "$f" ] || continue
    install -m 0644 -- "$f" "${STAGE}/usr/share/rhenium/std/$(basename -- "$f")"
  done
  for f in "${REPO_ROOT}/std/core/"*.rhn; do
    [ -f "$f" ] || continue
    install -m 0644 -- "$f" "${STAGE}/usr/share/rhenium/std/core/$(basename -- "$f")"
  done
fi

if [ -n "$STD_IFACES_DIR" ] && [ -d "$STD_IFACES_DIR" ]; then
  mkdir -p -- "${STAGE}/usr/share/rhenium/std/ifaces"
  for f in "${STD_IFACES_DIR}/"*.rhi "${STD_IFACES_DIR}/"*.rhidoc; do
    [ -f "$f" ] || continue
    install -m 0644 -- "$f" "${STAGE}/usr/share/rhenium/std/ifaces/$(basename -- "$f")"
  done
fi

if [ -n "$LIB_DIR" ] && [ -d "$LIB_DIR" ]; then
  for lib in librhenium_std_core.a librhenium_std_hosted.a librhenium_os_runtime.a; do
    if [ -f "${LIB_DIR}/${lib}" ]; then
      mkdir -p -- "${STAGE}/usr/lib/rhenium"
      install -m 0644 -- "${LIB_DIR}/${lib}" "${STAGE}/usr/lib/rhenium/${lib}"
    fi
  done
fi

if [ -d "${REPO_ROOT}/runtime" ]; then
  for f in rhenium_os.c rhenium_os.h; do
    if [ -f "${REPO_ROOT}/runtime/${f}" ]; then
      install -m 0644 -- "${REPO_ROOT}/runtime/${f}" "${STAGE}/usr/share/rhenium/runtime/${f}"
    fi
  done
fi

# 3. Install examples
if [ -d "${REPO_ROOT}/examples" ]; then
  for f in "${REPO_ROOT}/examples/"*.rhn "${REPO_ROOT}/examples/README.md"; do
    [ -f "$f" ] || continue
    install -m 0644 -- "$f" "${STAGE}/usr/share/doc/rhenium/examples/$(basename -- "$f")"
  done
fi

# 4. Install documentation and licenses + Debian copyright file
for doc in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md GOVERNANCE.md README.md; do
  if [ -f "${REPO_ROOT}/${doc}" ]; then
    install -m 0644 -- "${REPO_ROOT}/${doc}" "${STAGE}/usr/share/doc/rhenium/${doc}"
  fi
done

cat > "${STAGE}/usr/share/doc/rhenium/copyright" <<'EOF'
Format: https://www.debian.org/doc/packaging-manuals/copyright-format/1.0/
Upstream-Name: rhenium
Upstream-Contact: Rhenium Maintainers <packages@rhenium-lang.org>
Source: https://github.com/rhenium-lang/rhenium
Comment:
 This binary package distributes statically linked toolchain binaries
 (STATIC_LLVM=1) that incorporate LLVM (Apache-2.0 with LLVM-exception and
 legacy NCSA, plus embedded LLVMSupport BSD-3-Clause, BSD-2-Clause, and
 Unicode-DFS-2015 components), Zstandard (BSD-3-Clause), zlib (Zlib), and
 GCC runtime libraries (libstdc++/libgcc under GPL-3.0-or-later with
 GCC-exception-3.1, compiled with Clang). Complete verbatim third-party
 notices and license texts are installed in:
   /usr/share/doc/rhenium/THIRD_PARTY_NOTICES.md

Files: *
Copyright: 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
License: Apache-2.0 or Expat
 Full license texts are installed in /usr/share/doc/rhenium/LICENSE-APACHE
 and /usr/share/doc/rhenium/LICENSE-MIT.
EOF
chmod 0644 "${STAGE}/usr/share/doc/rhenium/copyright"

# Compute Installed-Size in KiB (excluding DEBIAN/)
INSTALLED_KB="$(du -sk "${STAGE}/usr" | awk '{print $1}')"

# Generate md5sums for dpkg --verify
(
  cd "${STAGE}"
  find usr -type f | LC_ALL=C sort | while IFS= read -r rel; do
    md5sum -- "$rel"
  done
) > "${STAGE}/DEBIAN/md5sums"
chmod 0644 "${STAGE}/DEBIAN/md5sums"

cat > "${STAGE}/DEBIAN/control" <<EOF
Package: rhenium
Version: ${DEB_VERSION}
Section: devel
Priority: optional
Architecture: ${DEB_ARCH}
Maintainer: Rhenium Maintainers <packages@rhenium-lang.org>
Homepage: https://rhenium-lang.org
Installed-Size: ${INSTALLED_KB}
Depends: libc6 (>= ${MIN_GLIBC})
Recommends: gcc | clang, binutils
Suggests: libclang1-20 | libclang1
Description: Statically verified systems programming language toolchain
 Rhenium compiles bounds- and overflow-proved systems code directly to native
 object files and executables with zero runtime bounds checks and no runtime
 library, plus offline-verifiable proof certificates.
 .
 This package installs rheniumc, rhenium-fmt, rhenium-lsp, rhenium-verify-cert,
 rhenium-doc, rhenium-c-import, the verified standard library sources, and
 example programs.
EOF
chmod 0644 "${STAGE}/DEBIAN/control"

DEB_FILE="${OUT_DIR}/rhenium_${DEB_VERSION}_${DEB_ARCH}.deb"
TMP_DEB="${TMP_DIR}/out.deb"

if command -v dpkg-deb >/dev/null 2>&1; then
  dpkg-deb --root-owner-group -Zxz --build "${STAGE}" "${TMP_DEB}" >/dev/null
else
  # Pure ar + tar + xz fallback (identical Debian 2.0 binary package format)
  command -v ar  >/dev/null 2>&1 || { printf 'ERROR: neither dpkg-deb nor ar is available\n' >&2; exit 1; }
  command -v tar >/dev/null 2>&1 || { printf 'ERROR: tar is required\n' >&2; exit 1; }
  command -v xz  >/dev/null 2>&1 || { printf 'ERROR: xz is required\n' >&2; exit 1; }

  AR_DIR="${TMP_DIR}/ar"
  mkdir -p -- "${AR_DIR}"
  printf '2.0\n' > "${AR_DIR}/debian-binary"

  # Reproducible timestamp if SOURCE_DATE_EPOCH is set
  MTIME_FLAG=""
  if [ -n "${SOURCE_DATE_EPOCH:-}" ]; then
    MTIME_FLAG="--mtime=@${SOURCE_DATE_EPOCH}"
  fi

  # control.tar.xz (write .tar first so tar errors are never masked by a pipe)
  (
    cd "${STAGE}/DEBIAN"
    # shellcheck disable=SC2086
    tar --format=gnu --numeric-owner --owner=0 --group=0 --sort=name ${MTIME_FLAG} \
      -cf "${AR_DIR}/control.tar" .
  )
  xz -6 -T0 "${AR_DIR}/control.tar"

  # data.tar.xz
  (
    cd "${STAGE}"
    # shellcheck disable=SC2086
    tar --format=gnu --numeric-owner --owner=0 --group=0 --sort=name ${MTIME_FLAG} \
      -cf "${AR_DIR}/data.tar" ./usr
  )
  xz -6 -T0 "${AR_DIR}/data.tar"

  # GNU ar creates a valid Debian archive (member order MUST be:
  # debian-binary, control.tar.xz, data.tar.xz)
  (
    cd "${AR_DIR}"
    ar rcD "${TMP_DEB}" debian-binary control.tar.xz data.tar.xz 2>/dev/null || \
      ar rc "${TMP_DEB}" debian-binary control.tar.xz data.tar.xz
  )
fi

mv -f -- "${TMP_DEB}" "${DEB_FILE}"
printf 'Built Debian package: %s\n' "${DEB_FILE}"
