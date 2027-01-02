#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Portable Linux (manylinux_2_28, glibc <= 2.28) release build pipeline for Rhenium.
#
# Builds self-contained STATIC_LLVM=1 binaries (with -static-libstdc++,
# -static-libgcc, static libz.a and libzstd.a, and zero DT_RPATH/DT_RUNPATH),
# runs full verification + standalone smoke tests + strict ELF portability audit,
# and produces:
#   - rhenium-<VER>-linux-<ARCH>.tar.xz
#   - rhenium_<VER>-<REL>_<DEB_ARCH>.deb
#   - rhenium-<VER>-<REL>.<RPM_ARCH>.rpm
#
# Usage:
#   # Inside the manylinux_2_28 container (CI or local):
#   packaging/linux/build_portable_linux.sh --in-container --version 0.1.0
#
#   # From a Linux host (builds/runs via podman or docker automatically):
#   packaging/linux/build_portable_linux.sh --version 0.1.0 [--out-dir dist]
set -eu
umask 022

SCRIPT_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)"
REPO_ROOT="$(CDPATH='' cd -- "${SCRIPT_DIR}/../.." && pwd -P)"

VERSION=""
RELEASE="1"
OUT_DIR=""
BUILD_DIR="build-portable"
IN_CONTAINER=0
SKIP_CHECK=0
SKIP_PACKAGES=0
MAX_GLIBC="2.28"
JOBS=""
CONTAINER_IMAGE="rhenium-manylinux-2-28:latest"
CONTAINER_ENGINE=""

BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import"

usage() {
  cat >&2 <<'EOF'
Usage: build_portable_linux.sh [OPTIONS]

Options:
  --version VER          Release version (required, e.g. 0.1.0)
  --release REV          Package release revision for .deb/.rpm (default: 1)
  --out-dir DIR          Output directory (default: <repo>/dist)
  --build-dir DIR        Make build directory relative to repo (default: build-portable)
  --max-glibc VER        ELF audit max GLIBC ceiling (default: 2.28)
  --jobs N               Parallel make jobs (default: nproc)
  --in-container         Execute build directly inside current container/host
  --image NAME           Container image tag for host mode (default: rhenium-manylinux-2-28:latest)
  --engine podman|docker Container engine for host mode (auto-detected)
  --skip-check           Skip `make check` unit/cert suite (still runs standalone smoke + ELF audit)
  --skip-packages        Build .tar.xz only (skip .deb and .rpm packaging)
  -h, --help             Show this help
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version)       VERSION="$2"; shift 2 ;;
    --version=*)     VERSION="${1#--version=}"; shift ;;
    --release)       RELEASE="$2"; shift 2 ;;
    --release=*)     RELEASE="${1#--release=}"; shift ;;
    --out-dir)       OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)     OUT_DIR="${1#--out-dir=}"; shift ;;
    --build-dir)     BUILD_DIR="$2"; shift 2 ;;
    --build-dir=*)   BUILD_DIR="${1#--build-dir=}"; shift ;;
    --max-glibc)     MAX_GLIBC="$2"; shift 2 ;;
    --max-glibc=*)   MAX_GLIBC="${1#--max-glibc=}"; shift ;;
    --jobs)          JOBS="$2"; shift 2 ;;
    --jobs=*)        JOBS="${1#--jobs=}"; shift ;;
    --in-container)  IN_CONTAINER=1; shift ;;
    --image)         CONTAINER_IMAGE="$2"; shift 2 ;;
    --image=*)       CONTAINER_IMAGE="${1#--image=}"; shift ;;
    --engine)        CONTAINER_ENGINE="$2"; shift 2 ;;
    --engine=*)      CONTAINER_ENGINE="${1#--engine=}"; shift ;;
    --skip-check)    SKIP_CHECK=1; shift ;;
    --skip-packages) SKIP_PACKAGES=1; shift ;;
    -h|--help)       usage; exit 0 ;;
    *)               printf 'ERROR: unknown option: %s\n' "$1" >&2; usage; exit 2 ;;
  esac
done

[ -n "$VERSION" ] || { printf 'ERROR: --version is required\n' >&2; usage; exit 2; }
VERSION="${VERSION#v}"
case "$VERSION" in
  *"
"*) printf 'ERROR: invalid --version (contains newline)\n' >&2; exit 2 ;;
esac
if ! printf '%s\n' "$VERSION" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
  printf 'ERROR: invalid --version: %s\n' "$VERSION" >&2
  exit 2
fi
if [ -z "$OUT_DIR" ]; then
  OUT_DIR="${REPO_ROOT}/dist"
fi

if [ "$IN_CONTAINER" -eq 0 ] && [ "${RHENIUM_MANYLINUX_CONTAINER:-0}" != "1" ]; then
  if [ -z "$CONTAINER_ENGINE" ]; then
    if command -v podman >/dev/null 2>&1; then
      CONTAINER_ENGINE="podman"
    elif command -v docker >/dev/null 2>&1; then
      CONTAINER_ENGINE="docker"
    else
      printf 'ERROR: neither podman nor docker found (pass --in-container to run directly)\n' >&2
      exit 1
    fi
  fi

  mkdir -p -- "$OUT_DIR"
  OUT_DIR_ABS="$(CDPATH='' cd -- "$OUT_DIR" && pwd -P)"

  if ! "$CONTAINER_ENGINE" image exists "$CONTAINER_IMAGE" 2>/dev/null && \
     ! "$CONTAINER_ENGINE" image inspect "$CONTAINER_IMAGE" >/dev/null 2>&1; then
    printf 'Building %s from packaging/linux/Dockerfile.manylinux_2_28...\n' "$CONTAINER_IMAGE"
    "$CONTAINER_ENGINE" build \
      -f "${SCRIPT_DIR}/Dockerfile.manylinux_2_28" \
      -t "$CONTAINER_IMAGE" \
      "$REPO_ROOT"
  fi

  EXTRA_ARGS=""
  [ "$SKIP_CHECK" -eq 1 ]    && EXTRA_ARGS="${EXTRA_ARGS} --skip-check"
  [ "$SKIP_PACKAGES" -eq 1 ] && EXTRA_ARGS="${EXTRA_ARGS} --skip-packages"
  [ -n "$JOBS" ]             && EXTRA_ARGS="${EXTRA_ARGS} --jobs ${JOBS}"

  SEC_OPTS=""
  if [ "$CONTAINER_ENGINE" = "podman" ]; then
    SEC_OPTS="--security-opt label=disable"
  fi

  # shellcheck disable=SC2086
  exec "$CONTAINER_ENGINE" run --rm ${SEC_OPTS} \
    -v "${REPO_ROOT}:/workspace:rw" \
    -v "${OUT_DIR_ABS}:/out:rw" \
    -w /workspace \
    "$CONTAINER_IMAGE" \
    sh /workspace/packaging/linux/build_portable_linux.sh \
      --in-container \
      --version "$VERSION" \
      --release "$RELEASE" \
      --out-dir /out \
      --build-dir "$BUILD_DIR" \
      --max-glibc "$MAX_GLIBC" \
      ${EXTRA_ARGS}
fi

# -------------------------------------------------------------------------
# In-container portable Linux build
# -------------------------------------------------------------------------
cd "$REPO_ROOT"
mkdir -p -- "$OUT_DIR"
OUT_DIR="$(CDPATH='' cd -- "$OUT_DIR" && pwd -P)"

UNAME_M="$(uname -m)"
case "$UNAME_M" in
  x86_64|amd64)  ARCH="x86_64";  DEB_ARCH="amd64" ;;
  aarch64|arm64) ARCH="aarch64"; DEB_ARCH="arm64" ;;
  *)
    printf 'ERROR: unsupported build architecture: %s\n' "$UNAME_M" >&2
    exit 1
    ;;
esac

if [ -z "$JOBS" ]; then
  JOBS="$(nproc 2>/dev/null || echo 4)"
fi

REAL_LLVM_CONFIG=""
for cand in /usr/bin/llvm-config llvm-config-22 llvm-config-21 llvm-config-20 llvm-config; do
  resolved="$(command -v "$cand" 2>/dev/null || true)"
  if [ -n "$resolved" ] && [ -x "$resolved" ]; then
    REAL_LLVM_CONFIG="$resolved"
    break
  fi
done
[ -n "$REAL_LLVM_CONFIG" ] || { printf 'ERROR: llvm-config not found\n' >&2; exit 1; }

CC_BIN="$(command -v clang || command -v gcc)"
CXX_BIN="$(command -v clang++ || command -v g++)"
AR_BIN="$(command -v llvm-ar || command -v ar)"

# Resolve libclang path for `make check` / `rhenium-c-import` verification
LLVM_LIBDIR="$("$REAL_LLVM_CONFIG" --libdir)"
LIBCLANG=""
for cand in \
  "${LLVM_LIBDIR}/libclang.so" \
  "${LLVM_LIBDIR}/libclang.so.22" \
  "${LLVM_LIBDIR}/libclang.so.21" \
  "${LLVM_LIBDIR}/libclang.so.20" \
  "/usr/lib64/libclang.so" \
  "/usr/lib64/libclang.so.22" \
  "/usr/lib64/libclang.so.21" \
  "/usr/lib64/libclang.so.20"; do
  if [ -r "$cand" ]; then
    LIBCLANG="$cand"
    break
  fi
done
if [ -z "$LIBCLANG" ]; then
  LIBCLANG="$(find "$LLVM_LIBDIR" /usr/lib64 /usr/lib -maxdepth 3 \( -name 'libclang.so*' -o -name 'libclang-*.so*' \) 2>/dev/null | LC_ALL=C sort | head -n 1 || true)"
fi

export RHENIUM_REAL_LLVM_CONFIG="$REAL_LLVM_CONFIG"
export RHENIUM_CC="$CC_BIN"
export RHENIUM_CXX="$CXX_BIN"
export RHENIUM_AR="$AR_BIN"
if [ -n "$LIBCLANG" ]; then
  export RHENIUM_LIBCLANG="$LIBCLANG"
fi

PORTABLE_LLVM_CONFIG="${SCRIPT_DIR}/llvm-config-portable.sh"

# On AlmaLinux 8, clang-22 natively selects its paired gcc-toolset libstdc++
# (static libstdc++.a / libgcc.a). Suppress unused-arg warnings on C links (rhenium-doc).
PORTABLE_CXXFLAGS=""
LINKER_FLAG=""
CLANG_QUNUSED=""
if printf '%s\n' "$CXX_BIN" | grep -q 'clang'; then
  CLANG_QUNUSED="-Qunused-arguments"
  if command -v ld.lld >/dev/null 2>&1; then
    LINKER_FLAG="-fuse-ld=lld"
  fi
fi

PORTABLE_LDFLAGS="${CLANG_QUNUSED} ${LINKER_FLAG} -static-libstdc++ -static-libgcc -Wl,--as-needed -Wl,--gc-sections"

printf '=== Building Rhenium %s for linux-%s (manylinux_2_28, max GLIBC_%s) ===\n' \
  "$VERSION" "$ARCH" "$MAX_GLIBC"
printf '  CXX:          %s %s\n' "$CXX_BIN" "$PORTABLE_CXXFLAGS"
printf '  LLVM_CONFIG:  %s (wrapping %s, LLVM %s)\n' \
  "$PORTABLE_LLVM_CONFIG" "$REAL_LLVM_CONFIG" "$("$REAL_LLVM_CONFIG" --version)"
printf '  TARGETS:      %s\n' "$("$REAL_LLVM_CONFIG" --targets-built)"
printf '  SYSTEM LIBS:  %s\n' "$("$PORTABLE_LLVM_CONFIG" --link-static --system-libs core target passes scalaropts x86 aarch64)"

# Verify static LLVM archives (including RISCV) exist before building
"$PORTABLE_LLVM_CONFIG" --link-static --libfiles core target passes scalaropts x86 aarch64 riscv >/dev/null

# Ensure GoogleTest is available if running `make check`
GTEST_ARG=""
if [ "$SKIP_CHECK" -eq 0 ]; then
  if [ ! -f /usr/include/gtest/gtest.h ] && [ ! -f "${REPO_ROOT}/.deps/googletest/googletest/include/gtest/gtest.h" ]; then
    sh "${REPO_ROOT}/scripts/fetch-gtest.sh"
  fi
  if [ -f "${REPO_ROOT}/.deps/googletest/googletest/include/gtest/gtest.h" ]; then
    GTEST_ARG="GTEST_DIR=${REPO_ROOT}/.deps/googletest"
  fi
fi

MAKE_GOALS="all"
if [ "$SKIP_CHECK" -eq 0 ]; then
  MAKE_GOALS="all check"
fi

# Note: LIBCLANG_RPATH= suppresses build-container DT_RUNPATH in rhenium-c-import.
# shellcheck disable=SC2086
RHENIUM_REQUIRE_RISCV_TEST=1 make -j"$JOBS" \
  BUILD_DIR="$BUILD_DIR" \
  CXX="$CXX_BIN" \
  CC="$CC_BIN" \
  AR="$AR_BIN" \
  LLVM_CONFIG="$PORTABLE_LLVM_CONFIG" \
  STATIC_LLVM=1 \
  ENABLE_C_IMPORT=1 \
  REQUIRE_NODE=1 \
  LIBCLANG_RPATH= \
  EXTRA_CXXFLAGS="$PORTABLE_CXXFLAGS" \
  EXTRA_LDFLAGS="$PORTABLE_LDFLAGS" \
  STAGE0_EXTRA_CXXFLAGS="$PORTABLE_CXXFLAGS" \
  STAGE0_EXTRA_LDFLAGS="$PORTABLE_LDFLAGS" \
  ${GTEST_ARG} \
  ${MAKE_GOALS}

# -------------------------------------------------------------------------
# Stage release tree & run strict ELF portability gate
# -------------------------------------------------------------------------
PKG="rhenium-${VERSION}-linux-${ARCH}"
STAGE_PARENT="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-stage.XXXXXX")"
cleanup() {
  rm -rf -- "$STAGE_PARENT"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

STAGE="${STAGE_PARENT}/${PKG}"
mkdir -p -- \
  "${STAGE}/bin" \
  "${STAGE}/share/rhenium/std" \
  "${STAGE}/share/rhenium/runtime" \
  "${STAGE}/share/doc/rhenium/examples"

make \
  BUILD_DIR="$BUILD_DIR" \
  CXX="$CXX_BIN" \
  CC="$CC_BIN" \
  AR="$AR_BIN" \
  LLVM_CONFIG="$PORTABLE_LLVM_CONFIG" \
  STATIC_LLVM=1 \
  ENABLE_C_IMPORT=1 \
  LIBCLANG_RPATH= \
  EXTRA_CXXFLAGS="$PORTABLE_CXXFLAGS" \
  EXTRA_LDFLAGS="$PORTABLE_LDFLAGS" \
  STAGE0_EXTRA_CXXFLAGS="$PORTABLE_CXXFLAGS" \
  STAGE0_EXTRA_LDFLAGS="$PORTABLE_LDFLAGS" \
  DESTDIR="" \
  PREFIX="$STAGE" \
  install

# Strip debug sections cleanly without touching symbol versions
if command -v strip >/dev/null 2>&1; then
  for bin in $BINS; do
    strip --strip-unneeded "${STAGE}/bin/${bin}" 2>/dev/null || strip "${STAGE}/bin/${bin}" || true
  done
fi

# Strict ELF portability audit BEFORE packaging
sh "${SCRIPT_DIR}/audit_portable_elf.sh" \
  --max-glibc "$MAX_GLIBC" \
  --arch "$ARCH" \
  --dir "${STAGE}/bin" \
  --require-all

# Copy docs & licenses (`make install` already installs bins, std/ifaces, std/, lib/rhenium, runtime/, examples/)
for doc in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md GOVERNANCE.md README.md; do
  [ -f "${REPO_ROOT}/${doc}" ] && install -m 0644 -- "${REPO_ROOT}/${doc}" "${STAGE}/share/doc/rhenium/${doc}"
done

TARBALL="${OUT_DIR}/${PKG}.tar.xz"
tar --numeric-owner --owner=0 --group=0 -C "$STAGE_PARENT" -cJf "$TARBALL" "$PKG"
printf 'Built release tarball: %s\n' "$TARBALL"

# -------------------------------------------------------------------------
# Standalone tarball smoke test (no dynamic libLLVM fallback)
# -------------------------------------------------------------------------
SMOKE="${STAGE_PARENT}/smoke"
mkdir -p -- "$SMOKE"
tar -C "$SMOKE" -xJf "$TARBALL"
SMOKE_BIN="${SMOKE}/${PKG}/bin"

# shellcheck disable=SC2016
env RHENIUM_LLVM_LIBRARY="/nonexistent/libLLVM.so" sh -eu -c '
  SMOKE_BIN="$1"
  SMOKE="$2"
  REPO="$3"
  EXPECT_VER="$4"
  ACTUAL_VER="$("$SMOKE_BIN/rheniumc" --version)"
  if [ "$ACTUAL_VER" != "rheniumc ${EXPECT_VER}" ] && [ "$ACTUAL_VER" != "rheniumc ${EXPECT_VER%%-*}" ]; then
    printf "ERROR: rheniumc --version mismatch: expected '\''rheniumc %s'\'', got '\''%s'\''\n" "$EXPECT_VER" "$ACTUAL_VER" >&2
    exit 1
  fi
  "$SMOKE_BIN/rheniumc" --check --minimal-tcb --explain-proof \
    --emit-certificate="$SMOKE/binary_search.rhcert" "$REPO/examples/binary_search.rhn"
  "$SMOKE_BIN/rhenium-verify-cert" --minimal-tcb "$SMOKE/binary_search.rhcert"
  "$SMOKE_BIN/rheniumc" -O2 --target=aarch64-none-elf --no-abort-alloc \
    --max-stack-bytes=256 --minimal-tcb \
    --emit-obj="$SMOKE/bs_a64.o" "$REPO/examples/binary_search.rhn"
  test -s "$SMOKE/bs_a64.o"
  "$SMOKE_BIN/rheniumc" -O2 --target=riscv64-unknown-elf --no-abort-alloc \
    --max-stack-bytes=256 --minimal-tcb \
    --emit-obj="$SMOKE/bs_rv64.o" "$REPO/examples/binary_search.rhn"
  test -s "$SMOKE/bs_rv64.o"
  "$SMOKE_BIN/rhenium-fmt" --check "$REPO/examples/binary_search.rhn"
  # Verify installed std/ interfaces are discovered automatically with zero -I flags
  printf "%s\n" \
    "module portable_std_smoke;" \
    "import std.fmt;" \
    "pub u64 parse_or_zero(const u8[] s) {" \
    "    match fmt.parse_u64(s) {" \
    "        .ok(v) => {" \
    "            return v;" \
    "        }" \
    "        .err(_) => {" \
    "            return 0;" \
    "        }" \
    "    }" \
    "}" > "$SMOKE/std_smoke.rhn"
  ( cd "$SMOKE" && env -u RHENIUM_MODULE_PATH "$SMOKE_BIN/rheniumc" --check "$SMOKE/std_smoke.rhn" )
' -- "$SMOKE_BIN" "$SMOKE" "$REPO_ROOT" "$VERSION"
printf 'Standalone tarball smoke test PASSED.\n'

# -------------------------------------------------------------------------
# Build native .deb and .rpm packages from audited binaries
# -------------------------------------------------------------------------
if [ "$SKIP_PACKAGES" -eq 0 ]; then
  sh "${REPO_ROOT}/packaging/deb/build_deb.sh" \
    --version "$VERSION" \
    --release "$RELEASE" \
    --arch "$DEB_ARCH" \
    --bin-dir "${STAGE}/bin" \
    --std-ifaces-dir "${STAGE}/share/rhenium/std/ifaces" \
    --lib-dir "${STAGE}/lib/rhenium" \
    --repo-root "$REPO_ROOT" \
    --out-dir "$OUT_DIR" \
    --min-glibc "$MAX_GLIBC"

  if command -v rpmbuild >/dev/null 2>&1; then
    sh "${REPO_ROOT}/packaging/rpm/build_rpm.sh" \
      --version "$VERSION" \
      --release "$RELEASE" \
      --arch "$ARCH" \
      --bin-dir "${STAGE}/bin" \
      --std-ifaces-dir "${STAGE}/share/rhenium/std/ifaces" \
      --lib-dir "${STAGE}/lib/rhenium" \
      --repo-root "$REPO_ROOT" \
      --out-dir "$OUT_DIR" \
      --min-glibc "$MAX_GLIBC"
  fi
fi

printf 'Portable Linux release artifacts ready in %s\n' "$OUT_DIR"
