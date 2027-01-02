#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Portable Linux llvm-config wrapper for self-contained STATIC_LLVM=1 builds.
#
# Normalizes `--ldflags` and `--link-static --system-libs` so that:
#   - No build-container DT_RPATH / DT_RUNPATH leaks into release binaries.
#   - Non-glibc compression libraries (`-lz`, `-lzstd`) resolve strictly to
#     static archives (`libz.a`, `libzstd.a`) rather than shared objects.
#   - Optional host libraries unused by Rhenium (`-lxml2`, `-ltinfo`, `-ledit`,
#     `-lffi`, `-lz3`) are never dynamically linked (fail-closed at link time
#     if any symbol were unexpectedly referenced).
#
# Environment:
#   RHENIUM_REAL_LLVM_CONFIG  Path to underlying llvm-config binary (required
#                             unless `llvm-config` is on PATH)
#   RHENIUM_STATIC_ZLIB_LIB   Optional explicit path to libz.a
#   RHENIUM_STATIC_ZSTD_LIB   Optional explicit path to libzstd.a
set -eu

SELF_DIR="$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)"
SELF_PATH="${SELF_DIR}/$(basename -- "$0")"

REAL_CFG="${RHENIUM_REAL_LLVM_CONFIG:-}"
if [ -z "$REAL_CFG" ]; then
  for cand in /usr/bin/llvm-config llvm-config-22 llvm-config-21 llvm-config-20 llvm-config; do
    resolved="$(command -v "$cand" 2>/dev/null || true)"
    if [ -n "$resolved" ] && [ "$resolved" != "$SELF_PATH" ] && [ -x "$resolved" ]; then
      REAL_CFG="$resolved"
      break
    fi
  done
fi

if [ -z "$REAL_CFG" ] || [ ! -x "$REAL_CFG" ]; then
  printf 'ERROR: llvm-config-portable.sh could not locate real llvm-config (set RHENIUM_REAL_LLVM_CONFIG)\n' >&2
  exit 1
fi

is_static_ar() {
  isa_f="$1"
  [ -f "$isa_f" ] && [ -r "$isa_f" ] || return 1
  isa_hdr="$(od -An -tx1 -N8 "$isa_f" 2>/dev/null | tr -d ' \n' || true)"
  [ "$isa_hdr" = "213c617263683e0a" ]
}

find_static_lib() {
  fsl_override="$1"
  fsl_name="$2"
  if [ -n "$fsl_override" ]; then
    if is_static_ar "$fsl_override"; then
      printf '%s\n' "$fsl_override"
      return 0
    fi
    printf 'ERROR: static archive override is invalid: %s\n' "$fsl_override" >&2
    return 1
  fi
  for fsl_cand in \
    "/usr/local/lib64/${fsl_name}" \
    "/usr/local/lib/${fsl_name}" \
    "/usr/lib64/${fsl_name}" \
    "/usr/lib/x86_64-linux-gnu/${fsl_name}" \
    "/usr/lib/aarch64-linux-gnu/${fsl_name}" \
    "/usr/lib/${fsl_name}"; do
    if is_static_ar "$fsl_cand"; then
      printf '%s\n' "$fsl_cand"
      return 0
    fi
  done
  printf 'ERROR: required static archive %s not found\n' "$fsl_name" >&2
  return 1
}

HAS_LDFLAGS=0
HAS_SYSLIBS=0
for arg in "$@"; do
  case "$arg" in
    --ldflags)     HAS_LDFLAGS=1 ;;
    --system-libs) HAS_SYSLIBS=1 ;;
  esac
done

if [ "$HAS_LDFLAGS" -eq 1 ] && [ "$HAS_SYSLIBS" -eq 1 ]; then
  printf 'ERROR: llvm-config-portable.sh refuses combined --ldflags and --system-libs; invoke separately\n' >&2
  exit 2
fi

if [ "$HAS_LDFLAGS" -eq 1 ] && [ "$HAS_SYSLIBS" -eq 0 ]; then
  raw="$("$REAL_CFG" "$@")"
  out=""
  skip_next=0
  for tok in $raw; do
    if [ "$skip_next" -eq 1 ]; then
      skip_next=0
      continue
    fi
    case "$tok" in
      -Wl,-rpath,*|-Wl,--rpath,*|-Wl,-rpath=*|-rpath=*|--rpath=*)
        continue
        ;;
      -rpath|--rpath|-Wl,-rpath|-Wl,--rpath)
        skip_next=1
        continue
        ;;
      *)
        out="${out}${out:+ }${tok}"
        ;;
    esac
  done
  printf '%s\n' "$out"
  exit 0
fi

if [ "$HAS_SYSLIBS" -eq 1 ] && [ "$HAS_LDFLAGS" -eq 0 ]; then
  raw="$("$REAL_CFG" "$@")"
  out=""
  for tok in $raw; do
    case "$tok" in
      -lc|-lm|-ldl|-lpthread|-lrt)
        out="${out}${out:+ }${tok}"
        ;;
      -lz)
        zlib_a="$(find_static_lib "${RHENIUM_STATIC_ZLIB_LIB:-}" "libz.a")"
        out="${out}${out:+ }${zlib_a}"
        ;;
      -lzstd)
        zstd_a="$(find_static_lib "${RHENIUM_STATIC_ZSTD_LIB:-}" "libzstd.a")"
        out="${out}${out:+ }${zstd_a}"
        ;;
      -lxml2|-ltinfo|-lncurses|-lncursesw|-ledit|-lffi|-lz3|-lcurl)
        # Unused by Rhenium STATIC_LLVM=1 codegen; omit so dynamic libs never leak.
        continue
        ;;
      *.a)
        if is_static_ar "$tok"; then
          out="${out}${out:+ }${tok}"
        else
          printf 'ERROR: non-archive .a token in llvm-config --system-libs: %s\n' "$tok" >&2
          exit 1
        fi
        ;;
      *)
        printf 'ERROR: unexpected library token in llvm-config --system-libs: %s\n' "$tok" >&2
        exit 1
        ;;
    esac
  done
  printf '%s\n' "$out"
  exit 0
fi

exec "$REAL_CFG" "$@"
