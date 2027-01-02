#!/bin/sh
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Normalize Windows MSYS2 (CLANG64/UCRT64) `llvm-config --link-static --system-libs`
# flags so self-contained `STATIC_LLVM=1` binaries link static `.a` archives for
# zlib/zstd/etc. instead of `.dll.a` import libraries (such as `-lzstd.dll`).
#
# Usage:
#   windows-static-llvm-flags.sh [--libdir DIR] -- [FLAGS...]
#
# Prints normalized flags followed by `__OK__` on stdout, or exits non-zero.
set -eu

libdir=""
while [ "$#" -gt 0 ]; do
  case "$1" in
    --libdir)
      [ "$#" -ge 2 ] || { printf 'ERROR: --libdir requires a path\n' >&2; exit 2; }
      libdir="$2"
      shift 2
      ;;
    --)
      shift
      break
      ;;
    *)
      printf 'ERROR: unknown option: %s\n' "$1" >&2
      exit 2
      ;;
  esac
done

resolve_static_lib() {
  rsl_name="$1"
  for rsl_dir in "$libdir" /clang64/lib /ucrt64/lib /mingw64/lib; do
    if [ -n "$rsl_dir" ] && [ -r "$rsl_dir/lib${rsl_name}.a" ]; then
      printf '%s\n' "$rsl_dir/lib${rsl_name}.a"
      return 0
    fi
  done
  return 1
}

out=""
for raw in "$@"; do
  tok="$(printf '%s' "$raw" | tr -d '\r')"
  case "$tok" in
    -lzstd.dll|-lzstd)
      if st="$(resolve_static_lib zstd)"; then
        out="$out $st"
      else
        printf 'ERROR: STATIC_LLVM=1 on Windows requires static libzstd.a (install mingw-w64-clang-x86_64-zstd)\n' >&2
        exit 1
      fi
      ;;
    -lz.dll|-lz|-lzlib.dll|-lzlib)
      if st="$(resolve_static_lib z)"; then
        out="$out $st"
      else
        printf 'ERROR: STATIC_LLVM=1 on Windows requires static libz.a (install mingw-w64-clang-x86_64-zlib)\n' >&2
        exit 1
      fi
      ;;
    -l*.dll)
      base="${tok#-l}"
      base="${base%.dll}"
      if st="$(resolve_static_lib "$base")"; then
        out="$out $st"
      else
        printf 'ERROR: STATIC_LLVM=1 on Windows refuses DLL import library %s (no lib%s.a found)\n' "$tok" "$base" >&2
        exit 1
      fi
      ;;
    *.dll.a)
      cand="${tok%.dll.a}.a"
      if [ -r "$cand" ]; then
        out="$out $cand"
      else
        printf 'ERROR: STATIC_LLVM=1 on Windows refuses import library %s (missing %s)\n' "$tok" "$cand" >&2
        exit 1
      fi
      ;;
    *)
      out="$out $tok"
      ;;
  esac
done

printf '%s __OK__\n' "$out"
