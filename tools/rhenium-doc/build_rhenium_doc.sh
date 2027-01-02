#!/usr/bin/env bash
set -euo pipefail

# Portable build script for `rhenium-doc` (100% Rhenium source over `std.*`
# + opt-in portable C11 POSIX/Win32 OS shim `runtime/rhenium_os.c`).
# Usage:
#   RHENIUMC=/path/to/rheniumc ./build_rhenium_doc.sh [OUT_DIR] [--target TRIPLE] [--cc CC] [--cflag FLAG]...

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RHENIUM_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
SRC_DIR="$SCRIPT_DIR/src"
STD_DIR="$RHENIUM_ROOT/std"
JSON_DIR="$RHENIUM_ROOT/libs/json"
RUNTIME_DIR="$RHENIUM_ROOT/runtime"
OUT_DIR="$SCRIPT_DIR/build"
if [[ $# -gt 0 && "$1" != --* ]]; then
  OUT_DIR="$1"
  shift
fi

RHENIUMC="${RHENIUMC:-rheniumc}"
CC="${CC:-cc}"
TARGET_ARGS=()
EXTRA_CFLAGS=()
RHN_EXTRA_FLAGS=("--verify-translation")

while [[ $# -gt 0 ]]; do
  case "$1" in
    --target)
      TARGET_ARGS=("--target" "$2")
      shift 2
      ;;
    --cc)
      CC="$2"
      shift 2
      ;;
    --cflag)
      EXTRA_CFLAGS+=("$2")
      shift 2
      ;;
    --cflags)
      # Legacy space-separated flag list (split with globbing disabled).
      set -f
      # shellcheck disable=SC2206
      EXTRA_CFLAGS+=($2)
      set +f
      shift 2
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

mkdir -p "$OUT_DIR"

# 1. Build freestanding (`std.{span,ascii,math,buf,fmt,utf8}`) and hosted (`std.{io,os}`) standard library modules
for pair in \
  "std.span:span.rhn" \
  "std.ascii:ascii.rhn" \
  "std.math:math.rhn" \
  "std.buf:buf.rhn" \
  "std.fmt:fmt.rhn" \
  "std.utf8:utf8.rhn" \
  "std.io:io.rhn" \
  "std.os:os.rhn"
do
  mod="${pair%%:*}"
  rel="${pair##*:}"
  "$RHENIUMC" ${TARGET_ARGS[@]+"${TARGET_ARGS[@]}"} -O2 -g --smt-solver=rhenium --minimal-tcb --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
    -I "$OUT_DIR" \
    --emit-interface="$OUT_DIR/$mod.rhi" \
    --emit-obj="$OUT_DIR/$mod.o" \
    "$STD_DIR/$rel"
done

# 1b. Build verified `json.string` module reused by `rdoc.buf`
"$RHENIUMC" ${TARGET_ARGS[@]+"${TARGET_ARGS[@]}"} -O2 -g --smt-solver=rhenium --minimal-tcb --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-interface="$OUT_DIR/json.string.rhi" \
  --emit-obj="$OUT_DIR/json.string.o" \
  "$JSON_DIR/string.rhn"

# 2. Build all 8 Rhenium modules of `rhenium-doc`
for pair in \
  "rdoc.buf:doc_buf.rhn" \
  "rdoc.highlight:rhn_highlight.rhn" \
  "rdoc.annotations:annotations.rhn" \
  "rdoc.markdown:md_parser.rhn" \
  "rdoc.builtins:builtins_parser.rhn" \
  "rdoc.extract:rhn_doc_extract.rhn" \
  "rdoc.site:doc_site.rhn"
do
  mod="${pair%%:*}"
  file="${pair##*:}"
  "$RHENIUMC" ${TARGET_ARGS[@]+"${TARGET_ARGS[@]}"} -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
    -I "$OUT_DIR" \
    --emit-interface="$OUT_DIR/$mod.rhi" \
    --emit-obj="$OUT_DIR/$mod.o" \
    "$SRC_DIR/$file"
done

"$RHENIUMC" ${TARGET_ARGS[@]+"${TARGET_ARGS[@]}"} -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-obj="$OUT_DIR/rdoc.main.o" \
  "$SRC_DIR/main.rhn"

# 3. Compile opt-in portable C11 OS runtime shim and link
"$CC" -std=c11 -O2 -g -Wall -Wextra -Wpedantic -Werror ${EXTRA_CFLAGS[@]+"${EXTRA_CFLAGS[@]}"} \
  -c "$RUNTIME_DIR/rhenium_os.c" -o "$OUT_DIR/rhenium_os.o"

"$CC" -O2 -g ${EXTRA_CFLAGS[@]+"${EXTRA_CFLAGS[@]}"} \
  "$OUT_DIR/rdoc.main.o" \
  "$OUT_DIR/rdoc.site.o" \
  "$OUT_DIR/rdoc.extract.o" \
  "$OUT_DIR/rdoc.builtins.o" \
  "$OUT_DIR/rdoc.markdown.o" \
  "$OUT_DIR/rdoc.annotations.o" \
  "$OUT_DIR/rdoc.highlight.o" \
  "$OUT_DIR/rdoc.buf.o" \
  "$OUT_DIR/json.string.o" \
  "$OUT_DIR/std.span.o" \
  "$OUT_DIR/std.ascii.o" \
  "$OUT_DIR/std.math.o" \
  "$OUT_DIR/std.buf.o" \
  "$OUT_DIR/std.fmt.o" \
  "$OUT_DIR/std.utf8.o" \
  "$OUT_DIR/std.io.o" \
  "$OUT_DIR/std.os.o" \
  "$OUT_DIR/rhenium_os.o" \
  -o "$OUT_DIR/rhenium-doc"

echo "Built $OUT_DIR/rhenium-doc"
