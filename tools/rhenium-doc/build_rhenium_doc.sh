#!/usr/bin/env bash
set -euo pipefail

# Portable build script for `rhenium-doc` (6 verified Rhenium modules + thin C11 I/O shell).
# Usage:
#   RHENIUMC=/path/to/rheniumc ./build_rhenium_doc.sh [OUT_DIR] [--target TRIPLE] [--cc CC] [--cflags FLAGS]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC_DIR="$SCRIPT_DIR/src"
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
      RHN_EXTRA_FLAGS=()
      shift 2
      ;;
    --cc)
      CC="$2"
      shift 2
      ;;
    --cflags)
      # shellcheck disable=SC2206
      EXTRA_CFLAGS+=($2)
      shift 2
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

mkdir -p "$OUT_DIR"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  --emit-interface="$OUT_DIR/rdoc.buf.rhi" \
  --emit-obj="$OUT_DIR/doc_buf.o" \
  "$SRC_DIR/doc_buf.rhn"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-interface="$OUT_DIR/rdoc.highlight.rhi" \
  --emit-obj="$OUT_DIR/rhn_highlight.o" \
  "$SRC_DIR/rhn_highlight.rhn"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-interface="$OUT_DIR/rdoc.markdown.rhi" \
  --emit-obj="$OUT_DIR/md_parser.o" \
  "$SRC_DIR/md_parser.rhn"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-interface="$OUT_DIR/rdoc.builtins.rhi" \
  --emit-obj="$OUT_DIR/builtins_parser.o" \
  "$SRC_DIR/builtins_parser.rhn"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-interface="$OUT_DIR/rdoc.extract.rhi" \
  --emit-obj="$OUT_DIR/rhn_doc_extract.o" \
  "$SRC_DIR/rhn_doc_extract.rhn"

"$RHENIUMC" "${TARGET_ARGS[@]}" -O2 -g --no-abort-alloc "${RHN_EXTRA_FLAGS[@]}" \
  -I "$OUT_DIR" \
  --emit-header="$OUT_DIR/doc_site.h" \
  --emit-obj="$OUT_DIR/doc_site.o" \
  "$SRC_DIR/doc_site.rhn"

"$CC" -std=c11 -O2 -g -Wall -Wextra -Werror "${EXTRA_CFLAGS[@]}" \
  -I "$OUT_DIR" \
  "$SRC_DIR/main.c" \
  "$OUT_DIR/doc_buf.o" \
  "$OUT_DIR/rhn_highlight.o" \
  "$OUT_DIR/md_parser.o" \
  "$OUT_DIR/builtins_parser.o" \
  "$OUT_DIR/rhn_doc_extract.o" \
  "$OUT_DIR/doc_site.o" \
  -o "$OUT_DIR/rhenium-doc"

echo "Built $OUT_DIR/rhenium-doc"
