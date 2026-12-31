#!/usr/bin/env bash
set -euo pipefail

# End-to-end Rhenium documentation site, Agent Markdown, and doctest builder (zero Python).
# Usage:
#   RHENIUMC=/path/to/rheniumc RHENIUM_DOC=/path/to/rhenium-doc \
#   RHENIUM_DOCTEST=/path/to/rhenium-doctest ./build_site.sh [OUT_ROOT]
#
# Optional: set STD_IFACE_DIR and JSON_IFACE_DIR to reuse prebuilt `.rhi` interfaces
# (avoids regenerating `.rhi`/`.o` when invoked from `make docs`).

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
RHENIUM_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd -P)"
OUT_ROOT="${1:-$RHENIUM_ROOT/docs/generated}"

# Canonicalize a path even if its leaf directory does not exist yet (zero Python).
canon_path() {
  local p="$1"
  if [[ "$p" != /* ]]; then
    p="$PWD/$p"
  fi
  local cur="$p"
  local suffix=""
  while [[ ! -d "$cur" ]]; do
    local base="${cur##*/}"
    local parent="${cur%/*}"
    [[ -z "$parent" ]] && parent="/"
    if [[ -n "$base" && "$base" != "." ]]; then
      suffix="/$base$suffix"
    fi
    [[ "$parent" == "$cur" ]] && break
    cur="$parent"
  done
  local resolved
  resolved="$(cd "$cur" && pwd -P)"
  if [[ "$resolved" == "/" ]]; then
    printf '%s\n' "${suffix:-/}"
  else
    printf '%s%s\n' "$resolved" "$suffix"
  fi
}

paths_overlap() {
  local a="$1"
  local b="$2"
  [[ "$a" == "$b" || "$a" == "$b"/* || "$b" == "$a"/* ]]
}

OUT_ROOT_ABS="$(canon_path "$OUT_ROOT")"
if [[ "$OUT_ROOT_ABS" == "/" || "$OUT_ROOT_ABS" == "$RHENIUM_ROOT" || "$OUT_ROOT_ABS" == "$RHENIUM_ROOT/docs" ]]; then
  echo "ERROR: refusing unsafe OUT_ROOT '$OUT_ROOT' (resolves to '$OUT_ROOT_ABS')" >&2
  exit 2
fi

DOC_IR_DIR="$OUT_ROOT_ABS/docir"
SITE_DIR="$OUT_ROOT_ABS/site"
AGENT_DIR="$OUT_ROOT_ABS/agent-docs"
DOCTESTS_JSONL="$OUT_ROOT_ABS/doctests.jsonl"

for protected in \
  "$RHENIUM_ROOT/docs/site" \
  "$RHENIUM_ROOT/spec" \
  "$RHENIUM_ROOT/src" \
  "$RHENIUM_ROOT/std" \
  "$RHENIUM_ROOT/libs" \
  "$RHENIUM_ROOT/runtime" \
  "$RHENIUM_ROOT/examples" \
  "$RHENIUM_ROOT/tests" \
  "$RHENIUM_ROOT/benchmarks" \
  "$RHENIUM_ROOT/tools"; do
  for out_sub in "$OUT_ROOT_ABS" "$DOC_IR_DIR" "$SITE_DIR" "$AGENT_DIR"; do
    if paths_overlap "$out_sub" "$protected"; then
      echo "ERROR: output directory '$out_sub' overlaps protected source path '$protected'" >&2
      exit 2
    fi
  done
done

RHENIUMC="${RHENIUMC:-rheniumc}"
RHENIUM_DOC="${RHENIUM_DOC:-$SCRIPT_DIR/build/rhenium-doc}"
RHENIUM_DOCTEST="${RHENIUM_DOCTEST:-rhenium-doctest}"

rm -rf "$DOC_IR_DIR" "$SITE_DIR" "$AGENT_DIR"
mkdir -p "$DOC_IR_DIR" "$SITE_DIR" "$AGENT_DIR"

# 1. Extract compiler-authoritative RHNDOC1 IR for std.*, libs/json/*, and showcase modules
emit_dep_module() {
  local mod="$1"
  local docir="$2"
  local src="$3"
  shift 3
  if [[ -n "${STD_IFACE_DIR:-}" && -f "${STD_IFACE_DIR}/${mod}.rhi" ]]; then
    "$RHENIUMC" --check "$@" --emit-doc-ir="$DOC_IR_DIR/$docir" "$src"
  elif [[ -n "${JSON_IFACE_DIR:-}" && -f "${JSON_IFACE_DIR}/${mod}.rhi" ]]; then
    "$RHENIUMC" --check "$@" --emit-doc-ir="$DOC_IR_DIR/$docir" "$src"
  else
    "$RHENIUMC" "$@" \
      --emit-interface="$DOC_IR_DIR/${mod}.rhi" \
      --emit-doc-ir="$DOC_IR_DIR/$docir" \
      --emit-obj="$DOC_IR_DIR/${mod}.o" \
      "$src"
  fi
}

IFACE_ARGS=(-I "$DOC_IR_DIR")
if [[ -n "${STD_IFACE_DIR:-}" ]]; then
  IFACE_ARGS+=(-I "$STD_IFACE_DIR")
fi
if [[ -n "${JSON_IFACE_DIR:-}" ]]; then
  IFACE_ARGS+=(-I "$JSON_IFACE_DIR")
fi

# Layer 1: std.core.*
emit_dep_module "std.core.span" "std_core_span.docir" "$RHENIUM_ROOT/std/core/span.rhn" "${IFACE_ARGS[@]}"
emit_dep_module "std.core.buf"  "std_core_buf.docir"  "$RHENIUM_ROOT/std/core/buf.rhn"  "${IFACE_ARGS[@]}"
emit_dep_module "std.core.fmt"  "std_core_fmt.docir"  "$RHENIUM_ROOT/std/core/fmt.rhn"  "${IFACE_ARGS[@]}"
emit_dep_module "std.core.utf8" "std_core_utf8.docir" "$RHENIUM_ROOT/std/core/utf8.rhn" "${IFACE_ARGS[@]}"

"$RHENIUMC" --check "${IFACE_ARGS[@]}" \
  --emit-doc-ir="$DOC_IR_DIR/std_core_ascii.docir" \
  "$RHENIUM_ROOT/std/core/ascii.rhn"

"$RHENIUMC" --check "${IFACE_ARGS[@]}" \
  --emit-doc-ir="$DOC_IR_DIR/std_core_math.docir" \
  "$RHENIUM_ROOT/std/core/math.rhn"

# Layer 2: std.io, std.os
"$RHENIUMC" --check "${IFACE_ARGS[@]}" \
  --emit-doc-ir="$DOC_IR_DIR/std_io.docir" \
  "$RHENIUM_ROOT/std/io.rhn"

"$RHENIUMC" --check "${IFACE_ARGS[@]}" \
  --emit-doc-ir="$DOC_IR_DIR/std_os.docir" \
  "$RHENIUM_ROOT/std/os.rhn"

# Verified RFC 8259 JSON library: json.{string,number,codec}
emit_dep_module "json.string" "json_string.docir" "$RHENIUM_ROOT/libs/json/string.rhn" "${IFACE_ARGS[@]}"
emit_dep_module "json.number" "json_number.docir" "$RHENIUM_ROOT/libs/json/number.rhn" "${IFACE_ARGS[@]}"

"$RHENIUMC" --check "${IFACE_ARGS[@]}" \
  --emit-doc-ir="$DOC_IR_DIR/json_codec.docir" \
  "$RHENIUM_ROOT/libs/json/codec.rhn"

# Showcase module: RFC 8439 ChaCha20-Poly1305 AEAD
"$RHENIUMC" --check \
  --emit-doc-ir="$DOC_IR_DIR/chacha20_poly1305.docir" \
  "$RHENIUM_ROOT/examples/chacha20_poly1305.rhn"

# 2. Generate static HTML site, Agent Markdown, llms.txt, llms-full.txt, searchindex.json, doctests.jsonl
"$RHENIUM_DOC" --build-site \
  --docs-dir "$RHENIUM_ROOT/docs/site" \
  --builtins "$RHENIUM_ROOT/spec/builtins.def" \
  --theme "$SCRIPT_DIR/theme" \
  --doc-ir-dir "$DOC_IR_DIR" \
  --out-site "$SITE_DIR" \
  --out-agent "$AGENT_DIR" \
  --out-doctests "$DOCTESTS_JSONL"

# 3. Verify 100% of extracted doctests with `rhenium-doctest` (zero Python)
"$RHENIUM_DOCTEST" --rheniumc "$RHENIUMC" --doctests "$DOCTESTS_JSONL"
