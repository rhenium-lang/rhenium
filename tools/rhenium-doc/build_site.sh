#!/usr/bin/env bash
set -euo pipefail

# End-to-end Rhenium documentation site, Agent Markdown, and CI doctest builder.
# Usage:
#   RHENIUMC=/path/to/rheniumc RHENIUM_DOC=/path/to/rhenium-doc ./build_site.sh [OUT_ROOT]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RHENIUM_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
OUT_ROOT="${1:-$RHENIUM_ROOT/docs/generated}"

RHENIUMC="${RHENIUMC:-rheniumc}"
RHENIUM_DOC="${RHENIUM_DOC:-$SCRIPT_DIR/build/rhenium-doc}"

DOC_IR_DIR="$OUT_ROOT/docir"
SITE_DIR="$OUT_ROOT/site"
AGENT_DIR="$OUT_ROOT/agent-docs"
DOCTESTS_JSONL="$OUT_ROOT/doctests.jsonl"

rm -rf "$DOC_IR_DIR" "$SITE_DIR" "$AGENT_DIR"
mkdir -p "$DOC_IR_DIR" "$SITE_DIR" "$AGENT_DIR"

# 1. Extract compiler-authoritative RHNDOC1 IR for showcase modules
"$RHENIUMC" --check \
  --emit-doc-ir="$DOC_IR_DIR/chacha20_poly1305.docir" \
  "$RHENIUM_ROOT/examples/chacha20_poly1305.rhn"

"$RHENIUMC" \
  --emit-interface="$DOC_IR_DIR/zlib.checksum.rhi" \
  --emit-doc-ir="$DOC_IR_DIR/zlib_checksum.docir" \
  --emit-obj="$DOC_IR_DIR/zlib_checksum.o" \
  "$RHENIUM_ROOT/examples/png/zlib_checksum.rhn"

"$RHENIUMC" -I "$DOC_IR_DIR" \
  --emit-interface="$DOC_IR_DIR/zlib.inflate.rhi" \
  --emit-obj="$DOC_IR_DIR/zlib_inflate.o" \
  "$RHENIUM_ROOT/examples/png/zlib_inflate.rhn"

"$RHENIUMC" -I "$DOC_IR_DIR" \
  --emit-interface="$DOC_IR_DIR/zlib.deflate.rhi" \
  --emit-obj="$DOC_IR_DIR/zlib_deflate.o" \
  "$RHENIUM_ROOT/examples/png/zlib_deflate.rhn"

"$RHENIUMC" \
  --emit-interface="$DOC_IR_DIR/png.filters.rhi" \
  --emit-doc-ir="$DOC_IR_DIR/png_filters.docir" \
  --emit-obj="$DOC_IR_DIR/png_filters.o" \
  "$RHENIUM_ROOT/examples/png/png_filters.rhn"

"$RHENIUMC" --check -I "$DOC_IR_DIR" \
  --emit-doc-ir="$DOC_IR_DIR/png_codec.docir" \
  "$RHENIUM_ROOT/examples/png/png_codec.rhn"

# 2. Generate static HTML site, Agent Markdown, llms.txt, llms-full.txt, searchindex.json, doctests.jsonl
"$RHENIUM_DOC" --build-site \
  --docs-dir "$RHENIUM_ROOT/docs/site" \
  --builtins "$RHENIUM_ROOT/spec/builtins.def" \
  --theme "$SCRIPT_DIR/theme" \
  --doc-ir-dir "$DOC_IR_DIR" \
  --out-site "$SITE_DIR" \
  --out-agent "$AGENT_DIR" \
  --out-doctests "$DOCTESTS_JSONL"

# 3. Verify 100% of extracted doctests with `rheniumc --check`
python3 "$SCRIPT_DIR/run_doctests.py" --rheniumc "$RHENIUMC" --doctests "$DOCTESTS_JSONL"
