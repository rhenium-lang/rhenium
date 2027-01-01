#!/usr/bin/env bash
set -euo pipefail

# End-to-end Rhenium product landing page (`/`), `/docs/` manual, Agent Markdown,
# static LSP hover cards, legacy redirects, and doctest builder (zero Python).
#
# Usage:
#   RHENIUMC=/path/to/rheniumc RHENIUM_DOC=/path/to/rhenium-doc \
#   RHENIUM_DOCTEST=/path/to/rhenium-doctest ./build_site.sh [OUT_ROOT]
#
# Optional:
#   STD_IFACE_DIR / JSON_IFACE_DIR  Reuse prebuilt `.rhi` interfaces (`make docs`).
#   PLAYGROUND_WASM_DIR             Stage `/playground/` with prebuilt `.wasm`/`.js` artifacts.
#   --playground-dir <dir>          CLI alias for PLAYGROUND_WASM_DIR.
#   SKIP_LSP_ANNOTATE=1             Explicitly skip static LSP hover annotation pass.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
RHENIUM_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd -P)"
PLAYGROUND_WASM_DIR="${PLAYGROUND_WASM_DIR:-}"
OUT_ROOT=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --playground-dir)
      if [[ $# -lt 2 ]]; then
        echo "ERROR: --playground-dir requires a directory argument" >&2
        exit 2
      fi
      PLAYGROUND_WASM_DIR="$2"
      shift 2
      ;;
    --playground-dir=*)
      PLAYGROUND_WASM_DIR="${1#--playground-dir=}"
      shift
      ;;
    -*)
      echo "ERROR: unknown option '$1'" >&2
      exit 2
      ;;
    *)
      if [[ -n "$OUT_ROOT" ]]; then
        echo "ERROR: unexpected extra positional argument '$1'" >&2
        exit 2
      fi
      OUT_ROOT="$1"
      shift
      ;;
  esac
done
OUT_ROOT="${OUT_ROOT:-$RHENIUM_ROOT/docs/generated}"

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

for protected in \
  "$RHENIUM_ROOT/docs/site" \
  "$RHENIUM_ROOT/docs/landing" \
  "$RHENIUM_ROOT/docs/playground" \
  "$RHENIUM_ROOT/spec" \
  "$RHENIUM_ROOT/src" \
  "$RHENIUM_ROOT/std" \
  "$RHENIUM_ROOT/libs" \
  "$RHENIUM_ROOT/runtime" \
  "$RHENIUM_ROOT/examples" \
  "$RHENIUM_ROOT/scripts" \
  "$RHENIUM_ROOT/tests" \
  "$RHENIUM_ROOT/benchmarks" \
  "$RHENIUM_ROOT/tools"; do
  for out_sub in "$OUT_ROOT_ABS" "$OUT_ROOT_ABS/docir" "$OUT_ROOT_ABS/site" "$OUT_ROOT_ABS/agent-docs"; do
    if paths_overlap "$out_sub" "$protected"; then
      echo "ERROR: output directory '$out_sub' overlaps protected source path '$protected'" >&2
      exit 2
    fi
  done
done

RHENIUMC="${RHENIUMC:-rheniumc}"
RHENIUM_DOC="${RHENIUM_DOC:-$SCRIPT_DIR/build/rhenium-doc}"
RHENIUM_DOCTEST="${RHENIUM_DOCTEST:-rhenium-doctest}"
RHENIUM_LSP="${RHENIUM_LSP:-}"
RHENIUM_LSP_ANNOTATE="${RHENIUM_LSP_ANNOTATE:-}"
SKIP_LSP_ANNOTATE="${SKIP_LSP_ANNOTATE:-0}"

resolve_tool() {
  local explicit="$1"
  local fallback_name="$2"
  if [[ -n "$explicit" ]]; then
    if [[ -x "$explicit" ]]; then
      printf '%s\n' "$explicit"
      return 0
    fi
    command -v "$explicit" 2>/dev/null && return 0
    return 1
  fi
  local sibling="$(dirname "$RHENIUMC")/$fallback_name"
  if [[ -x "$sibling" ]]; then
    printf '%s\n' "$sibling"
    return 0
  fi
  command -v "$fallback_name" 2>/dev/null && return 0
  return 1
}

if [[ "$SKIP_LSP_ANNOTATE" != "1" ]]; then
  RHENIUM_LSP="$(resolve_tool "$RHENIUM_LSP" rhenium-lsp || true)"
  RHENIUM_LSP_ANNOTATE="$(resolve_tool "$RHENIUM_LSP_ANNOTATE" rhenium-lsp-annotate || true)"
  if [[ -z "$RHENIUM_LSP" || ! -x "$RHENIUM_LSP" || -z "$RHENIUM_LSP_ANNOTATE" || ! -x "$RHENIUM_LSP_ANNOTATE" ]]; then
    echo "ERROR: rhenium-lsp and rhenium-lsp-annotate are required for hover-card generation (set RHENIUM_LSP/RHENIUM_LSP_ANNOTATE or pass SKIP_LSP_ANNOTATE=1)" >&2
    exit 1
  fi
fi

# Build inside a clean staging directory so a failed Pass 1, doctest, or Pass 2
# never leaves partial artifacts in OUT_ROOT_ABS.
mkdir -p "$OUT_ROOT_ABS"
STAGE_DIR="$(mktemp -d "$OUT_ROOT_ABS/.staging.XXXXXX")"
trap 'rm -rf "$STAGE_DIR"' EXIT

DOC_IR_DIR="$STAGE_DIR/docir"
SITE_DIR="$STAGE_DIR/site"
DOCS_OUT="$SITE_DIR/docs"
AGENT_DIR="$STAGE_DIR/agent-docs"
DOCTESTS_JSONL="$STAGE_DIR/doctests.jsonl"
ANNOTATIONS_JSONL="$STAGE_DIR/annotations.jsonl"
mkdir -p "$DOC_IR_DIR" "$SITE_DIR" "$DOCS_OUT" "$AGENT_DIR"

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

# 2. Pass 1: Generate 3-column documentation manual under `/docs/`, Agent Markdown, and `doctests.jsonl`
"$RHENIUM_DOC" --build-site \
  --docs-dir "$RHENIUM_ROOT/docs/site" \
  --builtins "$RHENIUM_ROOT/spec/builtins.def" \
  --theme "$SCRIPT_DIR/theme" \
  --doc-ir-dir "$DOC_IR_DIR" \
  --site-base "docs/" \
  --out-site "$DOCS_OUT" \
  --out-agent "$AGENT_DIR" \
  --out-doctests "$DOCTESTS_JSONL"

# 3. Verify 100% of extracted doctests with `rhenium-doctest` (zero Python)
"$RHENIUM_DOCTEST" --rheniumc "$RHENIUMC" --doctests "$DOCTESTS_JSONL"

# 4. Precompute static LSP hover cards (`rhenium-lsp-annotate`, zero Python) and re-render Pass 2
if [[ "$SKIP_LSP_ANNOTATE" != "1" ]]; then
  "$RHENIUM_LSP_ANNOTATE" \
    --lsp "$RHENIUM_LSP" \
    --doctests "$DOCTESTS_JSONL" \
    --docs-dir "$RHENIUM_ROOT/docs/site" \
    --out "$ANNOTATIONS_JSONL"
  DOCS_P2="$STAGE_DIR/docs.p2"
  AGENT_P2="$STAGE_DIR/agent-docs.p2"
  mkdir -p "$DOCS_P2" "$AGENT_P2"
  "$RHENIUM_DOC" --build-site \
    --docs-dir "$RHENIUM_ROOT/docs/site" \
    --builtins "$RHENIUM_ROOT/spec/builtins.def" \
    --theme "$SCRIPT_DIR/theme" \
    --doc-ir-dir "$DOC_IR_DIR" \
    --annotations "$ANNOTATIONS_JSONL" \
    --site-base "docs/" \
    --out-site "$DOCS_P2" \
    --out-agent "$AGENT_P2" \
    --out-doctests "$DOCTESTS_JSONL"
  rm -rf "$DOCS_OUT" "$AGENT_DIR"
  mv "$DOCS_P2" "$DOCS_OUT"
  mv "$AGENT_P2" "$AGENT_DIR"
fi

# 5. Mount full-bleed product landing page at `/` and shared root assets
LANDING_SRC="$RHENIUM_ROOT/docs/landing"
if [[ ! -f "$LANDING_SRC/index.html" ]]; then
  echo "ERROR: missing product landing page '$LANDING_SRC/index.html'" >&2
  exit 1
fi
mkdir -p "$SITE_DIR/assets/og" "$SITE_DIR/assets/fonts" "$SITE_DIR/assets/media" "$SITE_DIR/assets/artifacts"
cp "$LANDING_SRC/index.html" "$SITE_DIR/index.html"
cp "$LANDING_SRC/landing.css" "$SITE_DIR/assets/landing.css"
cp "$LANDING_SRC/landing.js" "$SITE_DIR/assets/landing.js"
if [[ "$SKIP_LSP_ANNOTATE" != "1" && -f "$LANDING_SRC/snippets.jsonl" ]]; then
  "$RHENIUM_LSP_ANNOTATE" \
    --lsp "$RHENIUM_LSP" \
    --doctests "$LANDING_SRC/snippets.jsonl" \
    --out "$SITE_DIR/assets/landing-lsp.jsonl"
  chmod 0644 "$SITE_DIR/assets/landing-lsp.jsonl"
fi
if [[ -d "$LANDING_SRC/fonts" ]]; then
  cp -a "$LANDING_SRC/fonts/." "$SITE_DIR/assets/fonts/"
fi
if [[ -d "$LANDING_SRC/media" ]]; then
  cp -a "$LANDING_SRC/media/." "$SITE_DIR/assets/media/"
fi
if [[ -d "$LANDING_SRC/artifacts" ]]; then
  cp -a "$LANDING_SRC/artifacts/." "$SITE_DIR/assets/artifacts/"
fi
cp "$SCRIPT_DIR/theme/favicon.svg" "$SITE_DIR/assets/favicon.svg"
cp "$SCRIPT_DIR/theme/favicon-32.png" "$SITE_DIR/assets/favicon-32.png"
if [[ -d "$SCRIPT_DIR/theme/og" ]]; then
  cp -a "$SCRIPT_DIR/theme/og/." "$SITE_DIR/assets/og/"
fi

# Emit a fresh verifiable .rhcert artifact directly from examples/gcd.rhn for download!
"$RHENIUMC" --check --minimal-tcb \
  --emit-certificate="$SITE_DIR/assets/artifacts/gcd.rhcert" \
  "$RHENIUM_ROOT/examples/gcd.rhn"
chmod 0644 "$SITE_DIR/assets/artifacts/gcd.rhcert"

# 5b. Optionally mount the live Wasm Playground at `/playground/` when prebuilt Wasm
# artifacts are supplied via PLAYGROUND_WASM_DIR / --playground-dir (zero checked-in binaries).
if [[ -n "$PLAYGROUND_WASM_DIR" ]]; then
  PLAYGROUND_SRC="$RHENIUM_ROOT/docs/playground"
  if [[ ! -f "$PLAYGROUND_SRC/index.html" || ! -f "$PLAYGROUND_SRC/playground.js" ]]; then
    echo "ERROR: missing playground sources under '$PLAYGROUND_SRC'" >&2
    exit 1
  fi
  for wasm_art in rhenium_sandbox.js rhenium_sandbox.wasm rhenium_kernel.js rhenium_kernel.wasm; do
    if [[ ! -f "$PLAYGROUND_WASM_DIR/$wasm_art" ]]; then
      echo "ERROR: missing playground Wasm artifact '$PLAYGROUND_WASM_DIR/$wasm_art'" >&2
      exit 1
    fi
  done

  # Verify zero-drift source parity between playground presets, landing snippets, and examples/gcd.rhn (zero Python).
  extract_playground_preset() {
    local preset="$1" field="$2"
    awk -v preset="$preset" -v field="$field" '
      $0 ~ "id: \x27" preset "\x27," { in_p = 1; next }
      in_p && $0 ~ "^      " field ": \\[" { in_a = 1; has_prev = 0; next }
      in_a && $0 ~ "^      \\]\\.join" { exit }
      in_a {
        line = $0
        sub(/^[[:space:]]*\x27/, "", line)
        sub(/\x27,[[:space:]]*$/, "", line)
        if (has_prev) print prev
        prev = line
        has_prev = 1
      }
    ' "$PLAYGROUND_SRC/playground.js"
  }
  extract_landing_snippet() {
    local id="$1"
    awk -v id="$id" '
      index($0, "\"id\":\"" id "\"") > 0 {
        i = index($0, "\"code\":\"")
        if (i == 0) exit 1
        s = substr($0, i + 8)
        sub(/"\}$/, "", s)
        gsub(/\\n/, "\n", s)
        gsub(/\\"/, "\"", s)
        print s
        exit
      }
    ' "$LANDING_SRC/snippets.jsonl"
  }
  PARITY_DIR="$STAGE_DIR/playground-parity"
  mkdir -p "$PARITY_DIR"
  check_preset_parity() {
    local label="$1" preset="$2" field="$3" ref_file="$4"
    local got_file="$PARITY_DIR/${preset}_${field}.got"
    extract_playground_preset "$preset" "$field" > "$got_file"
    if ! diff -u "$ref_file" "$got_file" >&2; then
      echo "ERROR: playground preset '$preset.$field' drifted from $label" >&2
      exit 1
    fi
  }
  if [[ -f "$LANDING_SRC/snippets.jsonl" ]]; then
    for pair in "x1_0:read_be32:buggy" "x1_2:read_be32:fixed" "x2_early:secret_mac:buggy" "x2_ct:secret_mac:fixed"; do
      IFS=: read -r sid pid fld <<< "$pair"
      extract_landing_snippet "$sid" > "$PARITY_DIR/$sid.ref"
      check_preset_parity "snippets.jsonl:$sid" "$pid" "$fld" "$PARITY_DIR/$sid.ref"
    done
  fi
  check_preset_parity "examples/gcd.rhn" "gcd" "source" "$RHENIUM_ROOT/examples/gcd.rhn"

  mkdir -p "$SITE_DIR/playground/wasm"
  for pg_file in index.html playground.css playground.js sandbox-worker.js kernel-worker.js; do
    cp "$PLAYGROUND_SRC/$pg_file" "$SITE_DIR/playground/$pg_file"
    chmod 0644 "$SITE_DIR/playground/$pg_file"
  done
  for wasm_art in rhenium_sandbox.js rhenium_sandbox.wasm rhenium_kernel.js rhenium_kernel.wasm; do
    cp "$PLAYGROUND_WASM_DIR/$wasm_art" "$SITE_DIR/playground/wasm/$wasm_art"
    chmod 0644 "$SITE_DIR/playground/wasm/$wasm_art"
  done
fi

# 6. Mirror llms.txt (rewriting doc slugs under `docs/`) and llms-full.txt to site root
if [[ -f "$DOCS_OUT/llms.txt" ]]; then
  sed -E 's|\(([^):/][^)]*\.md)\)|(docs/\1)|g' "$DOCS_OUT/llms.txt" > "$SITE_DIR/llms.txt"
fi
if [[ -f "$DOCS_OUT/llms-full.txt" ]]; then
  cp "$DOCS_OUT/llms-full.txt" "$SITE_DIR/llms-full.txt"
fi

# 7. Emit static HTML redirects from legacy top-level doc URLs -> `/docs/...` (zero broken bookmarks!)
write_redirect() {
  local stub_path="$1"
  local target_rel="$2"
  mkdir -p "$(dirname "$stub_path")"
  cat > "$stub_path" <<EOF
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Moved — Rhenium Documentation</title>
<link rel="canonical" href="https://rhenium-lang.org/${target_rel}">
<meta http-equiv="refresh" content="0; url=/${target_rel}">
<style>body{margin:0;padding:3rem 1.5rem;background:#0d0f13;color:#e7ebf0;font:16px/1.6 system-ui,-apple-system,sans-serif}a{color:#ff9075}</style>
</head>
<body>
<p>This documentation page has moved to <a href="/${target_rel}">/${target_rel}</a>.</p>
<script>location.replace("/${target_rel}" + location.search + location.hash);</script>
</body>
</html>
EOF
}

for section in getting-started tutorials concepts reference api; do
  if [[ -d "$DOCS_OUT/$section" ]]; then
    while IFS= read -r rel_html; do
      write_redirect "$SITE_DIR/$rel_html" "docs/$rel_html"
    done < <(cd "$DOCS_OUT" && find "$section" -type f -name '*.html' | LC_ALL=C sort)
  fi
done
write_redirect "$SITE_DIR/getting-started/index.html" "docs/getting-started/installation.html"
write_redirect "$SITE_DIR/tutorials/index.html" "docs/tutorials/01-exact-types-and-contracts.html"
write_redirect "$SITE_DIR/concepts/index.html" "docs/concepts/01-prover-and-obligations.html"
write_redirect "$SITE_DIR/reference/index.html" "docs/reference/builtins-scalar.html"
write_redirect "$SITE_DIR/api/index.html" "docs/api/std_core_span.html"

if [[ -f "$RHENIUM_ROOT/docs/site/404.html" ]]; then
  cp "$RHENIUM_ROOT/docs/site/404.html" "$SITE_DIR/404.html"
fi

# 7b. Publish universal zero-sudo installers at `/install.sh` and `/install.ps1` (zero Python)
for installer_script in install.sh install.ps1; do
  if [[ -f "$RHENIUM_ROOT/scripts/$installer_script" ]]; then
    cp "$RHENIUM_ROOT/scripts/$installer_script" "$SITE_DIR/$installer_script"
    chmod 0644 "$SITE_DIR/$installer_script"
  fi
done

# 8. Promote staged outputs into OUT_ROOT_ABS only after all checks pass
rm -rf "$OUT_ROOT_ABS/docir" "$OUT_ROOT_ABS/site" "$OUT_ROOT_ABS/agent-docs"
mv "$DOC_IR_DIR" "$OUT_ROOT_ABS/docir"
mv "$SITE_DIR" "$OUT_ROOT_ABS/site"
mv "$AGENT_DIR" "$OUT_ROOT_ABS/agent-docs"
mv "$DOCTESTS_JSONL" "$OUT_ROOT_ABS/doctests.jsonl"
if [[ -f "$ANNOTATIONS_JSONL" ]]; then
  mv "$ANNOTATIONS_JSONL" "$OUT_ROOT_ABS/annotations.jsonl"
else
  rm -f "$OUT_ROOT_ABS/annotations.jsonl"
fi
