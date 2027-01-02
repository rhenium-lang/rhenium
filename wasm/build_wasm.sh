#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="${1:-$ROOT/build-wasm}"
EMCC="${EMCC:-emcc}"
EMXX="${EMXX:-em++}"
EMCC="$(command -v "$EMCC" 2>/dev/null || true)"
EMXX="$(command -v "$EMXX" 2>/dev/null || true)"
# Standard Wasm 3.0 exception handling (`try_table` + `exnref` + `throw_ref`):
# zero deprecated legacy EH opcodes; supported by default in Chrome 137+, Edge 137+,
# Firefox 131+, Safari 18.4+, and Node 22+. Override with EH_FLAGS=-fexceptions for
# JS-based EH on older Safari (<18.4) at ~2.2x prover slowdown and +60 KiB Brotli.
EH_FLAGS="${EH_FLAGS:--fwasm-exceptions -sWASM_LEGACY_EXCEPTIONS=0}"
CXX_OPT="${CXX_OPT:--Oz}"
SMT_OPT="${SMT_OPT:--O2}"
# Emit unoptimized IR from host `rheniumc` and let Emscripten's own LLVM run
# `$SMT_OPT -flto` so host-LLVM inliner metadata (e.g. LLVM 20 `!alias.scope`
# domains) never clashes with a newer Emscripten LLVM IR verifier.
RHN_IR_OPT="${RHN_IR_OPT:--O0}"
SMT_STRICT="${SMT_STRICT:-1}"
EMIT_REF_OBJ="${EMIT_REF_OBJ:-0}"
EMIT_COMPRESSED="${EMIT_COMPRESSED:-0}"
EXTRA_LINK_FLAGS="${EXTRA_LINK_FLAGS:-}"
JOBS="${JOBS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 4)}"
RHENIUMC_STAGE0="${RHENIUMC_STAGE0:-$ROOT/build/bin/rheniumc_stage0}"
RHENIUMC="${RHENIUMC:-$ROOT/build/bin/rheniumc}"
GEN_INC="${GEN_INC:-$ROOT/build/generated}"

if [[ ! -x "$RHENIUMC" ]]; then
    echo "ERROR: host compiler not found at '$RHENIUMC' (build it first with 'make build/bin/rheniumc')" >&2
    exit 1
fi
if [[ "$SMT_STRICT" != "1" && ! -x "$RHENIUMC_STAGE0" ]]; then
    echo "ERROR: host stage0 compiler not found at '$RHENIUMC_STAGE0'" >&2
    exit 1
fi
if [[ -z "$EMCC" || -z "$EMXX" || ! -x "$EMCC" || ! -x "$EMXX" ]]; then
    echo "ERROR: Emscripten not found (install emsdk and put emcc/em++ on PATH, or set EMCC/EMXX)" >&2
    exit 1
fi

mkdir -p "$OUT_DIR"/{smt,smt/ifaces,std,std/ifaces,json,json/ifaces,obj_sandbox,obj_kernel,dist}
rm -f "$OUT_DIR"/dist/rhenium_sandbox.{js,wasm,js.gz,wasm.gz,js.br,wasm.br} \
      "$OUT_DIR"/dist/rhenium_kernel.{js,wasm,js.gz,wasm.gz,js.br,wasm.br}

RHN_LLS=()

echo "=== [1/5] Compiling 12 src/smt/*.rhn modules to wasm64-unknown-emscripten (strict=$SMT_STRICT) ==="
SMT_MODULES=(status bigint wire bv_aig sat_cdcl bool_solver bv_solver lia_simplex lia_eval lia_solver uf_array entry)
SMT_COMPILER="$RHENIUMC_STAGE0"
SMT_FLAGS=(--smt-solver=none --no-abort-alloc)
if [[ "$SMT_STRICT" == "1" ]]; then
    SMT_COMPILER="$RHENIUMC"
    SMT_FLAGS=(--smt-solver=rhenium --no-abort-alloc --minimal-tcb --verify-translation)
fi
for m in "${SMT_MODULES[@]}"; do
    extra=()
    if [[ "$m" == "entry" ]]; then
        extra+=(--emit-header="$OUT_DIR/smt/rhenium_smt.h")
    fi
    if [[ "$EMIT_REF_OBJ" == "1" ]]; then
        extra+=(--emit-obj="$OUT_DIR/smt/smt.$m.llvm21.o")
    else
        extra+=(--emit-obj="$OUT_DIR/smt/smt.$m.ref.o")
    fi
    ll="$OUT_DIR/smt/smt.$m.ll"
    RHN_LLS+=("$ll")
    RHENIUM_PROOF_CACHE= "$SMT_COMPILER" "$RHN_IR_OPT" \
        --target=wasm64-unknown-emscripten \
        "${SMT_FLAGS[@]}" \
        -I "$OUT_DIR/smt/ifaces" \
        --emit-ir="$ll" \
        --emit-interface="$OUT_DIR/smt/ifaces/smt.$m.rhi" \
        --emit-certificate="$OUT_DIR/smt/smt.$m.rhcert" \
        "${extra[@]}" \
        "$ROOT/src/smt/$m.rhn"
    if [[ "$EMIT_REF_OBJ" != "1" ]]; then
        rm -f "$OUT_DIR/smt/smt.$m.ref.o"
    fi
done

echo "=== [2/5] Compiling 6 freestanding std/*.rhn + 3 libs/json/*.rhn modules ==="
declare -A STD_SRC=(
    [span]=std/span.rhn
    [ascii]=std/ascii.rhn
    [math]=std/math.rhn
    [utf8]=std/utf8.rhn
    [buf]=std/buf.rhn
    [fmt]=std/fmt.rhn
)
for m in span ascii math utf8 buf fmt; do
    ll="$OUT_DIR/std/std.$m.ll"
    RHN_LLS+=("$ll")
    RHENIUM_PROOF_CACHE= "$RHENIUMC" "$RHN_IR_OPT" \
        --target=wasm64-unknown-emscripten \
        --smt-solver=rhenium --no-abort-alloc --minimal-tcb \
        -I "$OUT_DIR/std/ifaces" \
        --emit-ir="$ll" \
        --emit-obj="$OUT_DIR/std/std.$m.ref.o" \
        --emit-interface="$OUT_DIR/std/ifaces/std.$m.rhi" \
        --emit-certificate="$OUT_DIR/std/std.$m.rhcert" \
        "$ROOT/${STD_SRC[$m]}"
    if [[ "$EMIT_REF_OBJ" != "1" ]]; then
        rm -f "$OUT_DIR/std/std.$m.ref.o"
    fi
done

for m in string number codec; do
    extra=()
    if [[ "$m" == "codec" ]]; then
        extra+=(--emit-header="$OUT_DIR/json/rhenium_json.h")
    fi
    ll="$OUT_DIR/json/json.$m.ll"
    RHN_LLS+=("$ll")
    RHENIUM_PROOF_CACHE= "$RHENIUMC" "$RHN_IR_OPT" \
        --target=wasm64-unknown-emscripten \
        --smt-solver=rhenium --no-abort-alloc --minimal-tcb \
        -I "$OUT_DIR/std/ifaces" -I "$OUT_DIR/json/ifaces" \
        --emit-ir="$ll" \
        --emit-obj="$OUT_DIR/json/json.$m.ref.o" \
        --emit-interface="$OUT_DIR/json/ifaces/json.$m.rhi" \
        --emit-certificate="$OUT_DIR/json/json.$m.rhcert" \
        "${extra[@]}" \
        "$ROOT/libs/json/$m.rhn"
    if [[ "$EMIT_REF_OBJ" != "1" ]]; then
        rm -f "$OUT_DIR/json/json.$m.ref.o"
    fi
done

echo "=== [3/5] Compiling 21 Rhenium LLVM IR modules via emcc ($SMT_OPT -flto -sMEMORY64=2, jobs=$JOBS) ==="
RHN_OBJS=()
pids=()
for ll in "${RHN_LLS[@]}"; do
    obj="${ll%.ll}.o"
    RHN_OBJS+=("$obj")
    "$EMCC" $SMT_OPT -flto -sMEMORY64=2 -Wno-override-module -c "$ll" -o "$obj" &
    pids+=($!)
    if (( ${#pids[@]} >= JOBS )); then
        wait "${pids[0]}"
        pids=("${pids[@]:1}")
    fi
done
for p in "${pids[@]}"; do wait "$p"; done

echo "=== [4/5] Compiling Part-1 C++17 sources via em++ ($CXX_OPT -flto $EH_FLAGS -sMEMORY64=2, jobs=$JOBS) ==="
SANDBOX_SRCS=(
    src/DocComments.cpp
    src/ForeignABI.cpp
    src/Formatter.cpp
    src/Json.cpp
    src/LSP.cpp
    src/Lexer.cpp
    src/Literals.cpp
    src/LspSourceText.cpp
    src/ModuleInterface.cpp
    src/Parser.cpp
    src/ProofCache.cpp
    src/ProofKernel.cpp
    src/Semantics.cpp
    src/SmtBackendRhenium.cpp
    src/SmtCommon.cpp
    src/SmtFactory.cpp
    src/SmtProofChecker.cpp
    src/SmtWire.cpp
    src/Source.cpp
    src/VerificationIR.cpp
    src/VerificationProver.cpp
    wasm/rhenium_wasm_api.cpp
)

SANDBOX_OBJS=()
pids=()
for s in "${SANDBOX_SRCS[@]}"; do
    base="$(basename "$s" .cpp)"
    obj="$OUT_DIR/obj_sandbox/$base.o"
    SANDBOX_OBJS+=("$obj")
    "$EMXX" -std=c++17 $CXX_OPT -flto $EH_FLAGS -sMEMORY64=2 \
        -I"$ROOT/src" \
        -I"$GEN_INC" \
        -I"$OUT_DIR/smt" \
        -I"$OUT_DIR/json" \
        -I"$ROOT/libs/json" \
        -c "$ROOT/$s" -o "$obj" &
    pids+=($!)
    if (( ${#pids[@]} >= JOBS )); then
        wait "${pids[0]}"
        pids=("${pids[@]:1}")
    fi
done
for p in "${pids[@]}"; do wait "$p"; done

KERNEL_SRCS=(
    src/ProofKernel.cpp
    src/Source.cpp
    wasm/rhenium_kernel_api.cpp
)
KERNEL_OBJS=()
pids=()
for s in "${KERNEL_SRCS[@]}"; do
    base="$(basename "$s" .cpp)"
    obj="$OUT_DIR/obj_kernel/$base.o"
    KERNEL_OBJS+=("$obj")
    "$EMXX" -std=c++17 -Oz -flto -fno-exceptions -sMEMORY64=2 \
        -I"$ROOT/src" \
        -c "$ROOT/$s" -o "$obj" &
    pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done

echo "=== [5/5] Linking rhenium_sandbox.wasm + rhenium_kernel.wasm ==="
"$EMXX" $CXX_OPT -flto $EH_FLAGS -sMEMORY64=2 \
    -sMODULARIZE=1 \
    -sEXPORT_NAME=createRheniumSandbox \
    -sENVIRONMENT=web,worker,node \
    -sSTACK_SIZE=33554432 \
    -sINITIAL_MEMORY=67108864 \
    -sALLOW_MEMORY_GROWTH=1 \
    -sMAXIMUM_MEMORY=1073741824 \
    -sABORTING_MALLOC=0 \
    -sNO_EXIT_RUNTIME=1 \
    -sEXPORTED_RUNTIME_METHODS=HEAPU8 \
    $EXTRA_LINK_FLAGS \
    "${SANDBOX_OBJS[@]}" "${RHN_OBJS[@]}" \
    -o "$OUT_DIR/dist/rhenium_sandbox.js"

"$EMXX" -Oz -flto -fno-exceptions -sMEMORY64=2 \
    -sMODULARIZE=1 \
    -sEXPORT_NAME=createRheniumKernel \
    -sENVIRONMENT=web,worker,node \
    -sSTACK_SIZE=4194304 \
    -sINITIAL_MEMORY=16777216 \
    -sALLOW_MEMORY_GROWTH=1 \
    -sMAXIMUM_MEMORY=268435456 \
    -sABORTING_MALLOC=0 \
    -sNO_EXIT_RUNTIME=1 \
    -sEXPORTED_RUNTIME_METHODS=HEAPU8 \
    $EXTRA_LINK_FLAGS \
    "${KERNEL_OBJS[@]}" \
    -o "$OUT_DIR/dist/rhenium_kernel.js"

echo "=== ARTIFACT SIZES ==="
for f in rhenium_sandbox.wasm rhenium_sandbox.js rhenium_kernel.wasm rhenium_kernel.js; do
    p="$OUT_DIR/dist/$f"
    raw="$(wc -c < "$p" | tr -d ' ')"
    gz="n/a"
    br="n/a"
    if command -v gzip >/dev/null 2>&1; then
        if [[ "$EMIT_COMPRESSED" == "1" ]]; then
            gzip -9 -c "$p" > "$p.gz"
            gz="$(wc -c < "$p.gz" | tr -d ' ')"
        else
            gz="$(gzip -9 -c "$p" | wc -c | tr -d ' ')"
        fi
    fi
    if command -v brotli >/dev/null 2>&1; then
        if [[ "$EMIT_COMPRESSED" == "1" ]]; then
            brotli -q 11 -c "$p" > "$p.br"
            br="$(wc -c < "$p.br" | tr -d ' ')"
        else
            br="$(brotli -q 11 -c "$p" | wc -c | tr -d ' ')"
        fi
    fi
    printf "%-24s  raw=%10s  gz=%9s  br=%9s\n" "$f" "$raw" "$gz" "$br"
done
