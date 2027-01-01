#!/bin/sh
# Normalize Darwin (macOS) `llvm-config --ldflags` and `--link-static --system-libs`
# for self-contained `STATIC_LLVM=1` linking without Homebrew dylib or rpath leaks.
#
# Usage:
#   darwin-static-llvm-flags.sh [--zstd-lib PATH] --ldflags|--system-libs -- [FLAGS...]
#
# Prints normalized flags followed by the `__OK__` sentinel on stdout when valid,
# or prints a diagnostic to stderr and exits non-zero on error.
set -eu

mode=""
zstd_override=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --ldflags)
      mode="ldflags"
      shift
      ;;
    --system-libs)
      mode="system-libs"
      shift
      ;;
    --zstd-lib)
      if [ "$#" -lt 2 ]; then
        printf 'ERROR: --zstd-lib requires a path argument\n' >&2
        exit 2
      fi
      zstd_override="$2"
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

if [ -z "$mode" ]; then
  printf 'ERROR: must specify --ldflags or --system-libs\n' >&2
  exit 2
fi

# Note: POSIX `sh` shares function variable scope globally, so each helper uses
# its own distinct variable prefix to prevent accidental clobbering across calls.

read_be32() {
  be_file="$1"
  be_off="$2"
  be_bytes="$(od -An -tu1 -j"$be_off" -N4 "$be_file" 2>/dev/null | tr -s ' \n' ' ')"
  set -- $be_bytes
  if [ "$#" -ne 4 ]; then
    return 1
  fi
  echo $(( (($1 * 256 + $2) * 256 + $3) * 256 + $4 ))
}

is_ar_at_offset() {
  ar_file="$1"
  ar_off="$2"
  ar_hex="$(od -An -tx1 -j"$ar_off" -N8 "$ar_file" 2>/dev/null | tr -d ' \n' || true)"
  [ "$ar_hex" = "213c617263683e0a" ]
}

is_static_archive() {
  isa_file="$1"
  [ -r "$isa_file" ] || return 1
  [ -f "$isa_file" ] || return 1
  if is_ar_at_offset "$isa_file" 0; then
    return 0
  fi
  # Mach-O universal ("fat") binary (big-endian 0xCAFEBABE): EVERY slice MUST be a
  # real `!<arch>\n` static archive (not Mach-O relocatable `.o` objects or `.dylib`s).
  isa_hex="$(od -An -tx1 -N4 "$isa_file" 2>/dev/null | tr -d ' \n' || true)"
  if [ "$isa_hex" != "cafebabe" ]; then
    return 1
  fi
  isa_nfat="$(read_be32 "$isa_file" 4)" || return 1
  if [ "$isa_nfat" -lt 1 ] || [ "$isa_nfat" -gt 32 ]; then
    return 1
  fi
  isa_i=0
  while [ "$isa_i" -lt "$isa_nfat" ]; do
    isa_off_pos=$(( 8 + isa_i * 20 + 8 ))
    isa_slice_off="$(read_be32 "$isa_file" "$isa_off_pos")" || return 1
    if [ "$isa_slice_off" -lt 28 ]; then
      return 1
    fi
    if ! is_ar_at_offset "$isa_file" "$isa_slice_off"; then
      return 1
    fi
    isa_i=$(( isa_i + 1 ))
  done
  return 0
}

check_archive_arch() {
  chk_file="$1"
  if command -v lipo >/dev/null 2>&1; then
    chk_arch="$(uname -m 2>/dev/null || true)"
    if [ -n "$chk_arch" ]; then
      if ! lipo -archs "$chk_file" 2>/dev/null | tr ' ' '\n' | grep -qx "$chk_arch"; then
        printf 'ERROR: static archive %s does not contain slice for %s\n' "$chk_file" "$chk_arch" >&2
        return 1
      fi
      chk_hex="$(od -An -tx1 -N4 "$chk_file" 2>/dev/null | tr -d ' \n' || true)"
      if [ "$chk_hex" = "cafebabe" ]; then
        chk_thin="$(mktemp "${TMPDIR:-/tmp}/rhn-darwin-thin.XXXXXX")"
        if ! lipo "$chk_file" -thin "$chk_arch" -output "$chk_thin" 2>/dev/null; then
          rm -f "$chk_thin"
          printf 'ERROR: failed to extract %s slice from universal archive %s\n' "$chk_arch" "$chk_file" >&2
          return 1
        fi
        if ! is_ar_at_offset "$chk_thin" 0; then
          rm -f "$chk_thin"
          printf 'ERROR: %s slice in universal file %s is not a static archive\n' "$chk_arch" "$chk_file" >&2
          return 1
        fi
        rm -f "$chk_thin"
      fi
    fi
  fi
  return 0
}

# Lexically canonicalize a POSIX path: collapse `//`, drop `.`, resolve `..`,
# and strip trailing slashes (preserving root `/`).
canonicalize_path() {
  cp_raw="$1"
  cp_abs=0
  case "$cp_raw" in
    /*) cp_abs=1 ;;
  esac
  cp_rest="$cp_raw"
  cp_acc=""
  while [ -n "$cp_rest" ]; do
    case "$cp_rest" in
      /*)
        cp_rest="${cp_rest#/}"
        continue
        ;;
      */*)
        cp_seg="${cp_rest%%/*}"
        cp_rest="${cp_rest#*/}"
        ;;
      *)
        cp_seg="$cp_rest"
        cp_rest=""
        ;;
    esac
    case "$cp_seg" in
      ""|".")
        continue
        ;;
      "..")
        if [ -n "$cp_acc" ]; then
          case "$cp_acc" in
            "..")  cp_acc="../.." ;;
            */..)  cp_acc="$cp_acc/.." ;;
            */*)   cp_acc="${cp_acc%/*}" ;;
            *)     cp_acc="" ;;
          esac
        elif [ "$cp_abs" = "0" ]; then
          cp_acc=".."
        fi
        ;;
      *)
        if [ -n "$cp_acc" ]; then
          cp_acc="$cp_acc/$cp_seg"
        else
          cp_acc="$cp_seg"
        fi
        ;;
    esac
  done
  if [ "$cp_abs" = "1" ]; then
    printf '/%s\n' "$cp_acc"
  elif [ -n "$cp_acc" ]; then
    printf '%s\n' "$cp_acc"
  else
    printf '.\n'
  fi
}

resolve_zstd_archive() {
  rz_tok="$1"
  rz_dir=""
  case "$rz_tok" in
    */*) rz_dir="$(dirname "$rz_tok")" ;;
  esac

  if [ -n "$zstd_override" ]; then
    if is_static_archive "$zstd_override" && check_archive_arch "$zstd_override"; then
      printf '%s\n' "$zstd_override"
      return 0
    fi
    printf 'ERROR: LLVM_STATIC_ZSTD_LIB=%s is not a readable static archive for this architecture\n' "$zstd_override" >&2
    return 1
  fi

  for rz_cand in \
    "${rz_dir:+$rz_dir/libzstd.a}" \
    /opt/homebrew/opt/zstd/lib/libzstd.a \
    /opt/homebrew/lib/libzstd.a \
    /usr/local/opt/zstd/lib/libzstd.a \
    /usr/local/lib/libzstd.a; do
    if [ -n "$rz_cand" ] && is_static_archive "$rz_cand" && check_archive_arch "$rz_cand"; then
      printf '%s\n' "$rz_cand"
      return 0
    fi
  done

  if command -v brew >/dev/null 2>&1; then
    rz_brew="$(brew --prefix zstd 2>/dev/null || true)"
    if [ -n "$rz_brew" ] && is_static_archive "$rz_brew/lib/libzstd.a" && check_archive_arch "$rz_brew/lib/libzstd.a"; then
      printf '%s\n' "$rz_brew/lib/libzstd.a"
      return 0
    fi
  fi

  printf 'ERROR: STATIC_LLVM=1 on macOS requires static libzstd.a (install Homebrew zstd or pass LLVM_STATIC_ZSTD_LIB=/path/to/libzstd.a)\n' >&2
  return 1
}

is_disallowed_lib_dir() {
  idl_canon="$(canonicalize_path "$1")"
  case "$idl_canon" in
    /opt/homebrew|/opt/homebrew/*|/usr/local|/usr/local/*|*/lib/c++|*/lib/unwind|*/c++|*/unwind|*/opt/zstd/lib)
      return 0
      ;;
  esac
  if [ -d "$1" ]; then
    idl_real="$(cd "$1" 2>/dev/null && pwd -P || true)"
    case "$idl_real" in
      /opt/homebrew|/opt/homebrew/*|/usr/local|/usr/local/*|*/lib/c++|*/lib/unwind|*/c++|*/unwind|*/opt/zstd/lib)
        return 0
        ;;
    esac
  fi
  return 1
}

emit_wrapped() {
  ew_tok="$1"
  ew_wrap="$2"
  case "$ew_wrap" in
    wl)      out="$out -Wl,$ew_tok" ;;
    xlinker) out="$out -Xlinker $ew_tok" ;;
    *)       out="$out $ew_tok" ;;
  esac
}

handle_lib_name() {
  hl_name="$1"
  hl_prefix="$2"
  hl_wrap="$3"
  case "$hl_name" in
    unwind|unwind.*|c++|c++.*|c++abi|c++abi.*|LLVM|LLVM*)
      return 0
      ;;
    zstd|zstd.*)
      hl_zstd="$(resolve_zstd_archive "-lzstd")" || exit 1
      out="$out $hl_zstd"
      return 0
      ;;
    :lib*)
      hl_file="${hl_name#:}"
      case "$hl_file" in
        libc++*|libc++abi*|libunwind*|libLLVM*)
          return 0
          ;;
        libzstd*)
          hl_zstd="$(resolve_zstd_archive "-lzstd")" || exit 1
          out="$out $hl_zstd"
          return 0
          ;;
      esac
      emit_wrapped "${hl_prefix}${hl_name}" "$hl_wrap"
      return 0
      ;;
    *)
      emit_wrapped "${hl_prefix}${hl_name}" "$hl_wrap"
      return 0
      ;;
  esac
}

handle_library_path() {
  hp_raw="$1"
  hp_flag="$2"
  hp_wrap="$3"
  hp_canon="$(canonicalize_path "$hp_raw")"
  case "/$hp_canon" in
    */libc++*.dylib|*/libc++*.a|*/libc++*.tbd|*/libc++abi*.dylib|*/libc++abi*.a|*/libc++abi*.tbd|*/libunwind*.dylib|*/libunwind*.a|*/libunwind*.tbd|*/libLLVM*.dylib|*/libLLVM*.a|*/libLLVM*.tbd)
      return 0
      ;;
    */libzstd*.dylib|*/libzstd*.tbd)
      hp_zstd="$(resolve_zstd_archive "$hp_canon")" || exit 1
      out="$out $hp_zstd"
      return 0
      ;;
    */libzstd*.a)
      if ! is_static_archive "$hp_canon" || ! check_archive_arch "$hp_canon"; then
        printf 'ERROR: invalid static zstd archive: %s\n' "$hp_raw" >&2
        exit 1
      fi
      out="$out $hp_canon"
      return 0
      ;;
  esac
  case "$hp_canon" in
    /opt/homebrew/*.dylib|/usr/local/*.dylib|/opt/homebrew/*.tbd|/usr/local/*.tbd)
      hp_dir="$(dirname "$hp_canon")"
      hp_base="$(basename "$hp_canon")"
      case "$hp_base" in
        *.dylib) hp_base="${hp_base%.dylib}" ;;
        *.tbd)   hp_base="${hp_base%.tbd}" ;;
      esac
      while :; do
        case "$hp_base" in
          *.*)
            hp_suf="${hp_base##*.}"
            case "$hp_suf" in
              ''|*[!0-9]*) break ;;
              *) hp_base="${hp_base%.*}" ;;
            esac
            ;;
          *) break ;;
        esac
      done
      if is_static_archive "$hp_dir/$hp_base.a" && check_archive_arch "$hp_dir/$hp_base.a"; then
        out="$out $hp_dir/$hp_base.a"
      else
        printf 'ERROR: STATIC_LLVM=1 on macOS refuses non-system dynamic/stub library dependency %s (no matching static %s/%s.a found)\n' "$hp_raw" "$hp_dir" "$hp_base" >&2
        exit 1
      fi
      return 0
      ;;
    *)
      if [ -n "$hp_flag" ]; then
        emit_wrapped "$hp_flag" "$hp_wrap"
      fi
      emit_wrapped "$hp_raw" "$hp_wrap"
      return 0
      ;;
  esac
}

out=""
skip_rpath_val=0
pending_L=0
pending_l=0
pending_lib_flag=""
pending_lib_wrap=""
pending_Xlinker=0

# Process a single normalized linker/driver argument.
# $1 = token, $2 = wrapper mode ("direct", "wl", or "xlinker")
handle_arg() {
  ha_tok="$1"
  ha_wrap="$2"

  if [ "$skip_rpath_val" = "1" ]; then
    skip_rpath_val=0
    return 0
  fi

  if [ "$pending_L" = "1" ]; then
    pending_L=0
    if ! is_disallowed_lib_dir "$ha_tok"; then
      out="$out -L$ha_tok"
    fi
    return 0
  fi

  if [ "$pending_l" = "1" ]; then
    pending_l=0
    handle_lib_name "$ha_tok" "-l" "$ha_wrap"
    return 0
  fi

  if [ -n "$pending_lib_flag" ]; then
    ha_pflag="$pending_lib_flag"
    ha_pwrap="$pending_lib_wrap"
    pending_lib_flag=""
    pending_lib_wrap=""
    handle_library_path "$ha_tok" "$ha_pflag" "$ha_pwrap"
    return 0
  fi

  case "$ha_tok" in
    -L|--library-directory)
      pending_L=1
      return 0
      ;;
    -L*)
      ha_dir="${ha_tok#-L}"
      if ! is_disallowed_lib_dir "$ha_dir"; then
        out="$out -L$ha_dir"
      fi
      return 0
      ;;
    --library-directory=*)
      ha_dir="${ha_tok#--library-directory=}"
      if ! is_disallowed_lib_dir "$ha_dir"; then
        out="$out -L$ha_dir"
      fi
      return 0
      ;;
    --library)
      pending_l=1
      return 0
      ;;
    --library=*)
      handle_lib_name "${ha_tok#--library=}" "-l" "$ha_wrap"
      return 0
      ;;
    -hidden-l*)
      handle_lib_name "${ha_tok#-hidden-l}" "-hidden-l" "$ha_wrap"
      return 0
      ;;
    -merge-l*)
      handle_lib_name "${ha_tok#-merge-l}" "-merge-l" "$ha_wrap"
      return 0
      ;;
    -needed-l*)
      handle_lib_name "${ha_tok#-needed-l}" "-needed-l" "$ha_wrap"
      return 0
      ;;
    -weak-l*)
      handle_lib_name "${ha_tok#-weak-l}" "-weak-l" "$ha_wrap"
      return 0
      ;;
    -reexport-l*)
      handle_lib_name "${ha_tok#-reexport-l}" "-reexport-l" "$ha_wrap"
      return 0
      ;;
    -upward-l*)
      handle_lib_name "${ha_tok#-upward-l}" "-upward-l" "$ha_wrap"
      return 0
      ;;
    -lazy-l*)
      handle_lib_name "${ha_tok#-lazy-l}" "-lazy-l" "$ha_wrap"
      return 0
      ;;
    -hidden_library|-merge_library|-needed_library|-weak_library|-reexport_library|-upward_library|-lazy_library|-load_hidden|-force_load)
      pending_lib_flag="$ha_tok"
      pending_lib_wrap="$ha_wrap"
      return 0
      ;;
    -l)
      pending_l=1
      return 0
      ;;
    -l*)
      handle_lib_name "${ha_tok#-l}" "-l" "$ha_wrap"
      return 0
      ;;
    -rpath|--rpath)
      skip_rpath_val=1
      return 0
      ;;
    -rpath=*|--rpath=*)
      return 0
      ;;
    *.dylib|*.a|*.tbd)
      handle_library_path "$ha_tok" "" "$ha_wrap"
      return 0
      ;;
    *)
      emit_wrapped "$ha_tok" "$ha_wrap"
      return 0
      ;;
  esac
}

for raw in "$@"; do
  if [ "$pending_Xlinker" = "1" ]; then
    pending_Xlinker=0
    handle_arg "$raw" "xlinker"
    continue
  fi

  if [ "$raw" = "-Xlinker" ]; then
    pending_Xlinker=1
    continue
  fi

  case "$raw" in
    -Wl,*)
      rest="${raw#-Wl,}"
      while :; do
        case "$rest" in
          *,*)
            part="${rest%%,*}"
            rest="${rest#*,}"
            handle_arg "$part" "wl"
            ;;
          *)
            handle_arg "$rest" "wl"
            break
            ;;
        esac
      done
      ;;
    *)
      handle_arg "$raw" "direct"
      ;;
  esac
done

if [ "$pending_Xlinker" = "1" ] || [ "$pending_L" = "1" ] || [ "$pending_l" = "1" ] \
   || [ "$skip_rpath_val" = "1" ] || [ -n "$pending_lib_flag" ]; then
  printf 'ERROR: dangling linker flag at end of argument list\n' >&2
  exit 1
fi

printf '%s __OK__\n' "$out"
