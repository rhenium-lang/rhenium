#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Automated ELF portability gate for Rhenium Linux release binaries.
#
# Verifies every inspected ELF executable satisfies strict manylinux / portable
# binary invariants (fail-closed on any readelf error or stripped sections):
#   1. 64-bit little-endian ELF executable matching expected architecture
#      (x86_64 or aarch64, when --arch is specified), non-executable GNU_STACK,
#      no x86-64-v2/v3/v4 ISA-needed note.
#   2. Standard system PT_INTERP dynamic linker (no /opt/custom, /nix/store, etc.).
#      Rejects shared libraries masquerading as executables (NEEDED without PT_INTERP
#      or non-PIE ET_DYN).
#   3. Zero DT_RPATH, DT_RUNPATH, DT_AUDIT, and DT_DEPAUDIT entries.
#   4. DT_NEEDED restricted strictly to core glibc runtime libraries:
#        libc.so.6, libm.so.6, libdl.so.2, libpthread.so.0, librt.so.1,
#        and the architecture's own glibc dynamic loader (ld-linux-x86-64.so.2
#        on x86_64 or ld-linux-aarch64.so.1 on aarch64; disallow with --no-ld-linux).
#      Explicitly forbids libLLVM, libstdc++, libgcc_s, libzstd, libz, libtinfo,
#      libncurses, libedit, libxml2, libffi, libclang, etc.
#   5. .gnu.version_r (readelf -WV) contains ONLY GLIBC_* versions <= --max-glibc
#      (default: 2.28), ZERO GLIBC_PRIVATE, and ZERO GLIBCXX_* / CXXABI_* / GCC_*.
#      Fails closed if dynamic entries (VERNEED/NEEDED) exist without readable
#      version-needs section (prevents sstrip section-header bypass).
#
# Usage:
#   audit_portable_elf.sh [--max-glibc 2.28] [--arch x86_64|aarch64]
#                         [--allow-ld-linux|--no-ld-linux]
#                         [--dir BINDIR [--require-all]] [BINARY...]
set -eu

MAX_GLIBC="2.28"
EXPECT_ARCH=""
ALLOW_LD_LINUX=1
TARGET_DIR=""
REQUIRE_ALL=0

EXPECTED_BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import"

usage() {
  cat >&2 <<'EOF'
Usage: audit_portable_elf.sh [OPTIONS] [BINARY...]

Options:
  --max-glibc VER     Maximum allowed GLIBC symbol version (default: 2.28)
  --arch ARCH         Require ELF machine arch: x86_64 or aarch64
  --allow-ld-linux    Permit architecture dynamic loader in DT_NEEDED (default)
  --no-ld-linux       Forbid architecture dynamic loader in DT_NEEDED
  --dir DIR           Audit Rhenium binaries inside DIR
  --require-all       With --dir, fail if any of the 6 release binaries is missing
  -h, --help          Show this help
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --max-glibc)
      [ "$#" -ge 2 ] || { printf 'ERROR: --max-glibc requires an argument\n' >&2; exit 2; }
      MAX_GLIBC="$2"
      shift 2
      ;;
    --max-glibc=*)
      MAX_GLIBC="${1#--max-glibc=}"
      shift
      ;;
    --arch)
      [ "$#" -ge 2 ] || { printf 'ERROR: --arch requires an argument\n' >&2; exit 2; }
      EXPECT_ARCH="$2"
      shift 2
      ;;
    --arch=*)
      EXPECT_ARCH="${1#--arch=}"
      shift
      ;;
    --allow-ld-linux)
      ALLOW_LD_LINUX=1
      shift
      ;;
    --no-ld-linux)
      ALLOW_LD_LINUX=0
      shift
      ;;
    --dir)
      [ "$#" -ge 2 ] || { printf 'ERROR: --dir requires an argument\n' >&2; exit 2; }
      TARGET_DIR="$2"
      shift 2
      ;;
    --dir=*)
      TARGET_DIR="${1#--dir=}"
      shift
      ;;
    --require-all)
      REQUIRE_ALL=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    --)
      shift
      break
      ;;
    -*)
      printf 'ERROR: unknown option: %s\n' "$1" >&2
      usage
      exit 2
      ;;
    *)
      break
      ;;
  esac
done

case "$MAX_GLIBC" in
  *"
"*) printf 'ERROR: invalid --max-glibc (contains newline)\n' >&2; exit 2 ;;
esac
if ! printf '%s\n' "$MAX_GLIBC" | grep -Eq '^[0-9]+\.[0-9]+(\.[0-9]+)?$'; then
  printf 'ERROR: invalid --max-glibc version: %s\n' "$MAX_GLIBC" >&2
  exit 2
fi

if [ -n "$EXPECT_ARCH" ]; then
  case "$EXPECT_ARCH" in
    x86_64|aarch64) ;;
    amd64) EXPECT_ARCH="x86_64" ;;
    arm64) EXPECT_ARCH="aarch64" ;;
    *)
      printf 'ERROR: unsupported --arch value: %s (expected x86_64 or aarch64)\n' "$EXPECT_ARCH" >&2
      exit 2
      ;;
  esac
fi

if ! command -v readelf >/dev/null 2>&1; then
  printf 'ERROR: readelf (binutils) is required\n' >&2
  exit 1
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-elf-audit.XXXXXX")"
TMP_LIST="${TMP_DIR}/bins.list"
ERR_FILE="${TMP_DIR}/readelf.err"
cleanup() {
  rm -rf -- "$TMP_DIR"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

: > "$TMP_LIST"
if [ -n "$TARGET_DIR" ]; then
  if [ ! -d "$TARGET_DIR" ]; then
    printf 'ERROR: --dir path is not a directory: %s\n' "$TARGET_DIR" >&2
    exit 1
  fi
  for name in $EXPECTED_BINS; do
    cand="${TARGET_DIR}/${name}"
    if [ -e "$cand" ]; then
      printf '%s\n' "$cand" >> "$TMP_LIST"
    elif [ "$REQUIRE_ALL" -eq 1 ]; then
      printf 'ERROR: required binary missing from %s: %s\n' "$TARGET_DIR" "$name" >&2
      exit 1
    fi
  done
fi

for arg in "$@"; do
  printf '%s\n' "$arg" >> "$TMP_LIST"
done

if [ ! -s "$TMP_LIST" ]; then
  printf 'ERROR: no binaries specified to audit\n' >&2
  usage
  exit 2
fi

ver_le() {
  awk -v a="$1" -v b="$2" 'BEGIN {
    na = split(a, va, ".");
    nb = split(b, vb, ".");
    n = (na > nb) ? na : nb;
    for (i = 1; i <= n; i++) {
      ia = (i <= na) ? (va[i] + 0) : 0;
      ib = (i <= nb) ? (vb[i] + 0) : 0;
      if (ia < ib) exit 0;
      if (ia > ib) exit 1;
    }
    exit 0;
  }'
}

is_allowed_needed() {
  ian_lib="$1"
  ian_arch="$2"
  case "$ian_lib" in
    libc.so.6|libm.so.6|libdl.so.2|libpthread.so.0|librt.so.1)
      return 0
      ;;
  esac
  if [ "$ALLOW_LD_LINUX" -eq 1 ]; then
    case "${ian_arch}:${ian_lib}" in
      x86_64:ld-linux-x86-64.so.2|aarch64:ld-linux-aarch64.so.1)
        return 0
        ;;
    esac
  fi
  return 1
}

TOTAL=0
FAILED=0

printf '=== Rhenium Portable ELF Audit (max GLIBC_%s%s) ===\n' \
  "$MAX_GLIBC" "${EXPECT_ARCH:+, arch=${EXPECT_ARCH}}"

while IFS= read -r bin; do
  [ -n "$bin" ] || continue
  TOTAL=$((TOTAL + 1))
  bin_fail=0
  bin_name="$(basename -- "$bin")"

  if [ ! -f "$bin" ] || [ ! -r "$bin" ]; then
    printf 'FAIL  %-22s missing or unreadable (%s)\n' "$bin_name" "$bin" >&2
    FAILED=$((FAILED + 1))
    continue
  fi

  # 1. ELF header (fail closed on readelf error or warning)
  if ! hdr="$(LC_ALL=C readelf -Wh "$bin" 2>"$ERR_FILE")" || [ -s "$ERR_FILE" ]; then
    printf 'FAIL  %-22s readelf -Wh error/warning: %s\n' "$bin_name" "$(cat "$ERR_FILE")" >&2
    FAILED=$((FAILED + 1))
    continue
  fi

  elf_class="$(printf '%s\n' "$hdr" | awk -F: '/^[[:space:]]*Class:/ { sub(/^[[:space:]]+/, "", $2); print $2; exit }')"
  elf_data="$(printf '%s\n' "$hdr"  | awk -F: '/^[[:space:]]*Data:/  { sub(/^[[:space:]]+/, "", $2); print $2; exit }')"
  elf_type="$(printf '%s\n' "$hdr"  | awk -F: '/^[[:space:]]*Type:/  { sub(/^[[:space:]]+/, "", $2); print $2; exit }')"
  elf_mach="$(printf '%s\n' "$hdr"  | awk -F: '/^[[:space:]]*Machine:/ { sub(/^[[:space:]]+/, "", $2); print $2; exit }')"

  if [ "$elf_class" != "ELF64" ]; then
    printf 'FAIL  %-22s expected ELF64, got: %s\n' "$bin_name" "$elf_class" >&2
    bin_fail=1
  fi
  case "$elf_data" in
    *"little endian"*) ;;
    *)
      printf 'FAIL  %-22s expected little-endian ELF, got: %s\n' "$bin_name" "$elf_data" >&2
      bin_fail=1
      ;;
  esac
  case "$elf_type" in
    DYN*|EXEC*) ;;
    *)
      printf 'FAIL  %-22s unexpected ELF type: %s\n' "$bin_name" "$elf_type" >&2
      bin_fail=1
      ;;
  esac

  detected_arch="unknown"
  case "$elf_mach" in
    *"X86-64"*) detected_arch="x86_64" ;;
    *"AArch64"*) detected_arch="aarch64" ;;
    *)
      printf 'FAIL  %-22s unsupported ELF machine: %s\n' "$bin_name" "$elf_mach" >&2
      bin_fail=1
      ;;
  esac

  if [ -n "$EXPECT_ARCH" ] && [ "$detected_arch" != "$EXPECT_ARCH" ]; then
    printf 'FAIL  %-22s expected arch %s, got %s (%s)\n' "$bin_name" "$EXPECT_ARCH" "$detected_arch" "$elf_mach" >&2
    bin_fail=1
  fi

  # 2. Program headers: PT_INTERP and non-executable GNU_STACK (fail closed)
  if ! phdrs="$(LC_ALL=C readelf -Wl "$bin" 2>"$ERR_FILE")" || [ -s "$ERR_FILE" ]; then
    printf 'FAIL  %-22s readelf -Wl error/warning: %s\n' "$bin_name" "$(cat "$ERR_FILE")" >&2
    bin_fail=1
    phdrs=""
  fi

  interp="$(printf '%s\n' "$phdrs" | sed -n 's/.*Requesting program interpreter: \([^]]*\)\].*/\1/p' | head -n 1)"
  if [ -n "$interp" ]; then
    case "${detected_arch}:${interp}" in
      x86_64:/lib64/ld-linux-x86-64.so.2|aarch64:/lib/ld-linux-aarch64.so.1) ;;
      *)
        printf 'FAIL  %-22s non-standard PT_INTERP: %s\n' "$bin_name" "$interp" >&2
        bin_fail=1
        ;;
    esac
  fi

  if printf '%s\n' "$phdrs" | grep -E '^[[:space:]]*GNU_STACK[[:space:]]' | grep -q 'RWE'; then
    printf 'FAIL  %-22s executable GNU_STACK (RWE) detected\n' "$bin_name" >&2
    bin_fail=1
  fi

  # 3. Dynamic section: RPATH/RUNPATH/AUDIT/DEPAUDIT, NEEDED, and executable check
  if ! dyn="$(LC_ALL=C readelf -Wd "$bin" 2>"$ERR_FILE")" || [ -s "$ERR_FILE" ]; then
    printf 'FAIL  %-22s readelf -Wd error/warning: %s\n' "$bin_name" "$(cat "$ERR_FILE")" >&2
    bin_fail=1
    dyn=""
  fi

  bad_dyn="$(printf '%s\n' "$dyn" | grep -E '\((RPATH|RUNPATH|AUDIT|DEPAUDIT)\)' || true)"
  if [ -n "$bad_dyn" ]; then
    printf 'FAIL  %-22s forbidden dynamic entry (RPATH/RUNPATH/AUDIT):\n%s\n' "$bin_name" "$bad_dyn" >&2
    bin_fail=1
  fi

  needed_list="$(printf '%s\n' "$dyn" | sed -n 's/.*(NEEDED).*Shared library: \[\([^]]*\)\].*/\1/p')"
  needed_summary=""
  if [ -n "$needed_list" ]; then
    if [ -z "$interp" ]; then
      printf 'FAIL  %-22s has DT_NEEDED without PT_INTERP (shared library, not executable)\n' "$bin_name" >&2
      bin_fail=1
    fi
    for lib in $needed_list; do
      if [ -n "$needed_summary" ]; then
        needed_summary="${needed_summary}, ${lib}"
      else
        needed_summary="${lib}"
      fi
      if ! is_allowed_needed "$lib" "$detected_arch"; then
        printf 'FAIL  %-22s disallowed DT_NEEDED library: %s\n' "$bin_name" "$lib" >&2
        bin_fail=1
      fi
    done
  else
    needed_summary="(static)"
    case "$elf_type" in
      DYN*)
        if [ -z "$interp" ] && ! printf '%s\n' "$dyn" | grep -Eq '\(FLAGS_1\).*PIE'; then
          printf 'FAIL  %-22s ET_DYN without PT_INTERP or PIE flag (shared object)\n' "$bin_name" >&2
          bin_fail=1
        fi
        ;;
    esac
  fi

  # 4. Notes: reject x86-64-v2/v3/v4 ISA-needed requirements (require baseline x86-64)
  if notes="$(LC_ALL=C readelf -Wn "$bin" 2>"$ERR_FILE")" && [ ! -s "$ERR_FILE" ]; then
    isa_needed="$(printf '%s\n' "$notes" | grep -E 'x86 ISA needed:.*x86-64-v[234]' || true)"
    if [ -n "$isa_needed" ]; then
      printf 'FAIL  %-22s requires non-baseline CPU ISA: %s\n' "$bin_name" "$isa_needed" >&2
      bin_fail=1
    fi
  fi

  # 5. Version needs (.gnu.version_r): fail closed on errors or stripped section headers
  if ! ver_raw="$(LC_ALL=C readelf -WV "$bin" 2>"$ERR_FILE")" || [ -s "$ERR_FILE" ]; then
    printf 'FAIL  %-22s readelf -WV error/warning: %s\n' "$bin_name" "$(cat "$ERR_FILE")" >&2
    bin_fail=1
    ver_raw=""
  fi

  ver_needs="$(printf '%s\n' "$ver_raw" | awk '
    /^Version needs section/ { in_need=1; next }
    /^Version (definition|symbols) section/ { in_need=0; next }
    in_need {
      if (match($0, /Name:[[:space:]]+[^[:space:]]+/)) {
        s = substr($0, RSTART, RLENGTH);
        sub(/^Name:[[:space:]]+/, "", s);
        print s;
      }
    }
  ' | LC_ALL=C sort -u)"

  # Prevent section-header stripping (sstrip) bypass: dynamic binaries with NEEDED
  # or VERNEED MUST expose a readable .gnu.version_r section.
  if [ -z "$ver_needs" ] && printf '%s\n' "$dyn" | grep -Eq '\((VERNEED|NEEDED)\)'; then
    printf 'FAIL  %-22s dynamic ELF has VERNEED/NEEDED but no readable .gnu.version_r section\n' "$bin_name" >&2
    bin_fail=1
  fi

  max_seen="0.0"
  if [ -n "$ver_needs" ]; then
    for vname in $ver_needs; do
      case "$vname" in
        GLIBC_PRIVATE)
          printf 'FAIL  %-22s references forbidden private symbol version: %s\n' "$bin_name" "$vname" >&2
          bin_fail=1
          ;;
        GLIBC_*)
          vnum="${vname#GLIBC_}"
          if ! printf '%s\n' "$vnum" | grep -Eq '^[0-9]+\.[0-9]+(\.[0-9]+)?$'; then
            printf 'FAIL  %-22s unparseable GLIBC symbol version: %s\n' "$bin_name" "$vname" >&2
            bin_fail=1
            continue
          fi
          if ! ver_le "$vnum" "$MAX_GLIBC"; then
            printf 'FAIL  %-22s exceeds max GLIBC_%s: requires %s\n' "$bin_name" "$MAX_GLIBC" "$vname" >&2
            bin_fail=1
          fi
          if ! ver_le "$vnum" "$max_seen"; then
            max_seen="$vnum"
          fi
          ;;
        *)
          printf 'FAIL  %-22s disallowed non-GLIBC symbol version requirement: %s\n' "$bin_name" "$vname" >&2
          bin_fail=1
          ;;
      esac
    done
  fi

  size_bytes="$(wc -c < "$bin" | tr -d '[:space:]')"
  size_mb="$(awk -v b="$size_bytes" 'BEGIN { printf "%.2f MiB", b / 1048576.0 }')"

  if [ "$bin_fail" -eq 0 ]; then
    if [ "$max_seen" = "0.0" ]; then
      max_label="none"
    else
      max_label="GLIBC_${max_seen}"
    fi
    printf 'PASS  %-22s arch=%-7s max=%-11s size=%-10s needed=[%s]\n' \
      "$bin_name" "$detected_arch" "$max_label" "$size_mb" "$needed_summary"
  else
    FAILED=$((FAILED + 1))
  fi
done < "$TMP_LIST"

if [ "$FAILED" -gt 0 ]; then
  printf 'ERROR: %d of %d binaries failed portability audit.\n' "$FAILED" "$TOTAL" >&2
  exit 1
fi

printf 'OK: all %d binaries passed portable ELF audit (<= GLIBC_%s).\n' "$TOTAL" "$MAX_GLIBC"
