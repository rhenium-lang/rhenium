#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Universal zero-sudo installer for Rhenium (Linux x86_64/aarch64, macOS arm64).
#
# Usage:
#   curl -fsSL https://rhenium-lang.org/install.sh | sh
#   curl -fsSL https://rhenium-lang.org/install.sh | sh -s -- --version 0.1.0
#   sh install.sh [--version VER] [--prefix DIR] [--dry-run] [--uninstall]
#
# Environment overrides:
#   RHENIUM_VERSION          Release version (same as --version)
#   RHENIUM_INSTALL_PREFIX   Install prefix (default: $HOME/.local)
#   RHENIUM_INSTALL_BASE_URL Override release asset base URL (for mirrors/tests)
set -eu

REPO="rhenium-lang/rhenium"
INSTALL_BINS="rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import"

usage() {
  cat <<'EOF'
Rhenium Universal Installer (Linux x86_64/aarch64, macOS arm64)

Usage:
  install.sh [OPTIONS]

Options:
  -v, --version VER    Install a specific release version (e.g. 0.1.0 or v0.1.0)
  -p, --prefix DIR     Install prefix (default: ~/.local; binaries in DIR/bin)
  -n, --dry-run        Resolve target and print actions without modifying files
      --uninstall      Remove Rhenium binaries and data installed under --prefix
      --base-url URL   Override download base URL (mirrors or local testing)
      --gpg-key FILE   Verify optional SHA256SUMS.txt.asc with local GPG key file
  -h, --help           Show this help message

Examples:
  curl -fsSL https://rhenium-lang.org/install.sh | sh
  curl -fsSL https://rhenium-lang.org/install.sh | sh -s -- --version 0.1.0
  curl -fsSL https://rhenium-lang.org/install.sh | sh -s -- --prefix "$HOME/.rhenium"
  curl -fsSL https://rhenium-lang.org/install.sh | sh -s -- --uninstall
EOF
}

say() {
  printf '%s\n' "$*"
}

warn() {
  printf 'WARNING: %s\n' "$*" >&2
}

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

check_tool() {
  command -v "$1" >/dev/null 2>&1 || die "required tool '$1' not found on PATH"
}

ver_ge() {
  awk -v a="$1" -v b="$2" 'BEGIN {
    na = split(a, va, ".");
    nb = split(b, vb, ".");
    n = (na > nb) ? na : nb;
    for (i = 1; i <= n; i++) {
      ia = (i <= na) ? (va[i] + 0) : 0;
      ib = (i <= nb) ? (vb[i] + 0) : 0;
      if (ia > ib) exit 0;
      if (ia < ib) exit 1;
    }
    exit 0;
  }'
}

is_known_bin() {
  ikb_name="$1"
  for ikb_b in ${INSTALL_BINS}; do
    if [ "${ikb_name}" = "${ikb_b}" ]; then
      return 0
    fi
  done
  return 1
}

# Strict downloader: enforces HTTPS + TLS 1.2 for all https:// URLs.
# Plain http:// is permitted ONLY when explicitly requested via --base-url.
download_file() {
  df_url="$1"
  df_out="$2"
  case "${df_url}" in
    https://*)
      if [ "${FETCHER}" = "curl" ]; then
        curl -fsSL --proto '=https' --tlsv1.2 --retry 3 --retry-delay 1 -o "${df_out}" "${df_url}"
      else
        wget -q --https-only --secure-protocol=TLSv1_2 --tries=3 -O "${df_out}" "${df_url}"
      fi
      ;;
    http://*)
      if [ -z "${BASE_URL}" ]; then
        die "refusing insecure HTTP download without explicit --base-url: ${df_url}"
      fi
      case "${df_url}" in
        http://127.0.0.1[:/]*|http://localhost[:/]*|http://\[::1\][:/]*) ;;
        *) warn "downloading over unencrypted HTTP because --base-url was set: ${df_url}" ;;
      esac
      if [ "${FETCHER}" = "curl" ]; then
        curl -fsSL --proto '=http' -o "${df_out}" "${df_url}"
      else
        wget -q -O "${df_out}" "${df_url}"
      fi
      ;;
    *)
      die "unsupported URL scheme: ${df_url}"
      ;;
  esac
}

compute_sha256() {
  cs_file="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    cs_line="$(sha256sum -- "${cs_file}")"
    printf '%s\n' "${cs_line%% *}" | tr '[:upper:]' '[:lower:]'
  elif command -v shasum >/dev/null 2>&1; then
    cs_line="$(shasum -a 256 -- "${cs_file}")"
    printf '%s\n' "${cs_line%% *}" | tr '[:upper:]' '[:lower:]'
  elif command -v openssl >/dev/null 2>&1; then
    openssl dgst -sha256 -- "${cs_file}" | awk '{print tolower($NF)}'
  else
    die "no SHA-256 verification tool found (need sha256sum, shasum, or openssl)"
  fi
}

detect_target() {
  dt_os="$(uname -s)"
  dt_arch="$(uname -m)"

  case "${dt_os}" in
    Linux)
      case "${dt_arch}" in
        x86_64|amd64)   TARGET="linux-x86_64" ;;
        aarch64|arm64)  TARGET="linux-aarch64" ;;
        *)
          die "unsupported Linux CPU architecture: ${dt_arch} (supported: x86_64, aarch64)"
          ;;
      esac
      if command -v ldd >/dev/null 2>&1; then
        if ldd --version 2>&1 | grep -qi 'musl'; then
          die "musl libc detected (e.g. Alpine). Prebuilt Rhenium Linux binaries target GNU libc (glibc >= 2.28). Build from source with 'make' or use a glibc container."
        fi
      fi
      if command -v getconf >/dev/null 2>&1; then
        dt_glibc="$(getconf GNU_LIBC_VERSION 2>/dev/null | awk '{print $2}' || true)"
        if [ -n "${dt_glibc}" ]; then
          if ! ver_ge "${dt_glibc}" "2.28"; then
            die "glibc ${dt_glibc} is older than the minimum supported glibc 2.28"
          fi
        fi
      fi
      ;;
    Darwin)
      case "${dt_arch}" in
        arm64|aarch64)
          TARGET="macos-arm64"
          ;;
        x86_64)
          if command -v sysctl >/dev/null 2>&1 && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || echo 0)" = "1" ]; then
            TARGET="macos-arm64"
          else
            die "prebuilt macOS binaries currently target Apple Silicon (arm64). On Intel Macs, build from source: https://github.com/${REPO}"
          fi
          ;;
        *)
          die "unsupported macOS architecture: ${dt_arch}"
          ;;
      esac
      ;;
    *)
      die "unsupported operating system: ${dt_os} (supported: Linux x86_64/aarch64, macOS arm64)"
      ;;
  esac
}

validate_version() {
  vv_raw="$1"
  case "${vv_raw}" in
    *"
"*) die "invalid release version (contains newline)" ;;
  esac
  vv_ver="${vv_raw#v}"
  if ! printf '%s\n' "${vv_ver}" | grep -Eq '^[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$'; then
    die "invalid release version '${vv_raw}' (expected semver like 0.1.0 or v0.1.0)"
  fi
  VERSION="${vv_ver}"
  TAG="v${vv_ver}"
}

resolve_latest_version() {
  if [ -n "${BASE_URL}" ]; then
    die "--version is required when --base-url is specified"
  fi
  rl_latest_url="https://github.com/${REPO}/releases/latest"
  rl_tag=""

  if [ "${FETCHER}" = "curl" ]; then
    rl_eff="$(curl -fsSL --proto '=https' --tlsv1.2 -o /dev/null -w '%{url_effective}' "${rl_latest_url}" 2>/dev/null || true)"
    case "${rl_eff}" in
      */releases/tag/*)
        rl_tag="${rl_eff##*/releases/tag/}"
        ;;
    esac
  else
    rl_hdr="$(wget -qS --spider --https-only --secure-protocol=TLSv1_2 "${rl_latest_url}" 2>&1 || true)"
    rl_loc="$(printf '%s\n' "${rl_hdr}" | awk 'tolower($1) == "location:" { print $2 }' | tr -d '\r' | tail -n 1)"
    case "${rl_loc}" in
      */releases/tag/*)
        rl_tag="${rl_loc##*/releases/tag/}"
        ;;
    esac
  fi

  if [ -z "${rl_tag}" ]; then
    rl_api="https://api.github.com/repos/${REPO}/releases/latest"
    rl_tmp="$(mktemp "${TMPDIR:-/tmp}/rhenium-latest.XXXXXX")"
    if download_file "${rl_api}" "${rl_tmp}" 2>/dev/null; then
      rl_tag="$(sed -n 's/.*"tag_name"[[:space:]]*:[[:space:]]*"\([^"]*\)".*/\1/p' "${rl_tmp}" | head -n 1)"
    fi
    rm -f -- "${rl_tmp}"
  fi

  if [ -z "${rl_tag}" ]; then
    die "could not determine latest Rhenium release version (pass --version X.Y.Z explicitly)"
  fi
  validate_version "${rl_tag}"
}

do_uninstall() {
  # Refuse to uninstall unless this prefix was installed by install.sh
  # (prevents accidentally removing .deb/.rpm system packages under /usr).
  if [ ! -f "${MANIFEST_FILE}" ]; then
    die "no Rhenium installer manifest found at ${MANIFEST_FILE} (refusing to remove unmanaged files under ${PREFIX})"
  fi

  if [ "${DRY_RUN}" -eq 1 ]; then
    say "[dry-run] Would uninstall Rhenium from ${PREFIX}"
    for u_bin in ${INSTALL_BINS}; do
      if [ -e "${BIN_DIR}/${u_bin}" ] || [ -L "${BIN_DIR}/${u_bin}" ]; then
        say "  rm -f ${BIN_DIR}/${u_bin}"
      fi
    done
    if [ -d "${SHARE_DIR}" ]; then
      say "  rm -rf ${SHARE_DIR}"
    fi
    if [ -d "${LIB_DIR}" ]; then
      say "  rm -rf ${LIB_DIR}"
    fi
    if [ -d "${DOC_DIR}" ]; then
      say "  rm -rf ${DOC_DIR}"
    fi
    return 0
  fi

  u_removed=0
  while IFS= read -r u_entry; do
    case "${u_entry}" in
      ""|"#"*) continue ;;
      *".."*)  continue ;;
    esac
    # Only ever remove exact known Rhenium binaries directly under BIN_DIR
    u_dir="$(dirname -- "${u_entry}")"
    u_base="$(basename -- "${u_entry}")"
    if [ "${u_dir}" = "${BIN_DIR}" ] && is_known_bin "${u_base}"; then
      if [ -e "${BIN_DIR}/${u_base}" ] || [ -L "${BIN_DIR}/${u_base}" ]; then
        rm -f -- "${BIN_DIR}/${u_base}"
        u_removed=$((u_removed + 1))
      fi
    fi
  done < "${MANIFEST_FILE}"

  rm -rf -- "${SHARE_DIR}"
  if [ -d "${LIB_DIR}" ]; then
    rm -rf -- "${LIB_DIR}"
  fi
  if [ -d "${DOC_DIR}" ]; then
    rm -rf -- "${DOC_DIR}"
  fi

  say "Uninstalled Rhenium from ${PREFIX} (${u_removed} binaries removed)."
}

# Wrap execution in main() invoked at EOF so a truncated `curl | sh` stream
# fails with a shell syntax error instead of partially executing.
main() {
  REQ_VERSION="${RHENIUM_VERSION:-}"
  PREFIX="${RHENIUM_INSTALL_PREFIX:-${HOME:-}/.local}"
  BASE_URL="${RHENIUM_INSTALL_BASE_URL:-}"
  GPG_KEY_FILE=""
  DRY_RUN=0
  UNINSTALL=0
  FETCHER=""
  TARGET=""
  VERSION=""
  TAG=""

  while [ "$#" -gt 0 ]; do
    case "$1" in
      -v|--version)
        [ "$#" -ge 2 ] || die "--version requires an argument"
        REQ_VERSION="$2"
        shift 2
        ;;
      --version=*)
        REQ_VERSION="${1#--version=}"
        shift
        ;;
      -p|--prefix)
        [ "$#" -ge 2 ] || die "--prefix requires an argument"
        PREFIX="$2"
        shift 2
        ;;
      --prefix=*)
        PREFIX="${1#--prefix=}"
        shift
        ;;
      -n|--dry-run)
        DRY_RUN=1
        shift
        ;;
      --uninstall)
        UNINSTALL=1
        shift
        ;;
      --base-url)
        [ "$#" -ge 2 ] || die "--base-url requires an argument"
        BASE_URL="$2"
        shift 2
        ;;
      --base-url=*)
        BASE_URL="${1#--base-url=}"
        shift
        ;;
      --gpg-key)
        [ "$#" -ge 2 ] || die "--gpg-key requires a file path"
        GPG_KEY_FILE="$2"
        shift 2
        ;;
      --gpg-key=*)
        GPG_KEY_FILE="${1#--gpg-key=}"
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
      *)
        die "unknown option: $1 (run with --help for usage)"
        ;;
    esac
  done

  if [ "$#" -gt 0 ]; then
    die "unexpected positional argument: $1"
  fi

  if [ -z "${PREFIX}" ] || [ "${PREFIX}" = "/.local" ]; then
    die "HOME is unset and --prefix was not provided"
  fi

  PREFIX="$(printf '%s\n' "${PREFIX}" | sed 's:/*$::')"
  if [ -z "${PREFIX}" ]; then
    die "refusing to install into filesystem root '/'"
  fi
  case "${PREFIX}" in
    -*) PREFIX="./${PREFIX}" ;;
  esac

  BIN_DIR="${PREFIX}/bin"
  LIB_DIR="${PREFIX}/lib/rhenium"
  SHARE_DIR="${PREFIX}/share/rhenium"
  DOC_DIR="${PREFIX}/share/doc/rhenium"
  MANIFEST_FILE="${SHARE_DIR}/.install-manifest"

  if [ "${UNINSTALL}" -eq 1 ]; then
    do_uninstall
    exit 0
  fi

  if command -v curl >/dev/null 2>&1; then
    FETCHER="curl"
  elif command -v wget >/dev/null 2>&1; then
    FETCHER="wget"
  else
    die "neither 'curl' nor 'wget' is installed"
  fi

  check_tool tar
  check_tool mktemp
  check_tool uname
  if ! command -v xz >/dev/null 2>&1; then
    if [ "$(uname -s)" != "Darwin" ]; then
      check_tool xz
    fi
  fi

  if [ -n "${GPG_KEY_FILE}" ]; then
    [ -r "${GPG_KEY_FILE}" ] || die "unreadable --gpg-key file: ${GPG_KEY_FILE}"
    check_tool gpg
  fi

  detect_target

  if [ -n "${REQ_VERSION}" ]; then
    validate_version "${REQ_VERSION}"
  else
    resolve_latest_version
  fi

  PKG_NAME="rhenium-${VERSION}-${TARGET}"
  ARCHIVE_NAME="${PKG_NAME}.tar.xz"
  CHECKSUMS_NAME="SHA256SUMS.txt"

  if [ -n "${BASE_URL}" ]; then
    CLEAN_BASE="$(printf '%s\n' "${BASE_URL}" | sed 's:/*$::')"
    ARCHIVE_URL="${CLEAN_BASE}/${ARCHIVE_NAME}"
    CHECKSUMS_URL="${CLEAN_BASE}/${CHECKSUMS_NAME}"
    CHECKSUMS_SIG_URL="${CLEAN_BASE}/${CHECKSUMS_NAME}.asc"
  else
    ARCHIVE_URL="https://github.com/${REPO}/releases/download/${TAG}/${ARCHIVE_NAME}"
    CHECKSUMS_URL="https://github.com/${REPO}/releases/download/${TAG}/${CHECKSUMS_NAME}"
    CHECKSUMS_SIG_URL="https://github.com/${REPO}/releases/download/${TAG}/${CHECKSUMS_NAME}.asc"
  fi

  if [ "${DRY_RUN}" -eq 1 ]; then
    say "Rhenium installer (dry-run)"
    say "  Version:      ${VERSION} (${TAG})"
    say "  Target:       ${TARGET}"
    say "  Archive URL:  ${ARCHIVE_URL}"
    say "  Checksums:    ${CHECKSUMS_URL}"
    say "  Install dir:  ${BIN_DIR}"
    say "  Binaries:     ${INSTALL_BINS}"
    exit 0
  fi

  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-install.XXXXXX")"
  cleanup() {
    if [ -n "${TMP_DIR:-}" ] && [ -d "${TMP_DIR}" ]; then
      rm -rf -- "${TMP_DIR}"
    fi
  }
  trap cleanup EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM

  ARCHIVE_PATH="${TMP_DIR}/${ARCHIVE_NAME}"
  CHECKSUMS_PATH="${TMP_DIR}/${CHECKSUMS_NAME}"

  say "Installing Rhenium ${VERSION} (${TARGET}) into ${PREFIX}..."
  say "  Downloading ${CHECKSUMS_NAME}..."
  download_file "${CHECKSUMS_URL}" "${CHECKSUMS_PATH}" || die "failed to download ${CHECKSUMS_URL}"

  if [ -n "${GPG_KEY_FILE}" ]; then
    CHECKSUMS_SIG_PATH="${TMP_DIR}/${CHECKSUMS_NAME}.asc"
    say "  Downloading and verifying ${CHECKSUMS_NAME}.asc..."
    download_file "${CHECKSUMS_SIG_URL}" "${CHECKSUMS_SIG_PATH}" || die "failed to download ${CHECKSUMS_SIG_URL}"
    GPG_TMP="${TMP_DIR}/gnupg"
    mkdir -p -- "${GPG_TMP}"
    chmod 0700 "${GPG_TMP}"
    GNUPGHOME="${GPG_TMP}" gpg --batch --quiet --import "${GPG_KEY_FILE}"
    GNUPGHOME="${GPG_TMP}" gpg --batch --quiet --verify "${CHECKSUMS_SIG_PATH}" "${CHECKSUMS_PATH}" \
      || die "GPG signature verification failed for ${CHECKSUMS_NAME}"
    say "  GPG signature on ${CHECKSUMS_NAME} verified."
  fi

  say "  Downloading ${ARCHIVE_NAME}..."
  download_file "${ARCHIVE_URL}" "${ARCHIVE_PATH}" || die "failed to download ${ARCHIVE_URL}"

  # Strict SHA-256 verification BEFORE extraction
  say "  Verifying SHA-256 checksum..."
  EXPECTED_SHA="$(awk -v target="${ARCHIVE_NAME}" '
    {
      sub(/\r$/, "");
      if (NF < 2) next;
      hash = $1;
      file = $2;
      sub(/^\*/, "", file);
      sub(/^\.\//, "", file);
      if (file == target) {
        count++;
        found = tolower(hash);
      }
    }
    END {
      if (count == 1) print found;
      else if (count > 1) print "DUPLICATE";
    }
  ' "${CHECKSUMS_PATH}")"

  if [ "${EXPECTED_SHA}" = "DUPLICATE" ]; then
    die "duplicate checksum entries for ${ARCHIVE_NAME} in ${CHECKSUMS_NAME}"
  fi
  if [ -z "${EXPECTED_SHA}" ]; then
    die "no SHA-256 entry found for ${ARCHIVE_NAME} in ${CHECKSUMS_NAME}"
  fi
  if ! printf '%s\n' "${EXPECTED_SHA}" | grep -Eq '^[0-9a-f]{64}$'; then
    die "malformed SHA-256 checksum for ${ARCHIVE_NAME} in ${CHECKSUMS_NAME}: ${EXPECTED_SHA}"
  fi

  ACTUAL_SHA="$(compute_sha256 "${ARCHIVE_PATH}")"
  if [ "${ACTUAL_SHA}" != "${EXPECTED_SHA}" ]; then
    printf 'ERROR: SHA-256 checksum mismatch for %s\n' "${ARCHIVE_NAME}" >&2
    printf '  expected: %s\n' "${EXPECTED_SHA}" >&2
    printf '  actual:   %s\n' "${ACTUAL_SHA}" >&2
    exit 1
  fi
  say "  SHA-256 verified (${ACTUAL_SHA})."

  # Archive path traversal check BEFORE extraction
  LIST_PATH="${TMP_DIR}/tar.list"
  tar -tJf "${ARCHIVE_PATH}" > "${LIST_PATH}" || die "failed to list archive contents"

  BAD_ENTRY="$(awk -v root="${PKG_NAME}" '
    {
      p = $0;
      sub(/^\.\//, "", p);
      if (p ~ /^\//) { print p; exit 0 }
      if (p == ".." || p ~ /^\.\.\// || p ~ /\/\.\.\// || p ~ /\/\.\.$/) { print p; exit 0 }
      if (p != root && p != root "/" && index(p, root "/") != 1) { print p; exit 0 }
    }
  ' "${LIST_PATH}")"

  if [ -n "${BAD_ENTRY}" ]; then
    die "refusing archive with unexpected or unsafe path entry: ${BAD_ENTRY}"
  fi

  EXTRACT_DIR="${TMP_DIR}/extract"
  mkdir -p -- "${EXTRACT_DIR}"
  tar -xJf "${ARCHIVE_PATH}" -C "${EXTRACT_DIR}"

  # Reject any symlinks inside extracted archive (defense against symlink traversal)
  SYMLINKS="$(find "${EXTRACT_DIR}" -type l | head -n 1 || true)"
  if [ -n "${SYMLINKS}" ]; then
    die "refusing archive containing unexpected symlink: ${SYMLINKS}"
  fi

  STAGE_ROOT="${EXTRACT_DIR}/${PKG_NAME}"
  [ -d "${STAGE_ROOT}/bin" ] || die "archive missing expected directory ${PKG_NAME}/bin"

  for bin_name in ${INSTALL_BINS}; do
    bin_src="${STAGE_ROOT}/bin/${bin_name}"
    if [ ! -f "${bin_src}" ]; then
      die "archive missing expected regular binary: ${PKG_NAME}/bin/${bin_name}"
    fi
  done

  # Verify staged rheniumc executes BEFORE modifying PREFIX
  chmod 0755 "${STAGE_ROOT}/bin/rheniumc"
  INSTALLED_VER="$("${STAGE_ROOT}/bin/rheniumc" --version 2>&1)" \
    || die "staged rheniumc failed to execute on this host"

  # Atomic installation into PREFIX using mktemp (no predictable temp filenames)
  mkdir -p -- "${BIN_DIR}" "${SHARE_DIR}"
  MANIFEST_TMP="${TMP_DIR}/install-manifest"
  printf '# Rhenium %s (%s)\n' "${VERSION}" "${TARGET}" > "${MANIFEST_TMP}"

  for bin_name in ${INSTALL_BINS}; do
    bin_src="${STAGE_ROOT}/bin/${bin_name}"
    bin_dst="${BIN_DIR}/${bin_name}"
    bin_tmp="$(mktemp "${BIN_DIR}/.${bin_name}.XXXXXX")"
    cp -- "${bin_src}" "${bin_tmp}"
    # Portable BSD + GNU chmod: do NOT pass `--` after mode (fails on macOS BSD chmod)
    chmod 0755 "${bin_tmp}"
    mv -f -- "${bin_tmp}" "${bin_dst}"
    printf '%s\n' "${bin_dst}" >> "${MANIFEST_TMP}"
  done

  # Replace docs, std, and OS runtime shim cleanly (no stale files left across upgrades)
  if [ -d "${STAGE_ROOT}/share/doc/rhenium" ]; then
    rm -rf -- "${DOC_DIR}"
    mkdir -p -- "${DOC_DIR}"
    cp -R -- "${STAGE_ROOT}/share/doc/rhenium/." "${DOC_DIR}/"
  fi

  if [ -d "${STAGE_ROOT}/share/rhenium/std" ]; then
    rm -rf -- "${SHARE_DIR}/std"
    mkdir -p -- "${SHARE_DIR}/std"
    cp -R -- "${STAGE_ROOT}/share/rhenium/std/." "${SHARE_DIR}/std/"
  fi

  if [ -d "${STAGE_ROOT}/share/rhenium/runtime" ]; then
    rm -rf -- "${SHARE_DIR}/runtime"
    mkdir -p -- "${SHARE_DIR}/runtime"
    cp -R -- "${STAGE_ROOT}/share/rhenium/runtime/." "${SHARE_DIR}/runtime/"
  fi

  if [ -d "${STAGE_ROOT}/lib/rhenium" ]; then
    rm -rf -- "${LIB_DIR}"
    mkdir -p -- "${LIB_DIR}"
    cp -R -- "${STAGE_ROOT}/lib/rhenium/." "${LIB_DIR}/"
  fi

  mv -f -- "${MANIFEST_TMP}" "${MANIFEST_FILE}"

  say "Installed ${INSTALLED_VER} to ${BIN_DIR}"

  # Print PATH instructions ONLY when BIN_DIR is not already on PATH
  BIN_DIR_CANON="$(CDPATH='' cd -- "${BIN_DIR}" 2>/dev/null && pwd -P || printf '%s' "${BIN_DIR}")"
  ON_PATH=0
  OLD_IFS="${IFS}"
  IFS=":"
  for p_elem in ${PATH:-}; do
    [ -n "${p_elem}" ] || continue
    p_clean="$(printf '%s\n' "${p_elem}" | sed 's:/*$::')"
    if [ "${p_clean}" = "${BIN_DIR}" ] || [ "${p_clean}" = "${BIN_DIR_CANON}" ]; then
      ON_PATH=1
      break
    fi
  done
  IFS="${OLD_IFS}"

  if [ "${ON_PATH}" -eq 0 ]; then
    say ""
    say "${BIN_DIR} is not currently on your PATH. Add it to your shell profile:"
    case "$(basename -- "${SHELL:-sh}")" in
      zsh)
        say "  echo 'export PATH=\"${BIN_DIR}:\$PATH\"' >> ~/.zshrc"
        say "  export PATH=\"${BIN_DIR}:\$PATH\""
        ;;
      fish)
        say "  fish_add_path \"${BIN_DIR}\""
        ;;
      bash)
        say "  echo 'export PATH=\"${BIN_DIR}:\$PATH\"' >> ~/.bashrc"
        say "  export PATH=\"${BIN_DIR}:\$PATH\""
        ;;
      *)
        say "  export PATH=\"${BIN_DIR}:\$PATH\""
        ;;
    esac
  fi
}

main "$@"
