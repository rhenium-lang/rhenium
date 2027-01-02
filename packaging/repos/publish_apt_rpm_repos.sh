#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Publish GPG-signed static APT and DNF/YUM repositories for Rhenium.
#
# Produces a self-contained static directory tree ready for GitHub Pages
# (e.g. https://packages.rhenium-lang.org/{apt,rpm}/):
#   - rhenium.gpg                  (ASCII-armored public GPG key)
#   - rhenium-archive-keyring.gpg  (Binary dearmored GPG key for APT keyrings)
#   - apt/dists/<suite>/{InRelease,Release,Release.gpg}
#   - apt/dists/<suite>/<comp>/binary-{amd64,arm64}/{Packages,Packages.gz}
#   - apt/pool/<comp>/r/rhenium/*.deb
#   - rpm/rhenium.repo             (works with dnf4, dnf5, yum, and zypper)
#   - rpm/{x86_64,aarch64}/*.rpm   (GPG-signed RPM package headers)
#   - rpm/{x86_64,aarch64}/repodata/{repomd.xml,repomd.xml.asc,...}
#
# Usage:
#   publish_apt_rpm_repos.sh --out-dir DIR --gpg-key KEYID [OPTIONS]
set -eu
umask 022

OUT_DIR=""
BASE_URL="https://packages.rhenium-lang.org"
GPG_KEY=""
GPG_HOME="${GNUPGHOME:-}"
GPG_PASSPHRASE_FILE=""
SUITE="stable"
COMPONENT="main"
SIGN_RPMS=1
VERIFY=1
ALLOW_OVERWRITE=0

usage() {
  cat >&2 <<'EOF'
Usage: publish_apt_rpm_repos.sh --out-dir DIR --gpg-key KEYID [OPTIONS]

Required:
  --out-dir DIR                Output root directory for static repo tree
  --gpg-key KEYID              GPG signing key ID, fingerprint, or UID

Inputs (specify at least one .deb or .rpm):
  --deb FILE                   Add a .deb package (repeatable)
  --deb-dir DIR                Add all *.deb packages from DIR (repeatable)
  --rpm FILE                   Add an .rpm package (repeatable)
  --rpm-dir DIR                Add all *.rpm packages from DIR (repeatable)

Options:
  --base-url URL               Public HTTPS base URL (default: https://packages.rhenium-lang.org)
  --gpg-home DIR               GNUPGHOME directory (default: $GNUPGHOME)
  --gpg-passphrase-file FILE   File containing GPG signing passphrase (mode 0600)
  --suite NAME                 APT suite/codename (default: stable)
  --component NAME             APT component (default: main)
  --no-sign-rpms               Skip signing individual .rpm headers with rpmsign
  --no-verify                  Skip post-publish GPG/RPM signature verification
  --allow-overwrite            Allow replacing an already-published version with different bytes
  -h, --help                   Show this help
EOF
}

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/rhenium-repo-pub.XXXXXX")"
cleanup() {
  rm -rf -- "$TMP_DIR"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

DEB_MANIFEST="${TMP_DIR}/debs.list"
RPM_MANIFEST="${TMP_DIR}/rpms.list"
: > "$DEB_MANIFEST"
: > "$RPM_MANIFEST"

while [ "$#" -gt 0 ]; do
  case "$1" in
    --out-dir)             OUT_DIR="$2"; shift 2 ;;
    --out-dir=*)           OUT_DIR="${1#--out-dir=}"; shift ;;
    --base-url)            BASE_URL="$2"; shift 2 ;;
    --base-url=*)          BASE_URL="${1#--base-url=}"; shift ;;
    --gpg-key)             GPG_KEY="$2"; shift 2 ;;
    --gpg-key=*)           GPG_KEY="${1#--gpg-key=}"; shift ;;
    --gpg-home)            GPG_HOME="$2"; shift 2 ;;
    --gpg-home=*)          GPG_HOME="${1#--gpg-home=}"; shift ;;
    --gpg-passphrase-file) GPG_PASSPHRASE_FILE="$2"; shift 2 ;;
    --gpg-passphrase-file=*) GPG_PASSPHRASE_FILE="${1#--gpg-passphrase-file=}"; shift ;;
    --suite)               SUITE="$2"; shift 2 ;;
    --suite=*)             SUITE="${1#--suite=}"; shift ;;
    --component)           COMPONENT="$2"; shift 2 ;;
    --component=*)         COMPONENT="${1#--component=}"; shift ;;
    --deb)
      [ "$#" -ge 2 ] || { printf 'ERROR: --deb requires a file\n' >&2; exit 2; }
      printf '%s\n' "$2" >> "$DEB_MANIFEST"
      shift 2
      ;;
    --deb-dir)
      [ "$#" -ge 2 ] || { printf 'ERROR: --deb-dir requires a directory\n' >&2; exit 2; }
      [ -d "$2" ] || { printf 'ERROR: --deb-dir not found: %s\n' "$2" >&2; exit 1; }
      find "$2" -maxdepth 2 -type f -name '*.deb' | LC_ALL=C sort >> "$DEB_MANIFEST"
      shift 2
      ;;
    --rpm)
      [ "$#" -ge 2 ] || { printf 'ERROR: --rpm requires a file\n' >&2; exit 2; }
      printf '%s\n' "$2" >> "$RPM_MANIFEST"
      shift 2
      ;;
    --rpm-dir)
      [ "$#" -ge 2 ] || { printf 'ERROR: --rpm-dir requires a directory\n' >&2; exit 2; }
      [ -d "$2" ] || { printf 'ERROR: --rpm-dir not found: %s\n' "$2" >&2; exit 1; }
      find "$2" -maxdepth 2 -type f -name '*.rpm' | LC_ALL=C sort >> "$RPM_MANIFEST"
      shift 2
      ;;
    --no-sign-rpms)    SIGN_RPMS=0; shift ;;
    --no-verify)       VERIFY=0; shift ;;
    --allow-overwrite) ALLOW_OVERWRITE=1; shift ;;
    -h|--help)      usage; exit 0 ;;
    *)              printf 'ERROR: unknown option: %s\n' "$1" >&2; usage; exit 2 ;;
  esac
done

[ -n "$OUT_DIR" ] || { printf 'ERROR: --out-dir is required\n' >&2; exit 2; }
[ -n "$GPG_KEY" ] || { printf 'ERROR: --gpg-key is required\n' >&2; exit 2; }

case "${SUITE}${COMPONENT}${GPG_KEY}${GPG_HOME}${GPG_PASSPHRASE_FILE}" in
  *"
"*) printf 'ERROR: arguments must not contain newlines\n' >&2; exit 2 ;;
esac
if ! printf '%s\n' "$SUITE" | grep -Eq '^[A-Za-z0-9][A-Za-z0-9._-]*$'; then
  printf 'ERROR: invalid --suite name: %s\n' "$SUITE" >&2
  exit 2
fi
if ! printf '%s\n' "$COMPONENT" | grep -Eq '^[A-Za-z0-9][A-Za-z0-9._-]*$'; then
  printf 'ERROR: invalid --component name: %s\n' "$COMPONENT" >&2
  exit 2
fi

if [ ! -s "$DEB_MANIFEST" ] && [ ! -s "$RPM_MANIFEST" ]; then
  printf 'ERROR: at least one .deb or .rpm package must be supplied\n' >&2
  exit 2
fi

command -v gpg >/dev/null 2>&1     || { printf 'ERROR: gpg is required\n' >&2; exit 1; }
command -v python3 >/dev/null 2>&1 || { printf 'ERROR: python3 is required\n' >&2; exit 1; }

if [ -s "$RPM_MANIFEST" ]; then
  command -v createrepo_c >/dev/null 2>&1 || {
    printf 'ERROR: createrepo_c is required to publish RPM repositories\n' >&2
    exit 1
  }
  if [ "$SIGN_RPMS" -eq 1 ]; then
    command -v rpmsign >/dev/null 2>&1 || {
      printf 'ERROR: rpmsign is required to sign RPM headers (or pass --no-sign-rpms)\n' >&2
      exit 1
    }
  fi
fi

BASE_URL="$(printf '%s\n' "$BASE_URL" | sed 's:/*$::')"

# Support RHENIUM_GPG_PASSPHRASE env var via a mode-0600 temp file (never argv)
PASS_FILE=""
if [ -n "$GPG_PASSPHRASE_FILE" ]; then
  [ -r "$GPG_PASSPHRASE_FILE" ] || { printf 'ERROR: unreadable passphrase file: %s\n' "$GPG_PASSPHRASE_FILE" >&2; exit 1; }
  PASS_FILE="$GPG_PASSPHRASE_FILE"
elif [ -n "${RHENIUM_GPG_PASSPHRASE:-}" ]; then
  PASS_FILE="${TMP_DIR}/gpg.pass"
  (umask 077 && printf '%s' "${RHENIUM_GPG_PASSPHRASE}" > "$PASS_FILE")
fi

gpg_cmd() {
  if [ -n "$GPG_HOME" ]; then
    GNUPGHOME="$GPG_HOME" gpg --batch --yes "$@"
  else
    gpg --batch --yes "$@"
  fi
}

gpg_sign() {
  if [ -n "$PASS_FILE" ]; then
    gpg_cmd --pinentry-mode loopback --passphrase-file "$PASS_FILE" \
      --digest-algo SHA256 --local-user "$GPG_KEY" "$@"
  else
    gpg_cmd --pinentry-mode loopback --passphrase '' \
      --digest-algo SHA256 --local-user "$GPG_KEY" "$@"
  fi
}

# Validate signing secret key is present
if ! gpg_cmd --list-secret-keys "$GPG_KEY" >/dev/null 2>&1; then
  printf 'ERROR: GPG secret key not found: %s\n' "$GPG_KEY" >&2
  exit 1
fi

mkdir -p -- "$OUT_DIR"
OUT_DIR="$(CDPATH='' cd -- "$OUT_DIR" && pwd -P)"

# -------------------------------------------------------------------------
# 1. Export public GPG keys (ASCII-armored + binary dearmored)
# -------------------------------------------------------------------------
printf 'Exporting public GPG key (%s)...\n' "$GPG_KEY"
gpg_cmd --armor --export "$GPG_KEY" > "${OUT_DIR}/rhenium.gpg"
[ -s "${OUT_DIR}/rhenium.gpg" ] || { printf 'ERROR: exported rhenium.gpg is empty\n' >&2; exit 1; }
gpg_cmd --export "$GPG_KEY" > "${OUT_DIR}/rhenium-archive-keyring.gpg"
[ -s "${OUT_DIR}/rhenium-archive-keyring.gpg" ] || { printf 'ERROR: exported rhenium-archive-keyring.gpg is empty\n' >&2; exit 1; }
chmod 0644 "${OUT_DIR}/rhenium.gpg" "${OUT_DIR}/rhenium-archive-keyring.gpg"

# -------------------------------------------------------------------------
# 2. Publish APT repository (apt/pool + apt/dists/<suite>)
# -------------------------------------------------------------------------
APT_ROOT="${OUT_DIR}/apt"
APT_POOL="${APT_ROOT}/pool/${COMPONENT}/r/rhenium"
APT_DIST="${APT_ROOT}/dists/${SUITE}"
mkdir -p -- \
  "${APT_POOL}" \
  "${APT_DIST}/${COMPONENT}/binary-amd64" \
  "${APT_DIST}/${COMPONENT}/binary-arm64"

if [ -s "$DEB_MANIFEST" ]; then
  printf 'Staging Debian (.deb) packages...\n'
  while IFS= read -r deb_src; do
    [ -n "$deb_src" ] || continue
    [ -f "$deb_src" ] || { printf 'ERROR: .deb file not found: %s\n' "$deb_src" >&2; exit 1; }
    deb_dst="${APT_POOL}/$(basename -- "$deb_src")"
    if [ -f "$deb_dst" ] && [ "$ALLOW_OVERWRITE" -eq 0 ]; then
      if ! cmp -s -- "$deb_src" "$deb_dst"; then
        printf 'ERROR: refusing to overwrite already-published .deb with different bytes: %s (pass --allow-overwrite to override)\n' "$deb_dst" >&2
        exit 1
      fi
    fi
    cp -f -- "$deb_src" "$deb_dst"
  done < "$DEB_MANIFEST"
fi

printf 'Generating APT Packages and Release metadata...\n'
python3 - "$APT_ROOT" "$SUITE" "$COMPONENT" <<'PYEOF'
import datetime
import gzip
import hashlib
import io
import os
import subprocess
import sys
import tarfile

apt_root, suite, component = sys.argv[1], sys.argv[2], sys.argv[3]
pool_dir = os.path.join(apt_root, "pool", component, "r", "rhenium")
dist_dir = os.path.join(apt_root, "dists", suite)
arches = ("amd64", "arm64")

def open_deb_tar(name, data, deb_path):
    if name.endswith(".xz"):
        mode = "r:xz"
    elif name.endswith(".gz"):
        mode = "r:gz"
    elif name.endswith(".zst"):
        proc = subprocess.run(["zstd", "-dc"], input=data, check=True, capture_output=True)
        data = proc.stdout
        mode = "r:"
    elif name.endswith(".tar"):
        mode = "r:"
    else:
        raise RuntimeError(f"unsupported archive member {name} in {deb_path}")
    return tarfile.open(fileobj=io.BytesIO(data), mode=mode)

def read_deb_control_and_verify_licenses(deb_path):
    # Parse ar archive directly in pure Python so this works with zero dpkg tools.
    # Also verify mandatory license and third-party notice files are packaged.
    ctrl_text = None
    required_docs = {
        "usr/share/doc/rhenium/LICENSE-APACHE",
        "usr/share/doc/rhenium/LICENSE-MIT",
        "usr/share/doc/rhenium/THIRD_PARTY_NOTICES.md",
    }
    found_docs = set()
    with open(deb_path, "rb") as f:
        magic = f.read(8)
        if magic != b"!<arch>\n":
            raise RuntimeError(f"not a valid ar archive: {deb_path}")
        while True:
            hdr = f.read(60)
            if not hdr:
                break
            if len(hdr) < 60:
                raise RuntimeError(f"truncated ar header in {deb_path}")
            name = hdr[:16].decode("ascii", "replace").strip().rstrip("/")
            size = int(hdr[48:58].decode("ascii").strip())
            data = f.read(size)
            if size % 2 == 1:
                f.read(1)
            if name.startswith("control.tar"):
                with open_deb_tar(name, data, deb_path) as tf:
                    for member in tf.getmembers():
                        if member.name in ("control", "./control"):
                            ctrl_text = tf.extractfile(member).read().decode("utf-8")
                            break
            elif name.startswith("data.tar"):
                with open_deb_tar(name, data, deb_path) as tf:
                    for member in tf.getmembers():
                        norm = member.name.lstrip("./")
                        if norm in required_docs and member.size > 0:
                            found_docs.add(norm)
    if ctrl_text is None:
        raise RuntimeError(f"control file missing inside {deb_path}")
    missing_docs = sorted(required_docs - found_docs)
    if missing_docs:
        raise RuntimeError(
            f"mandatory license/notice file(s) missing inside {deb_path}: {', '.join(missing_docs)}"
        )
    return ctrl_text

def hash_file(path):
    h_md5 = hashlib.md5()
    h_sha1 = hashlib.sha1()
    h_sha256 = hashlib.sha256()
    h_sha512 = hashlib.sha512()
    size = 0
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            size += len(chunk)
            h_md5.update(chunk)
            h_sha1.update(chunk)
            h_sha256.update(chunk)
            h_sha512.update(chunk)
    return size, h_md5.hexdigest(), h_sha1.hexdigest(), h_sha256.hexdigest(), h_sha512.hexdigest()

stanzas_by_arch = {a: [] for a in arches}
if os.path.isdir(pool_dir):
    for fname in sorted(os.listdir(pool_dir)):
        if not fname.endswith(".deb"):
            continue
        full = os.path.join(pool_dir, fname)
        if not os.path.isfile(full):
            continue
        ctrl = read_deb_control_and_verify_licenses(full).strip("\n")
        arch = None
        for line in ctrl.splitlines():
            if line.startswith("Architecture:"):
                arch = line.split(":", 1)[1].strip()
                break
        if arch not in stanzas_by_arch:
            raise RuntimeError(f"unexpected Architecture '{arch}' in {full}")
        size, md5, sha1, sha256, sha512 = hash_file(full)
        rel_fn = os.path.relpath(full, apt_root).replace(os.sep, "/")
        stanza = (
            ctrl
            + f"\nFilename: {rel_fn}"
            + f"\nSize: {size}"
            + f"\nMD5sum: {md5}"
            + f"\nSHA1: {sha1}"
            + f"\nSHA256: {sha256}"
            + f"\nSHA512: {sha512}\n"
        )
        stanzas_by_arch[arch].append(stanza)

index_files = []
for arch in arches:
    bin_dir = os.path.join(dist_dir, component, f"binary-{arch}")
    by_hash_256 = os.path.join(bin_dir, "by-hash", "SHA256")
    by_hash_512 = os.path.join(bin_dir, "by-hash", "SHA512")
    os.makedirs(by_hash_256, exist_ok=True)
    os.makedirs(by_hash_512, exist_ok=True)
    pkg_path = os.path.join(bin_dir, "Packages")
    pkg_gz_path = os.path.join(bin_dir, "Packages.gz")
    content = ("\n".join(stanzas_by_arch[arch]) + "\n") if stanzas_by_arch[arch] else ""
    raw = content.encode("utf-8")
    with open(pkg_path, "wb") as f:
        f.write(raw)
    with open(pkg_gz_path, "wb") as gz_raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=gz_raw, mtime=0) as gz:
            gz.write(raw)
    # Publish Acquire-By-Hash copies (SHA256 + SHA512) so APT hits 200 with zero CDN races
    for idx in (pkg_path, pkg_gz_path):
        _, _, _, sha256, sha512 = hash_file(idx)
        with open(idx, "rb") as src_f:
            blob = src_f.read()
        with open(os.path.join(by_hash_256, sha256), "wb") as dst_f:
            dst_f.write(blob)
        with open(os.path.join(by_hash_512, sha512), "wb") as dst_f:
            dst_f.write(blob)
    index_files.append(pkg_path)
    index_files.append(pkg_gz_path)

now_utc = datetime.datetime.now(datetime.timezone.utc).strftime("%a, %d %b %Y %H:%M:%S UTC")
md5_lines, sha1_lines, sha256_lines, sha512_lines = [], [], [], []
for p in sorted(index_files):
    rel = os.path.relpath(p, dist_dir).replace(os.sep, "/")
    size, md5, sha1, sha256, sha512 = hash_file(p)
    md5_lines.append(f" {md5} {size:16d} {rel}")
    sha1_lines.append(f" {sha1} {size:16d} {rel}")
    sha256_lines.append(f" {sha256} {size:16d} {rel}")
    sha512_lines.append(f" {sha512} {size:16d} {rel}")

release_text = "\n".join([
    "Origin: Rhenium",
    "Label: Rhenium",
    f"Suite: {suite}",
    f"Codename: {suite}",
    f"Date: {now_utc}",
    f"Architectures: {' '.join(arches)}",
    f"Components: {component}",
    "Description: Official Rhenium Programming Language APT Repository",
    "Acquire-By-Hash: yes",
    "MD5Sum:",
    *md5_lines,
    "SHA1:",
    *sha1_lines,
    "SHA256:",
    *sha256_lines,
    "SHA512:",
    *sha512_lines,
    "",
])

with open(os.path.join(dist_dir, "Release"), "wb") as f:
    f.write(release_text.encode("utf-8"))
PYEOF

printf 'Signing APT Release and InRelease (SHA-256)...\n'
rm -f -- "${APT_DIST}/Release.gpg" "${APT_DIST}/InRelease"
gpg_sign --armor --detach-sign --output "${APT_DIST}/Release.gpg" "${APT_DIST}/Release"
gpg_sign --clearsign --output "${APT_DIST}/InRelease" "${APT_DIST}/Release"

# -------------------------------------------------------------------------
# 3. Publish DNF/YUM RPM repository (rpm/{x86_64,aarch64} + rpm/rhenium.repo)
# -------------------------------------------------------------------------
RPM_ROOT="${OUT_DIR}/rpm"
mkdir -p -- "${RPM_ROOT}/x86_64" "${RPM_ROOT}/aarch64"

if [ -s "$RPM_MANIFEST" ]; then
  printf 'Staging and signing RPM packages...\n'
  while IFS= read -r rpm_src; do
    [ -n "$rpm_src" ] || continue
    [ -f "$rpm_src" ] || { printf 'ERROR: .rpm file not found: %s\n' "$rpm_src" >&2; exit 1; }
    rpm_arch="$(rpm -qp --qf '%{ARCH}' "$rpm_src" 2>/dev/null || true)"
    case "$rpm_arch" in
      x86_64|aarch64) ;;
      *)
        printf 'ERROR: unexpected RPM arch "%s" for %s\n' "$rpm_arch" "$rpm_src" >&2
        exit 1
        ;;
    esac
    rpm_files="$(rpm -qpl "$rpm_src" 2>/dev/null || true)"
    for req_lic in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md; do
      if ! printf '%s\n' "$rpm_files" | grep -Fxq "/usr/share/licenses/rhenium/${req_lic}"; then
        printf 'ERROR: mandatory %%license file /usr/share/licenses/rhenium/%s missing inside %s\n' "$req_lic" "$rpm_src" >&2
        exit 1
      fi
    done
    rpm_dst="${RPM_ROOT}/${rpm_arch}/$(basename -- "$rpm_src")"
    if [ -f "$rpm_dst" ] && [ "$ALLOW_OVERWRITE" -eq 0 ]; then
      src_hdr="$(rpm -qp --qf '%{SHA256HEADER}' "$rpm_src" 2>/dev/null || true)"
      dst_hdr="$(rpm -qp --qf '%{SHA256HEADER}' "$rpm_dst" 2>/dev/null || true)"
      if [ -z "$src_hdr" ] || [ "$src_hdr" != "$dst_hdr" ]; then
        printf 'ERROR: refusing to overwrite already-published .rpm with different header digest: %s (pass --allow-overwrite to override)\n' "$rpm_dst" >&2
        exit 1
      fi
    fi
    cp -f -- "$rpm_src" "$rpm_dst"

    if [ "$SIGN_RPMS" -eq 1 ]; then
      # Reject whitespace/quotes in paths interpolated into RPM's %__gpg_sign_cmd macro
      case "${PASS_FILE}${GPG_HOME}${GPG_KEY}" in
        *" "*|*"	"*|*"\""*|*"'"*)
          printf 'ERROR: GPG key/path arguments must not contain whitespace or quotes when signing RPMs\n' >&2
          exit 1
          ;;
      esac
      gpg_bin="$(command -v gpg)"
      # RPM's %__gpg_sign_cmd uses token 0 as exec path and token 1 as argv[0].
      if [ -n "$PASS_FILE" ]; then
        gpg_sign_cmd="${gpg_bin} gpg --batch --no-verbose --no-armor --pinentry-mode loopback --passphrase-file ${PASS_FILE} --digest-algo sha256 --no-secmem-warning -u \"%{_gpg_name}\" -sbo %{__signature_filename} %{__plaintext_filename}"
      else
        gpg_sign_cmd="${gpg_bin} gpg --batch --no-verbose --no-armor --pinentry-mode loopback --digest-algo sha256 --no-secmem-warning -u \"%{_gpg_name}\" -sbo %{__signature_filename} %{__plaintext_filename}"
      fi
      if [ -n "$GPG_HOME" ]; then
        GNUPGHOME="$GPG_HOME" rpmsign --addsign \
          --define "_signature gpg" \
          --define "_gpg_path ${GPG_HOME}" \
          --define "_gpg_name ${GPG_KEY}" \
          --define "_gpg_digest_algo sha256" \
          --define "__gpg ${gpg_bin}" \
          --define "__gpg_sign_cmd ${gpg_sign_cmd}" \
          "$rpm_dst" >/dev/null
      else
        rpmsign --addsign \
          --define "_signature gpg" \
          --define "_gpg_name ${GPG_KEY}" \
          --define "_gpg_digest_algo sha256" \
          --define "__gpg ${gpg_bin}" \
          --define "__gpg_sign_cmd ${gpg_sign_cmd}" \
          "$rpm_dst" >/dev/null
      fi
    fi
  done < "$RPM_MANIFEST"
fi

if command -v createrepo_c >/dev/null 2>&1; then
  printf 'Generating and signing RPM repodata (x86_64, aarch64)...\n'
  for rpm_arch in x86_64 aarch64; do
    arch_dir="${RPM_ROOT}/${rpm_arch}"
    createrepo_c --quiet --general-compress-type=gz "$arch_dir"
    rm -f -- "${arch_dir}/repodata/repomd.xml.asc"
    gpg_sign --armor --detach-sign \
      --output "${arch_dir}/repodata/repomd.xml.asc" \
      "${arch_dir}/repodata/repomd.xml"
  done
fi

cat > "${RPM_ROOT}/rhenium.repo" <<EOF
[rhenium]
name=Rhenium Programming Language (\$basearch)
baseurl=${BASE_URL}/rpm/\$basearch/
enabled=1
gpgcheck=1
repo_gpgcheck=1
gpgkey=${BASE_URL}/rhenium.gpg
metadata_expire=1h
EOF
chmod 0644 "${RPM_ROOT}/rhenium.repo"

# -------------------------------------------------------------------------
# 4. GitHub Pages static site metadata (.nojekyll + index.html)
# -------------------------------------------------------------------------
: > "${OUT_DIR}/.nojekyll"
cat > "${OUT_DIR}/index.html" <<EOF
<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <title>Rhenium Linux Package Repositories</title>
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <style>
    body { font-family: system-ui, -apple-system, sans-serif; max-width: 780px; margin: 2.5rem auto; padding: 0 1.25rem; line-height: 1.55; color: #18181b; }
    pre { background: #f4f4f5; padding: 1rem; border-radius: 6px; overflow-x: auto; font-size: 0.9rem; }
    code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; }
    h1, h2 { margin-top: 1.75rem; }
  </style>
</head>
<body>
  <h1>Rhenium Package Repositories</h1>
  <p>GPG-signed native <code>apt</code> and <code>dnf</code>/<code>yum</code> repositories for <a href="https://rhenium-lang.org">Rhenium</a> (Linux <code>x86_64</code> and <code>aarch64</code>, portable <code>manylinux_2_28</code> / glibc &ge; 2.28 binaries).</p>
  <p>Signing key: <a href="./rhenium.gpg"><code>rhenium.gpg</code></a> (ASCII-armored) · <a href="./rhenium-archive-keyring.gpg"><code>rhenium-archive-keyring.gpg</code></a> (binary keyring)</p>

  <h2>Debian / Ubuntu (APT)</h2>
  <pre><code>sudo install -d -m 0755 /etc/apt/keyrings
curl -fsSL ${BASE_URL}/rhenium.gpg | sudo tee /etc/apt/keyrings/rhenium.asc &gt;/dev/null
echo "deb [signed-by=/etc/apt/keyrings/rhenium.asc] ${BASE_URL}/apt ${SUITE} ${COMPONENT}" | sudo tee /etc/apt/sources.list.d/rhenium.list &gt;/dev/null
sudo apt-get update &amp;&amp; sudo apt-get install -y rhenium</code></pre>

  <h2>Fedora / RHEL / Rocky / AlmaLinux (DNF / YUM)</h2>
  <pre><code>sudo curl -fsSL ${BASE_URL}/rpm/rhenium.repo -o /etc/yum.repos.d/rhenium.repo
sudo dnf install -y rhenium</code></pre>

  <h2>Licensing</h2>
  <p>Rhenium is dual-licensed under <strong>Apache-2.0 OR MIT</strong> (<a href="https://github.com/rhenium-lang/rhenium">source repository</a>). Installed Linux packages include <code>LICENSE-APACHE</code>, <code>LICENSE-MIT</code>, and full third-party notices for statically linked components in <code>/usr/share/doc/rhenium/THIRD_PARTY_NOTICES.md</code> (and <code>/usr/share/licenses/rhenium/THIRD_PARTY_NOTICES.md</code> on RPM systems). See also <a href="https://rhenium-lang.org/licenses/">rhenium-lang.org/licenses/</a>.</p>
</body>
</html>
EOF
chmod 0644 "${OUT_DIR}/index.html"

# -------------------------------------------------------------------------
# 5. Post-Publish Cryptographic Self-Verification
# -------------------------------------------------------------------------
if [ "$VERIFY" -eq 1 ]; then
  printf 'Verifying published GPG signatures in isolated temporary keyring...\n'
  VERIFY_GNUPG="${TMP_DIR}/verify-gnupg"
  mkdir -p -- "$VERIFY_GNUPG"
  chmod 0700 "$VERIFY_GNUPG"

  GNUPGHOME="$VERIFY_GNUPG" gpg --batch --quiet --import "${OUT_DIR}/rhenium.gpg"
  GNUPGHOME="$VERIFY_GNUPG" gpg --batch --quiet --verify "${APT_DIST}/Release.gpg" "${APT_DIST}/Release"
  GNUPGHOME="$VERIFY_GNUPG" gpg --batch --quiet --verify "${APT_DIST}/InRelease"

  if [ -f "${RPM_ROOT}/x86_64/repodata/repomd.xml.asc" ]; then
    for rpm_arch in x86_64 aarch64; do
      GNUPGHOME="$VERIFY_GNUPG" gpg --batch --quiet --verify \
        "${RPM_ROOT}/${rpm_arch}/repodata/repomd.xml.asc" \
        "${RPM_ROOT}/${rpm_arch}/repodata/repomd.xml"
    done
  fi

  if [ "$SIGN_RPMS" -eq 1 ] && command -v rpm >/dev/null 2>&1; then
    VERIFY_RPMDB="${TMP_DIR}/verify-rpmdb"
    mkdir -p -- "$VERIFY_RPMDB"
    # Pre-create .rpm.lock so unprivileged `rpm --dbpath ... --import` succeeds on RPM 4.16+
    : > "${VERIFY_RPMDB}/.rpm.lock"
    rpm --dbpath "$VERIFY_RPMDB" --import "${OUT_DIR}/rhenium.gpg"
    for rpm_arch in x86_64 aarch64; do
      for pkg in "${RPM_ROOT}/${rpm_arch}/"*.rpm; do
        [ -f "$pkg" ] || continue
        sig_out="$(rpm --dbpath "$VERIFY_RPMDB" --checksig "$pkg")"
        printf '  %s\n' "$sig_out"
        printf '%s\n' "$sig_out" | grep -q 'digests signatures OK' || {
          printf 'ERROR: RPM signature verification failed for %s\n' "$pkg" >&2
          exit 1
        }
      done
    done
  fi
  printf 'All APT & RPM GPG signatures verified cleanly.\n'
fi

printf 'Published APT & RPM repositories to %s\n' "$OUT_DIR"
