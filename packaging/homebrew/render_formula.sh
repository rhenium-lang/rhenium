#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Render Formula/rhenium.rb for rhenium-lang/homebrew-tap from a release version
# and its SHA256SUMS.txt manifest.
#
# Portable across POSIX sh (dash/bash/BSD sh) and awk (mawk 1.3.4 / gawk / BSD awk).
#
# Usage:
#   render_formula.sh --version <ver> --checksums <SHA256SUMS.txt> \
#     [--repo <owner/repo>] [--min-macos <codename>] [--output <path>]
set -eu

usage() {
  cat >&2 <<'EOF'
Usage: render_formula.sh --version <ver> --checksums <SHA256SUMS.txt> [OPTIONS]

Render a Homebrew Formula (Formula/rhenium.rb) for prebuilt STATIC_LLVM=1
Rhenium release archives (macOS Apple Silicon and Linux x86-64/AArch64, plus
macOS Intel automatically if present in SHA256SUMS.txt).

Options:
  --version <ver>         Release version (e.g. 0.1.0 or v0.1.0) [required]
  --checksums <path>      Path to SHA256SUMS.txt [required]
  --repo <owner/repo>     GitHub repository (default: rhenium-lang/rhenium)
  --min-macos <codename>  Minimum macOS Homebrew symbol (default: sequoia)
  --output <path>         Destination file (default: stdout; writes atomically)
  -h, --help              Show this help
EOF
}

# Validate that $1 contains no CR/LF newlines and matches ERE $2 in full.
# Avoids `grep -Eq` line-by-line matching (which permits multiline injection)
# and avoids `{N}` intervals unsupported by Debian/Ubuntu mawk 1.3.4.
validate_single_line() {
  awk 'BEGIN {
    v = ARGV[1]
    pat = ARGV[2]
    if (index(v, "\n") != 0 || index(v, "\r") != 0) exit 1
    if (v !~ pat) exit 1
    exit 0
  }' "$1" "$2"
}

version=""
checksums_file=""
repo="rhenium-lang/rhenium"
min_macos="sequoia"
output_path=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --version)
      [ "$#" -ge 2 ] || { printf 'ERROR: --version requires an argument\n' >&2; exit 2; }
      version="$2"
      shift 2
      ;;
    --version=*)
      version="${1#--version=}"
      shift
      ;;
    --checksums)
      [ "$#" -ge 2 ] || { printf 'ERROR: --checksums requires a path\n' >&2; exit 2; }
      checksums_file="$2"
      shift 2
      ;;
    --checksums=*)
      checksums_file="${1#--checksums=}"
      shift
      ;;
    --repo)
      [ "$#" -ge 2 ] || { printf 'ERROR: --repo requires owner/repo\n' >&2; exit 2; }
      repo="$2"
      shift 2
      ;;
    --repo=*)
      repo="${1#--repo=}"
      shift
      ;;
    --min-macos)
      [ "$#" -ge 2 ] || { printf 'ERROR: --min-macos requires a codename\n' >&2; exit 2; }
      min_macos="$2"
      shift 2
      ;;
    --min-macos=*)
      min_macos="${1#--min-macos=}"
      shift
      ;;
    --output|-o)
      [ "$#" -ge 2 ] || { printf 'ERROR: %s requires a path\n' "$1" >&2; exit 2; }
      output_path="$2"
      shift 2
      ;;
    --output=*)
      output_path="${1#--output=}"
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      printf 'ERROR: unknown option: %s\n' "$1" >&2
      usage
      exit 2
      ;;
  esac
done

if [ -z "$version" ] || [ -z "$checksums_file" ]; then
  printf 'ERROR: --version and --checksums are required\n' >&2
  usage
  exit 2
fi

# Accept optional leading "v" (e.g. v0.1.0 -> 0.1.0).
version="${version#v}"

# Strict single-line validation prevents Ruby string/template injection.
# Stable Homebrew tap publishes stable X.Y.Z releases only (prerelease suffixes
# like -rc.1 trigger asymmetric Homebrew URL version detection across macOS arm64
# vs Linux x86_64 and must not overwrite the public stable formula).
if ! validate_single_line "$version" '^[0-9]+\.[0-9]+\.[0-9]+$'; then
  printf 'ERROR: invalid release version "%s" (expected stable single-line X.Y.Z; prereleases are excluded from the stable Homebrew tap)\n' "$version" >&2
  exit 1
fi

if ! validate_single_line "$repo" '^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$'; then
  printf 'ERROR: invalid GitHub repo "%s" (expected single-line owner/repo)\n' "$repo" >&2
  exit 1
fi

if ! validate_single_line "$min_macos" '^[a-z][a-z0-9_]*$'; then
  printf 'ERROR: invalid --min-macos codename "%s"\n' "$min_macos" >&2
  exit 1
fi

if [ ! -r "$checksums_file" ] || [ ! -f "$checksums_file" ]; then
  printf 'ERROR: checksums file is not a readable regular file: %s\n' "$checksums_file" >&2
  exit 1
fi

# Extract a single 64-hex lowercase SHA-256 digest for exact basename $1 from
# standard sha256sum / shasum -a 256 output. Portable across mawk, gawk, and
# BSD awk (uses explicit length checks instead of `{64}` regex intervals).
lookup_sha256() {
  target_name="$1"
  required="$2"
  result="$(awk -v target="$target_name" '
    /^[ \t]*$/ { next }
    /^[ \t]*#/ { next }
    {
      line = $0
      sub(/\r$/, "", line)
      # Expect: <64-hex><spaces/tabs>[*]<path>
      if (length(line) < 66) next
      digest = substr(line, 1, 64)
      if (digest !~ /^[0-9A-Fa-f]+$/) next
      rest = substr(line, 65)
      if (rest !~ /^[ \t]+/) next
      sub(/^[ \t]+\*?/, "", rest)
      if (rest == "") next
      # Normalize basename so paths like ./foo or release-artifacts/foo match.
      n = split(rest, parts, "/")
      base = parts[n]
      if (base == target) {
        low = tolower(digest)
        if (found != "" && found != low) {
          exit 2
        }
        found = low
      }
    }
    END {
      if (found != "") {
        printf("%s\n", found)
      }
    }
  ' "$checksums_file")" || {
    printf 'ERROR: conflicting duplicate SHA-256 entries for %s in %s\n' \
      "$target_name" "$checksums_file" >&2
    exit 1
  }

  if [ -z "$result" ]; then
    if [ "$required" = "required" ]; then
      printf 'ERROR: missing SHA-256 entry for %s in %s\n' \
        "$target_name" "$checksums_file" >&2
      exit 1
    fi
    return 0
  fi

  if ! awk 'BEGIN { v = ARGV[1]; exit !(length(v) == 64 && v ~ /^[0-9a-f]+$/) }' "$result"; then
    printf 'ERROR: invalid SHA-256 digest "%s" for %s\n' "$result" "$target_name" >&2
    exit 1
  fi

  printf '%s\n' "$result"
}

tag="v${version}"
base_url="https://github.com/${repo}/releases/download/${tag}"

macos_arm64_file="rhenium-${version}-macos-arm64.tar.xz"
macos_x86_64_file="rhenium-${version}-macos-x86_64.tar.xz"
linux_x86_64_file="rhenium-${version}-linux-x86_64.tar.xz"
linux_aarch64_file="rhenium-${version}-linux-aarch64.tar.xz"

macos_arm64_sha="$(lookup_sha256 "$macos_arm64_file" required)"
macos_x86_64_sha="$(lookup_sha256 "$macos_x86_64_file" optional)"
linux_x86_64_sha="$(lookup_sha256 "$linux_x86_64_file" required)"
linux_aarch64_sha="$(lookup_sha256 "$linux_aarch64_file" required)"

render_formula() {
  cat <<EOF
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
class Rhenium < Formula
  desc "Statically verified systems language for C and C++ libraries"
  homepage "https://rhenium-lang.org"
  license any_of: ["Apache-2.0", "MIT"]

  livecheck do
    url :stable
    strategy :github_latest
  end

  on_macos do
EOF

  if [ -n "$macos_x86_64_sha" ]; then
    cat <<EOF
    depends_on macos: :${min_macos}

    on_arm do
      url "${base_url}/${macos_arm64_file}"
      sha256 "${macos_arm64_sha}"
    end

    on_intel do
      url "${base_url}/${macos_x86_64_file}"
      sha256 "${macos_x86_64_sha}"
    end
EOF
  else
    # Keep `url`/`sha256` inside nested `on_arm`/`on_intel` blocks (Homebrew's
    # `FormulaAudit/ComponentsOrder` forbids `url` as a direct child of
    # `on_macos`, while providing a URL in `on_intel` prevents `brew info` and
    # `brew readall` on Intel Macs from crashing with `Formula requires at least
    # a URL` before `depends_on arch: :arm64` runs).
    cat <<EOF
    depends_on arch: :arm64
    depends_on macos: :${min_macos}

    on_arm do
      url "${base_url}/${macos_arm64_file}"
      sha256 "${macos_arm64_sha}"
    end

    on_intel do
      url "${base_url}/${macos_arm64_file}"
      sha256 "${macos_arm64_sha}"
    end
EOF
  fi

  cat <<EOF
  end

  on_linux do
    on_intel do
      url "${base_url}/${linux_x86_64_file}"
      sha256 "${linux_x86_64_sha}"
    end

    on_arm do
      url "${base_url}/${linux_aarch64_file}"
      sha256 "${linux_aarch64_sha}"
    end
  end

  def install
EOF

  if [ -z "$macos_x86_64_sha" ]; then
    cat <<EOF
    if OS.mac? && Hardware::CPU.intel?
      odie <<~EOS
        Prebuilt macOS binaries require Apple Silicon (arm64).
        On Intel Macs, build from source instead:
          https://github.com/${repo}/blob/main/docs/building.md
      EOS
    end

EOF
  fi

  cat <<'EOF'
    %w[
      rheniumc
      rhenium-fmt
      rhenium-lsp
      rhenium-verify-cert
      rhenium-doc
      rhenium-c-import
    ].each do |tool|
      bin.install "bin/#{tool}"
    end

    doc_files = Dir["share/doc/rhenium/*"]
    if doc_files.any?
      doc.install doc_files
    else
      %w[
        LICENSE-APACHE
        LICENSE-MIT
        THIRD_PARTY_NOTICES.md
        GOVERNANCE.md
        README.md
      ].each do |file|
        doc.install file if (buildpath/file).exist?
      end
    end

    share_files = Dir["share/rhenium/*"]
    pkgshare.install share_files if share_files.any?
    pkgshare.install "std" if (buildpath/"std").directory? && !(pkgshare/"std").exist?
    pkgshare.install "examples" if (buildpath/"examples").directory? && !(pkgshare/"examples").exist?

    lib_files = Dir["lib/rhenium/*"]
    (lib/"rhenium").install lib_files if lib_files.any?
  end

  def caveats
    <<~EOS
      `rheniumc --check` and `--emit-obj` are self-contained (static LLVM and built-in SMT solver).
      Linking native executables (`rheniumc file.rhn -o out`) uses the system C compiler
      (Xcode Command Line Tools on macOS).
      `rhenium-c-import` loads `libclang` lazily from Xcode Command Line Tools, Homebrew `llvm`,
      or `RHENIUM_LIBCLANG`.
    EOS
  end

  test do
    assert_match "rheniumc #{version}", shell_output("#{bin}/rheniumc --version")

    (testpath/"safe_add.rhn").write <<~RHENIUM
      module homebrew_test;
      u64 safe_add(u64 a, u64 b)
      requires a <= 1000
      requires b <= 1000
      ensures result == a + b
      {
          return a + b;
      }

      i32 main() {
          assert safe_add(20, 22) == 42;
          return 0;
      }
    RHENIUM

    system bin/"rhenium-fmt", "--check", testpath/"safe_add.rhn"
    system bin/"rheniumc", "--check",
           "--emit-certificate=#{testpath}/safe_add.rhcert",
           testpath/"safe_add.rhn"
    assert_path_exists testpath/"safe_add.rhcert"
    system bin/"rhenium-verify-cert", testpath/"safe_add.rhcert"
    system bin/"rheniumc", "-O2",
           "--emit-obj=#{testpath}/safe_add.o",
           testpath/"safe_add.rhn"
    assert_path_exists testpath/"safe_add.o"
    if (pkgshare/"std/ifaces/std.core.fmt.rhi").exist?
      (testpath/"std_smoke.rhn").write <<~RHENIUM
        module homebrew_std_smoke;
        import std.core.fmt;

        pub u64 parse_or_zero(const u8[] s) {
            match fmt.parse_u64(s) {
                .ok(v) => {
                    return v;
                }
                .err(_) => {
                    return 0;
                }
            }
        }
      RHENIUM
      system bin/"rheniumc", "--check", testpath/"std_smoke.rhn"
    end
    assert_predicate bin/"rhenium-lsp", :executable?
    assert_predicate bin/"rhenium-doc", :executable?
    assert_path_exists doc/"THIRD_PARTY_NOTICES.md"
    assert_match "Usage: rhenium-c-import", shell_output("#{bin}/rhenium-c-import --help")
  end
end
EOF
}

if [ -z "$output_path" ] || [ "$output_path" = "-" ]; then
  render_formula
else
  out_dir="$(dirname "$output_path")"
  mkdir -p "$out_dir"
  tmp_file="$(mktemp "${out_dir}/.rhenium.rb.XXXXXX")"
  cleanup() {
    rm -f "$tmp_file"
  }
  trap cleanup EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM
  render_formula > "$tmp_file"
  chmod 0644 "$tmp_file"
  mv -f "$tmp_file" "$output_path"
  trap - EXIT HUP INT TERM
fi
