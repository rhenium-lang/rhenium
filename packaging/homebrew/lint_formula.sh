#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Strict offline validator and Homebrew style/audit linter for Formula/rhenium.rb.
# Portable across POSIX sh (dash/bash/BSD sh) and awk (mawk 1.3.4 / gawk / BSD awk).
# Runs `ruby -c` when Ruby is available, enforces Homebrew `brew audit --strict`
# structural invariants (including `FormulaAudit/ComponentsOrder` for `on_macos`
# and `on_linux`), and optionally runs `brew style` / `brew audit --strict` when
# `--with-brew` is passed.
#
# Usage:
#   lint_formula.sh [--with-brew] [--brew-name <tap/formula>] <path/to/Formula/rhenium.rb>
set -eu

with_brew=0
brew_name=""
formula=""

while [ "$#" -gt 0 ]; do
  case "$1" in
    --with-brew)
      with_brew=1
      shift
      ;;
    --brew-name)
      [ "$#" -ge 2 ] || { printf 'ERROR: --brew-name requires tap/formula\n' >&2; exit 2; }
      brew_name="$2"
      with_brew=1
      shift 2
      ;;
    --brew-name=*)
      brew_name="${1#--brew-name=}"
      with_brew=1
      shift
      ;;
    -h|--help)
      printf 'Usage: lint_formula.sh [--with-brew] [--brew-name <tap/formula>] <Formula/rhenium.rb>\n' >&2
      exit 0
      ;;
    *)
      if [ -n "$formula" ]; then
        printf 'ERROR: unexpected extra argument: %s\n' "$1" >&2
        exit 2
      fi
      formula="$1"
      shift
      ;;
  esac
done

if [ -z "$formula" ] || [ ! -r "$formula" ] || [ ! -f "$formula" ]; then
  printf 'ERROR: formula file not found or unreadable: %s\n' "${formula:-<missing>}" >&2
  exit 2
fi

fail_count=0
fail() {
  printf 'FAIL: %s\n' "$1" >&2
  fail_count=$((fail_count + 1))
}

# 1. Ruby parser check when Ruby is installed on the host/runner.
if command -v ruby >/dev/null 2>&1; then
  if ! ruby -c "$formula" >/dev/null 2>&1; then
    ruby -c "$formula" >&2 || true
    fail "ruby -c syntax check failed"
  fi
fi

# 2. Structural, security, and `brew audit --strict` style checks.
# Avoids `{N}` regex intervals for mawk 1.3.4 portability.
awk '
BEGIN {
  depth = 0
  in_heredoc = 0
  heredoc_end = ""
  in_top_on_system = 0
  has_class = 0
  has_desc = 0
  has_homepage = 0
  has_license = 0
  has_livecheck = 0
  has_on_macos = 0
  has_on_linux = 0
  has_install = 0
  has_test = 0
  url_count = 0
  sha_count = 0
  errs = 0
}
function err(msg) {
  printf("FAIL:%d: %s\n", NR, msg) > "/dev/stderr"
  errs++
}
{
  raw = $0
  if (raw ~ /\r$/) {
    err("CRLF line ending detected (must use LF)")
    sub(/\r$/, "", raw)
  }
  if (raw ~ /[ \t]+$/) {
    err("trailing whitespace")
  }
  if (raw ~ /\t/) {
    err("tab indentation (Homebrew requires 2-space indentation)")
  }
  if (length(raw) > 118 && raw !~ /^[ ]*url /) {
    err("line exceeds 118-character Homebrew style limit (" length(raw) " chars)")
  }

  # Handle heredoc bodies verbatim without counting Ruby block keywords inside them.
  if (in_heredoc) {
    trimmed = raw
    sub(/^[ ]+/, "", trimmed)
    if (trimmed == heredoc_end) {
      in_heredoc = 0
      heredoc_end = ""
    }
    next
  }

  # Skip pure comment lines.
  if (raw ~ /^[ ]*#/) {
    next
  }

  # Reject leftover placeholders anywhere outside comments.
  if (raw ~ /(REPLACE_WITH|TODO|FIXME|PLACEHOLDER|00000000000000000000000000000000)/) {
    err("placeholder token found in formula")
  }

  # Detect heredoc start (`<<~TAG` or `<<-TAG` or `<<TAG`).
  if (match(raw, /<<[~-]?[A-Z0-9_]+/)) {
    tag = substr(raw, RSTART, RLENGTH)
    sub(/^<<[~-]?/, "", tag)
    in_heredoc = 1
    heredoc_end = tag
  }

  if (raw ~ /^class Rhenium < Formula$/) {
    has_class = 1
    depth++
    next
  }

  if (raw ~ /^  desc "/) {
    has_desc = 1
    d = raw
    sub(/^  desc "/, "", d)
    sub(/"$/, "", d)
    if (length(d) == 0 || length(d) > 80) {
      err("desc length must be 1..80 chars (got " length(d) ")")
    }
    if (d ~ /^[Aa]n?[ ]|^[Tt]he[ ]/) {
      err("desc must not start with an article (A/An/The)")
    }
    if (d ~ /[.!?]$/) {
      err("desc must not end with punctuation")
    }
    if (tolower(d) ~ /rhenium/) {
      err("desc must not repeat the formula name")
    }
  }

  if (raw ~ /^  homepage "https:\/\//) {
    has_homepage = 1
  } else if (raw ~ /^  homepage /) {
    err("homepage must use HTTPS")
  }

  if (raw ~ /^  license any_of: \["Apache-2\.0", "MIT"\]$/) {
    has_license = 1
  }

  if (raw ~ /^  livecheck do$/) has_livecheck = 1
  if (raw ~ /^  on_macos do$/) {
    has_on_macos = 1
    in_top_on_system = 1
  }
  if (raw ~ /^  on_linux do$/) {
    has_on_linux = 1
    in_top_on_system = 1
  }
  if (raw ~ /^  def install$/) has_install = 1
  if (raw ~ /^  test do$/) has_test = 1

  # Homebrew FormulaAudit/ComponentsOrder forbids `url`/`sha256` as direct
  # children of top-level `on_macos` / `on_linux` (depth == 2); they must be
  # nested inside `on_arm` / `on_intel` (depth >= 3).
  if (in_top_on_system && depth == 2 && (raw ~ /^[ ]*url "/ || raw ~ /^[ ]*sha256 "/)) {
    err("url/sha256 must not be a direct child of top-level on_macos/on_linux (violates FormulaAudit/ComponentsOrder)")
  }

  if (raw ~ /^[ ]*url "/) {
    url_count++
    if (raw !~ /^[ ]*url "https:\/\//) {
      err("download url must use HTTPS")
    }
  }

  if (raw ~ /^[ ]*sha256 "/) {
    sha_count++
    digest = raw
    sub(/^[ ]*sha256 "/, "", digest)
    if (digest !~ /"$/) {
      err("malformed sha256 line")
    } else {
      sub(/"$/, "", digest)
      if (length(digest) != 64 || digest !~ /^[0-9a-f]+$/) {
        err("sha256 must be a 64-character lowercase hex digest")
      }
    }
  }

  # Reject class-level `odie` (crashes `brew search` / `brew readall` on unsupported hosts).
  if (depth == 1 && raw ~ /^[ ]*odie([ ]|$)/) {
    err("odie must not be called at class scope")
  }

  # Track Ruby block nesting for line-leading block openers and `end`.
  if (raw ~ /^[ ]*(class|module|def|if|unless|case|while|until|for)([ ]|$)/ && raw !~ /[ ]end$/) {
    depth++
  } else if (raw ~ / do([ ]+\|[^|]+\|)?$/) {
    depth++
  }
  if (raw ~ /^[ ]*end$/) {
    depth--
    if (depth == 1) {
      in_top_on_system = 0
    }
    if (depth < 0) {
      err("unexpected `end` (negative block depth)")
    }
  }
}
END {
  if (in_heredoc) err("unterminated heredoc (" heredoc_end ")")
  if (depth != 0) err("unbalanced Ruby block nesting (final depth=" depth ")")
  if (!has_class) err("missing `class Rhenium < Formula`")
  if (!has_desc) err("missing valid `desc`")
  if (!has_homepage) err("missing HTTPS `homepage`")
  if (!has_license) err("missing `license any_of: [\"Apache-2.0\", \"MIT\"]`")
  if (!has_livecheck) err("missing `livecheck` block")
  if (!has_on_macos) err("missing `on_macos` block")
  if (!has_on_linux) err("missing `on_linux` block")
  if (!has_install) err("missing `def install`")
  if (!has_test) err("missing `test do` block")
  if (url_count < 3) err("expected at least 3 platform URLs (got " url_count ")")
  if (sha_count != url_count) err("sha256 count (" sha_count ") != url count (" url_count ")")
  exit (errs > 0 ? 1 : 0)
}
' "$formula" || fail_count=$((fail_count + 1))

# 3. Verify all 6 toolchain binaries and real smoke-test assertions are present.
for bin_name in rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import; do
  if ! grep -Eq -e "^[[:space:]]*${bin_name}$" "$formula"; then
    fail "missing installed binary entry: $bin_name"
  fi
done

for pattern in \
  'rheniumc --version' \
  'rhenium-fmt.*--check' \
  'rheniumc.*--check.*--minimal-tcb' \
  '--emit-certificate=' \
  'rhenium-verify-cert.*--minimal-tcb' \
  '--emit-obj=' \
  'assert_path_exists' \
  'LICENSE-APACHE' \
  'LICENSE-MIT' \
  'README\.md'; do
  if ! grep -Eq -e "$pattern" "$formula"; then
    fail "formula missing required install/test check matching: $pattern"
  fi
done

# 4. Optional native Homebrew style & strict audit when requested.
# Modern Homebrew disables `brew audit <file-path>` and requires auditing by
# tap-qualified formula name. When `--brew-name` is omitted, stage an ephemeral
# local tap (`local/rhenium-lint`) and clean it up afterward.
if [ "$with_brew" = "1" ]; then
  if ! command -v brew >/dev/null 2>&1; then
    fail '--with-brew requested, but brew is not installed'
  elif [ -n "$brew_name" ]; then
    brew style "$brew_name" || fail "brew style failed"
    brew audit --strict "$brew_name" || fail "brew audit --strict failed"
  else
    tmp_tap="local/rhenium-lint-$$"
    cleanup_tap() {
      brew untap "$tmp_tap" >/dev/null 2>&1 || true
    }
    trap cleanup_tap EXIT
    trap 'exit 129' HUP
    trap 'exit 130' INT
    trap 'exit 143' TERM
    brew tap-new --no-git "$tmp_tap" >/dev/null || fail "brew tap-new failed"
    tmp_tap_dir="$(brew --repository "$tmp_tap")"
    cp "$formula" "$tmp_tap_dir/Formula/rhenium.rb"
    if brew help trust >/dev/null 2>&1; then
      brew trust "$tmp_tap" >/dev/null || fail "brew trust failed"
    fi
    brew style "${tmp_tap}/rhenium" || fail "brew style failed"
    brew audit --strict "${tmp_tap}/rhenium" || fail "brew audit --strict failed"
    cleanup_tap
    trap - EXIT HUP INT TERM
  fi
fi

if [ "$fail_count" -ne 0 ]; then
  printf 'lint_formula.sh: FAILED (%d check(s) failed) on %s\n' "$fail_count" "$formula" >&2
  exit 1
fi

printf 'lint_formula.sh: OK (%s)\n' "$formula"
