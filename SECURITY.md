# Security Policy

## Scope

Rhenium is a statically verified compiler and proof checker. We treat the following classes of bugs as security-relevant issues:

- **Verification or proof-kernel soundness holes:** A safe Rhenium program (outside `unsafe`) that compiles cleanly yet triggers out-of-bounds memory access, integer overflow outside `wrapping`, use-after-free, invalid enum values, `const` mutation, or accepts a forged `.rhcert` / SMT refutation certificate in `ProofKernel` or `SmtProofChecker`.
- **Constant-time (`secret`) non-interference leaks:** A program using `secret` types that lowers to secret-dependent control flow, memory/lane indexing, division/remainder, or variable-time shift instructions without an explicit `declassify(...)`.
- **Translation validation bypasses:** Unsound LLVM `-O2` miscompilations accepted by `--verify-translation --require-formal-tv`.
- **Memory safety bugs in host tooling:** Crashes, buffer overflows, or arbitrary code execution in `rheniumc`, `rhenium-lsp`, `rhenium-fmt`, `rhenium-verify-cert`, `rhenium-c-import`, or `rhenium-doc` when processing untrusted `.rhn`, `.rhi`, `.rhcert`, or `.capi` inputs.

## Supported Versions

During the `0.x` series, security and soundness fixes are applied to `main` and the latest minor release (`0.1.x`).

## Reporting a Vulnerability

**Please do not report exploitable vulnerabilities or soundness bypasses in public GitHub issues before coordinated triage.**

Use one of these private channels:

1. **GitHub Private Vulnerability Reporting (preferred):** [github.com/rhenium-lang/rhenium/security/advisories/new](https://github.com/rhenium-lang/rhenium/security/advisories/new)
2. **Email:** `security@rhenium-lang.org`

Please include:

- Minimal reproducing `.rhn` source, `.rhcert`/`.rhi` artifact, or C++ unit test
- Exact `rheniumc` / `rhenium-verify-cert` flags and target triple
- Expected rejection vs. observed behavior (and compiler/LLVM version)

## Response Expectations

- **Acknowledgement:** Within 3 business days.
- **Triage & severity assessment:** Within 7 business days.
- **Disclosure:** Once a fix and regression test are merged and released, we publish a GitHub Security Advisory with credit to the reporter (unless anonymity is requested).

Ordinary completeness limitations (where the prover conservatively rejects a valid program or returns `Unknown` and refuses to compile) are non-security bugs and can be filed directly as public GitHub issues.
