# Rhenium Self-Hosted SMT Solver Architecture

## Goals & Non-Negotiable Invariants

Rhenium ships a **zero-external-solver-dependency**, in-process SMT solver written in **pure verified Rhenium** (`smt/*.rhn`), powering both Tier-2 source verification (`VerificationProver`) and native 1..128-bit `QF_BV` + `QF_AUFBV` LLVM `-O2` optimization validation (`TranslationValidator`). The legacy C++ simplex backend has been retired; production `rheniumc` links `librhenium_smt.a` directly and requires zero external SMT binaries on `PATH`.

Five invariants govern the solver architecture:

1. **Non-circular Stage-0 verification**: All 12 modules under `smt/*.rhn` verify and compile under `rheniumc_stage0` with `--smt-solver=none --no-abort-alloc -O2` (Tier-1 SSA abstract interpretation only; Stage 0 links only `SmtBackendNone.cpp`, zero solver code, and ignores `RHENIUM_SMT_SOLVER`).
2. **Zero `unsafe` & deterministic resource bounds**: Solver modules contain zero `unsafe` blocks, zero raw pointers, zero foreign calls, and zero aborting allocations. Every loop operates over bounded caller-owned arenas with explicit `rlimit` fuel accounting (`decreases fuel`).
3. **Proof-carrying `UNSAT` witnesses**: Every `UNSAT` verdict carries a serialized `RSPF` v1 refutation witness (RUP clause derivation or Farkas LP/B&B/Disjunction tree) checked by the isolated `rhenium_proof_kernel` target.
4. **Independent `SAT` model checking**: Every `SAT` verdict is decoded from `RSMR` v1 and independently evaluated against the original typed `SmtQuery` by `EvaluateSmtQueryModel` (enforcing declared bit-widths, exact canonical array equality, checked `i128` arithmetic, and scoped bounded quantifiers).
5. **Fail closed**: Resource exhaustion, workspace overflow, unsupported theories/semantics, incomplete quantifier instantiation, or any failed model/proof check returns `Unknown`.

---

## Implemented Theories (`smt/`)

| Module(s) | Theory / Engine | Role in Rhenium |
|---|---|---|
| `status.rhn`, `wire.rhn` | `RSMT` v1 / `RSMR` v1 / `RSPF` v1 binary protocol + full opcode-level `validate_typed_dag` | Zero-copy C ABI boundary (`rhn_smt_solve`) rejecting ill-typed sorts/widths before solving |
| `sat_cdcl.rhn`, `bool_solver.rhn` | CDCL SAT (2WL + blocking literals, 1-UIP + minimization, EVSIDS, phase saving, Luby/LBD restarts, online RUP logging) | Core Boolean search engine and bit-blasting backend |
| `bv_aig.rhn`, `bv_solver.rhn` | Exact 1..128-bit `QF_BV` (word-level rewrites, known-bits propagation, hash-consed AIG + Tseitin lowering, add/sub/mul/udiv/urem/sdiv/srem/shifts/overflow/bit-ops) | Bitwise Rhenium obligations + LLVM `-O2` scalar refinement |
| `bigint.rhn`, `lia_simplex.rhn`, `lia_eval.rhn`, `lia_solver.rhn` | Arbitrary-precision `BigInt`/`BigRat`, Dutertre–de Moura Dual Simplex, Bland anti-cycling, integer B&B, Farkas certificates, restricted `QF_NIA` (Euclidean/truncating `div`/`mod`, interval-McCormick envelopes, bounded BV bridge) | Slice bounds, contracts, loop invariants, allocation sizes, alignment/stride arithmetic |
| `uf_array.rhn`, `entry.rhn` | `QF_UF`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange` (structural CSE + O(N) DAG memoization, Ackermannization, McCarthy `select`/`store` read-over-write, finite-domain extensionality, nested 8-deep substitution stack) | Pure `spec` functions, `forall` invariants, LLVM symbolic memory/GEP/`memcpy` refinement |

---

## Four-Stage Verified Bootstrap

```text
STAGE 0 (exec platform — solver-free C++17 seed):
  :rhenium_source + :rhenium_proof_kernel + :rhenium_smt_common + :rhenium_smt_none
    -> :rhenium_frontend_stage0 -> :rhenium_codegen_stage0 -> :rheniumc_stage0

STAGE 1 (target platform — compiled & proved by rheniumc_stage0):
  :rheniumc_stage0 [-O2 --smt-solver=none --no-abort-alloc]
    -> smt/*.rhn  (12 modules: .o, .rhi, .rhcert v3 + rhenium_smt.h)
    -> ar rcsD -> librhenium_smt.a (:librhenium_smt via cc_import)

STAGE 2 (final zero-dependency compiler & fixed-point check):
  :librhenium_smt + :rhenium_smt_backend
    -> :rhenium_frontend -> :rheniumc, :rhenium_lsp, :rhenium_translation_validator
  :smt_fixed_point_test recompiles smt/*.rhn with :rheniumc [--smt-solver=none --no-abort-alloc -O2]
    -> asserts 26/26 byte-identical .o, .rhi, rhenium_smt.h, and librhenium_smt.a

STAGE 4 (full self-verification & LLVM -O2 translation validation):
  :rheniumc [-O2 --smt-solver=rhenium --no-abort-alloc --verify-translation]
    -> recompiles all 12 smt/*.rhn modules using the self-hosted solver + native TV
    -> :smt_stage4_self_verify_test asserts 26/26 byte-identical Stage-1 == Stage-4 artifacts
```

---

## Measured Differential Parity & Verification Evidence

Offline differential parity sweeps compare `librhenium_smt` (running in-process with `PATH=/usr/bin:/bin`) against Z3 5.5.0, Bitwuzla 0.11.1, and cvc5 1.5.0:

| Suite | Queries | Rhenium (SAT / UNSAT / UNK) | Disagreements | UNSAT Certs Checked | Rhenium Median / Total | Z3 5.5.0 Median / Total |
|---|---:|---|---:|---:|---:|---:|
| `QF_BV` | 500 | 274 / 226 / 0 (100.0%) | **0** | 226 / 226 | 1,823 µs / 1,226 ms | 6,146 µs / 3,908 ms |
| `QF_LIA` | 500 | 297 / 202 / 1 (99.8%) | **0** | 202 / 202 | 877 µs / 460 ms | 2,061 µs / 1,065 ms |
| `QF_NIA` | 300 | 190 / 102 / 8 (97.3%) | **0** | 102 / 102 | 870 µs / 496 ms | 2,559 µs / 1,006 ms |
| `QF_AUFBV` | 200 | 70 / 130 / 0 (100.0%) | **0** | 130 / 130 | 1,837 µs / 493 ms | 1,577 µs / 567 ms |
| `QF_AUFLIA` + `ForallRange` | 200 | 45 / 155 / 0 (100.0%) | **0** | 155 / 155 | 841 µs / 169 ms | 2,083 µs / 432 ms |
| **Total** | **1,700** | **876 / 815 / 9 (99.5%)** | **0** | **815 / 815** | **2.84 s** | **6.98 s (2.45× slower)** |

Additional verification gates passing cleanly:
- **Zero-external-solver suite (`PATH=/usr/bin:/bin make check -j4`):** 531/531 tests passing (including 26/26 Stage-1 == Stage-2 and 26/26 Stage-1 == Stage-4 bit-exact fixed points).
- **ASan / LSan / UBSan (`@mode/opt-asan`):** 108/108 tests passing across SMT, ProofKernel, TranslationValidator, Frontend, and Prover with zero findings.
- **AArch64 cross-compile + QEMU (`@mode/opt-aarch64`):** `smt_bootstrap_test` 8/8 passing; `translation_validator_test` 10/11 passing under `qemu-aarch64-static` (1 failure in `MissingExternalAliveTvReportsCleanDiagnostic`, where `posix_spawnp` returns `0` and child exit `127` after `execve` `ENOENT` under QEMU rather than returning `ENOENT` directly as on native Linux).

---

## Pure C ABI & Wire Protocol (`RSMT` v1 / `RSMR` v1)

Entry point exported from `smt/entry.rhn`:

```rhenium
export c u32 rhn_smt_solve(
    noalias const u8[] query,
    noalias u32[] work,
    noalias u8[] reply,
    u64 rlimit
)
```

- Caller (`RheniumSmtBackend`) owns `query`, `work`, and `reply`; zero global state in Rhenium.
- Return value is transport status (`0` = valid reply written, `1` = malformed query, `2` = reply buffer too small for header, `3` = unsupported version, `4` = invalid limits, `5` = internal error).
- `RSMT` v1 (64-byte header) carries explicit sorts (`Bool`, `Int`, `BitVec(1..128)`, `Array(idx, elem)`, `Uninterpreted`), declarations, topologically ordered DAG nodes, argument/literal pools, premises, and goal.
- `RSMR` v1 (64-byte header) carries verdict (`UNKNOWN`/`SAT`/`UNSAT`), reason code, `rlimit_used`, workspace high-water mark, required reply bytes, model slice, and proof slice (`RSPF` v1).

---

## Trusted Computing Base & Known Boundaries

An explicit, honest accounting of what is checked independently versus what currently remains inside the TCB:

- **Independently checked outside the solver:**
  - `SAT` counterexamples are validated directly against the original typed `SmtQuery` by `EvaluateSmtQueryModel` (canonical sorts/widths, exact array equality, checked `i128` shifts/ops, bounded quantifier budgets).
  - `ProofKernel` checks exact RUP unit-propagation chains, exact `__int128` rational Farkas LP/B&B/Disjunction refutations, `.rhcert` v3 unique `(fn, inst, kind, clause_index)` coverage, full `VerificationIR` hashing (including `fn.values` types/definitions), rejection of trivial initial-empty-clause RUP spoofs, and rejection of unconditionally reachable entry-block `assert false`.
- **Currently still inside the TCB (open hardening targets):**
  - `ProofKernel` verifies RUP/Farkas arithmetic consistency and `vc_hash` binding, **not** an independent reconstruction of initial CNF clauses, bit-blasting, AIG/Tseitin encoding, McCarthy array lowering, or LP base constraints from the original `SmtQuery`. Correctness of the solver's lowering is currently backed by Stage-0 verification of `smt/*.rhn` and 1,700-query differential testing against Z3/Bitwuzla/cvc5.
  - `Interval` and `ConstantEval` obligation witnesses check arithmetic over witness-supplied operand bounds rather than independently deriving operand provenance from IR instructions.
  - Stage 4 compiles all 12 `smt/*.rhn` modules with `--smt-solver=rhenium --no-abort-alloc -O2 --verify-translation` (12/12 pass default `rhenium-verify-cert` v3 across 9,939 obligations), **not** `--strict-kernel` or `--require-exact-formal-tv`. Under standalone `rhenium-verify-cert --strict`, 0/12 Stage-4 modules pass today because 5,308 / 9,939 obligations (53.4%) emit `DomainStep` witnesses rather than elementary witnesses (4,631 elementary, including 3 Farkas witnesses in `smt.sat_cdcl`).

---

## Capability-Tiered Bootstrap & C++ vs. Rhenium Ownership Strategy

Rhenium preserves a **pure from-scratch C++ bootstrap** (zero prebuilt binary blobs, zero trusting-trust loop) while writing high-leverage subsystems directly in verified Rhenium without duplicating complex implementations:

1. **Permanent Minimal Stage-0 Seed (C++17, zero external solver dependencies):** Frontend (Lexer, Parser, TypeChecker, VerificationIR lowering), Tier-1 Prover, compact `ProofKernel`, and LLVM codegen glue (`SmtBackendNone.cpp`, 20 LOC).
2. **Verified Rhenium Subsystems (single canonical implementation, compiled by Stage 0):**
   - Self-hosted Tier-2 SMT solver (`smt/*.rhn`) — single canonical in-process backend.
   - Documentation generator (`tools/rhenium-doc/`) — verified Rhenium core over a thin POSIX C11 I/O shell.
   - Planned future Rhenium migrations outside Stage 0: `rhenium-fmt`, `rhenium-c-import`, and symbolic encoding helpers for `TranslationValidator`.
3. **Single-Owner Rule:** Avoid parallel C++ and Rhenium implementations of the Parser, TypeChecker, or Tier-1 Prover unless Stage 0 is explicitly frozen as a static seed compiler.
