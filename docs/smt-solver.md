# Rhenium Self-Hosted SMT Solver Architecture

## Goals & Non-Negotiable Invariants

Rhenium ships a **zero-external-solver-dependency**, in-process SMT solver written in **pure verified Rhenium** (`smt/*.rhn`), powering both Tier-2 source verification (`VerificationProver`) and native 1..128-bit `QF_BV` + `QF_AUFBV` LLVM `-O2` optimization validation (`TranslationValidator`). The legacy C++ simplex backend has been retired; production `rheniumc` links `librhenium_smt.a` directly and requires zero external SMT binaries on `PATH`.

Five invariants govern the solver architecture:

1. **Non-circular Stage-0 verification**: All 12 modules under `smt/*.rhn` verify and compile under `rheniumc_stage0` with `--smt-solver=none --no-abort-alloc -O2` (Tier-1 SSA abstract interpretation only; Stage 0 links only `SmtBackendNone.cpp`, zero solver code, and ignores `RHENIUM_SMT_SOLVER`).
2. **Zero `unsafe` & deterministic resource bounds**: Solver modules contain zero `unsafe` blocks, zero raw pointers, zero foreign calls, and zero aborting allocations. Every loop operates over bounded caller-owned arenas with explicit `rlimit` fuel accounting (`decreases fuel`).
3. **Query-bound proof-carrying `UNSAT` witnesses**: Every `UNSAT` verdict carries a serialized `RSPF` v1 refutation witness (RUP clause derivation or Farkas LP/B&B/Disjunction tree, with UF/Array lowering origins when applicable) independently checked against the original typed `SmtQuery` by `SmtProofChecker` inside the isolated `rhenium_proof_kernel` target.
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
    -> smt/*.rhn  (12 modules: .o, .rhi, .rhcert v4 + rhenium_smt.h)
    -> ar rcsD -> librhenium_smt.a (:librhenium_smt via cc_import)

STAGE 2 (final zero-dependency compiler & fixed-point check):
  :librhenium_smt + :rhenium_smt_backend
    -> :rhenium_frontend -> :rheniumc, :rhenium_lsp, :rhenium_translation_validator
  :smt_fixed_point_test recompiles smt/*.rhn with :rheniumc [--smt-solver=none --no-abort-alloc -O2]
    -> asserts 26/26 byte-identical .o, .rhi, rhenium_smt.h, and librhenium_smt.a

STAGE 4 (full strict-kernel self-verification & LLVM -O2 translation validation):
  :rheniumc [-O2 --smt-solver=rhenium --no-abort-alloc --strict-kernel --verify-translation]
    -> recompiles all 12 smt/*.rhn modules with strict module-bound ProofKernel checking + native TV
    -> :smt_stage4_self_verify_test asserts 26/26 byte-identical Stage-1 == Stage-4 artifacts
    -> :smt_stage4_cert_default_test & :smt_stage4_cert_strict_test verify 12/12 Stage-4 .rhcert v4 files
```

---

## Measured Differential Parity & Verification Evidence

Offline differential parity sweeps compare `librhenium_smt` (running in-process with `PATH=/usr/bin:/bin`, with every `UNSAT` proof checked against the original `SmtQuery` by `SmtProofChecker` and every `SAT` model evaluated by `EvaluateSmtQueryModel`) against Z3 5.5.0, Bitwuzla 0.11.1, and cvc5 1.5.0:

| Suite | Queries | Rhenium (SAT / UNSAT / UNK) | Disagreements | UNSAT Proofs Checked | Rhenium Median / Total | Z3 5.5.0 Median / Total |
|---|---:|---|---:|---:|---:|---:|
| `QF_BV` | 500 | 274 / 226 / 0 (100.0%) | **0** | 226 / 226 | 1,825 µs / 1,382 ms | 4,748 µs / 3,874 ms |
| `QF_LIA` | 500 | 297 / 202 / 1 (99.8%) | **0** | 202 / 202 | 852 µs / 444 ms | 2,249 µs / 1,166 ms |
| `QF_NIA` | 300 | 190 / 101 / 9 (97.0%) | **0** | 101 / 101 | 819 µs / 524 ms | 2,700 µs / 1,100 ms |
| `QF_AUFBV` | 200 | 70 / 130 / 0 (100.0%) | **0** | 130 / 130 | 2,205 µs / 578 ms | 1,721 µs / 689 ms |
| `QF_AUFLIA` + `ForallRange` | 200 | 45 / 155 / 0 (100.0%) | **0** | 155 / 155 | 915 µs / 184 ms | 2,137 µs / 439 ms |
| **Total** | **1,700** | **876 / 814 / 10 (99.4%)** | **0** | **814 / 814** | **3.11 s** | **7.27 s (2.34× slower)** |

Undecided (`unknown`) counts (1 in `QF_LIA`, 9 in `QF_NIA`) are strictly fail-closed completeness limits rather than soundness disagreements (`0 / 1,700` disagreements).

Additional verification gates passing cleanly on the final tree:
- **Zero-external-solver suite (`PATH=/usr/bin:/bin make check -j4`):** **543/543** tests passing (`0` failures, `0` skips), including 26/26 Stage-1 == Stage-2 and 26/26 Stage-1 == Stage-4 bit-exact fixed points plus 12/12 Stage-4 default and `--strict` certificate tests.
- **Standalone 36-certificate check (`rhenium-verify-cert`):**
  - Stage 1 (`--smt-solver=none`): **12/12** default, **0/12** `--strict` (`10,165` obligations: `4,554` elementary, `5,611` `DomainStep` rejected under `--strict`).
  - Stage 2 (`--smt-solver=none`): **12/12** default, **0/12** `--strict` (`10,165` obligations: `4,554` elementary, `5,611` `DomainStep` rejected under `--strict`).
  - Stage 4 (`--smt-solver=rhenium --strict-kernel --verify-translation`): **12/12** default, **12/12** `--strict` (`10,165/10,165` elementary: `4,554` interval + `5,611` Farkas, `0` `DomainStep`).
- **Bit-exact `.rhcert` determinism:** Verified 3/3 bit-identical across fresh invocations of `@mode/opt` `rheniumc` on `smt.sat_cdcl` (`796,243` bytes, `.rhcert`/`.o`/`.rhi` SHA-256 identical) and across thread counts (`-j1 == -j4` in `ProofKernel_test`).
- **Real-world corpus (`-O2 --no-abort-alloc --verify-translation`, `PATH=/usr/bin:/bin`):** `rhenium-doc` (all 6 modules + C11 binary), `chacha20_poly1305.rhn`, and all 5 PNG/Zlib modules (`zlib.checksum`, `zlib.inflate`, `zlib.deflate`, `png.filters`, `png.codec`) build and verify cleanly.
- **ASan / LSan / UBSan (`@mode/opt-asan`):** **118/118** tests passing across `smt_bootstrap_test`, `smt_solver_test`, `proof_kernel_test`, `proof_cache_test`, `translation_validator_test`, `frontend_test`, and `verification_prover_test` with zero findings.
- **AArch64 cross-compile + QEMU (`@mode/opt-aarch64`):** `smt_bootstrap_test` **14/14** passing and `translation_validator_test` **11/11** passing under `qemu-aarch64-static` with zero skips (using native AArch64 LLVM headers).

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

An explicit accounting of what is independently verified outside the solver and prover versus what remains inside the TCB:

- **Independently checked outside the solver & prover (`rhenium_proof_kernel`):**
  - **Query-bound SMT proof checking (`SmtProofChecker`)**: Independently validates typed wire DAG sorts/widths, reconstructs bit-blasting, Tseitin gates, LP base constraints, disjunctions, division/remainder axioms, McCarthy array read-over-write lemmas, finite-domain extensionality, `ForallRange` unrollings, and acyclic UF/Array origins directly against the original `SmtQuery`, then replays RUP unit propagation or exact `__int128` Farkas refutations.
  - **Independent `SAT` model checking**: `EvaluateSmtQueryModel` evaluates every accepted `SAT` model directly against the original typed `SmtQuery` (canonical sorts/widths, exact array equality, checked `i128` arithmetic, scoped bounded quantifiers).
  - **Module-bound IR provenance checking (`ProofKernel`)**: During compilation (`--strict-kernel`), `ProofKernel` independently replays a verified abstract interpreter over `VerificationIR`, validates every `Interval`, `FarkasTree`, `RupProof`, `FloatOutwardInterval`, `EnumExhaustive`, and `ConstantEval` obligation against IR-derived operand bounds, path assumptions, SSA-versioned mutable places, and unique `(fn, inst, kind, clause_index)` coverage, and rejects non-elementary `DomainStep` witnesses.
  - **Standalone certificate checking (`rhenium-verify-cert`)**: Replays serialized `.rhcert` v4 witness arithmetic, unique coverage, `ir_hash` binding, and strict rejection of `DomainStep`/`ConstantEval`/0-obligation certificates without access to the `VerificationIR`. Full IR-to-witness provenance requires module-bound verification (`--strict-kernel`); standalone `rhenium-verify-cert` attests witness integrity and replay rather than re-deriving IR semantics.
- **Remaining TCB boundaries:**
  - Frontend parsing, type/alias/`secret` checking, `VerificationIR` lowering, `ProofKernel` / `SmtProofChecker` themselves, and LLVM machine code generation (after `-O2` translation validation) remain inside the TCB.
  - Stage 4 compiles all 12 `smt/*.rhn` modules with `--smt-solver=rhenium --no-abort-alloc --strict-kernel --verify-translation` (passing module-bound strict verification and 12/12 standalone `--strict` replay across all `10,165` obligations, with zero `DomainStep`). Loop-bearing LLVM functions in `--verify-translation` fall back to bounded differential + structural/ABI checking unless `--require-formal-tv` is passed.
  - Independent static re-audit closure confirmed **0 open P0** and **0 open P1** defects across the SMT backend, `SmtProofChecker`, `SmtWire`, `ProofKernel`, `VerificationProver`, and `TranslationValidator`.

---

## Capability-Tiered Bootstrap & C++ vs. Rhenium Ownership Strategy

Rhenium preserves a **pure from-scratch C++ bootstrap** (zero prebuilt binary blobs, zero trusting-trust loop) while writing high-leverage subsystems directly in verified Rhenium without duplicating complex implementations:

1. **Permanent Minimal Stage-0 Seed (C++17, zero external solver dependencies):** Frontend (Lexer, Parser, TypeChecker, VerificationIR lowering), Tier-1 Prover, compact `ProofKernel`, and LLVM codegen glue (`SmtBackendNone.cpp`, 20 LOC).
2. **Verified Rhenium Subsystems (single canonical implementation, compiled by Stage 0):**
   - Self-hosted Tier-2 SMT solver (`smt/*.rhn`) — single canonical in-process backend.
   - Documentation generator (`tools/rhenium-doc/`) — verified Rhenium core over a thin POSIX C11 I/O shell.
   - Planned future Rhenium migrations outside Stage 0: `rhenium-fmt`, `rhenium-c-import`, and symbolic encoding helpers for `TranslationValidator`.
3. **Single-Owner Rule:** Avoid parallel C++ and Rhenium implementations of the Parser, TypeChecker, or Tier-1 Prover unless Stage 0 is explicitly frozen as a static seed compiler.
