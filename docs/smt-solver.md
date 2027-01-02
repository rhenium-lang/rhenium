# Rhenium Built-In SMT Solver Architecture

## Goals & Non-Negotiable Invariants

Rhenium ships a **zero-external-solver-dependency**, in-process SMT solver written in **pure verified Rhenium** (`src/smt/*.rhn`), powering both Tier-2 source verification (`VerificationProver`) and native 1..128-bit `QF_BV` + `QF_AUFBV` LLVM `-O2` optimization validation (`TranslationValidator`). Production `rheniumc` links `librhenium_smt.a` directly and requires no external SMT binaries on `PATH`.

Five invariants govern the solver architecture:

1. **Non-circular seed verification**: All 12 modules under `src/smt/*.rhn` verify and compile under `rheniumc_stage0` with `--smt-solver=none --no-abort-alloc -O2` (Tier-1 SSA abstract interpretation only; the seed compiler links only `SmtBackendNone.cpp`, zero solver code, and ignores `RHENIUM_SMT_SOLVER`).
2. **Zero `unsafe` & deterministic resource bounds**: Solver modules contain zero `unsafe` blocks, zero raw pointers, zero foreign calls, and zero aborting allocations. Every loop operates over bounded caller-owned arenas with explicit `rlimit` fuel accounting (`decreases fuel`).
3. **Query-bound proof-carrying `UNSAT` witnesses**: Every `UNSAT` verdict carries a serialized `RSPF` v1 refutation witness (RUP clause derivation or Farkas LP/B&B/Disjunction tree, with UF/Array lowering origins when applicable) independently checked against the original typed `SmtQuery` by `SmtProofChecker` inside `rheniumc`.
4. **Independent `SAT` model checking**: Every `SAT` verdict is decoded from `RSMR` v1 and independently evaluated against the original typed `SmtQuery` by `EvaluateSmtQueryModel` (enforcing declared bit-widths, exact canonical array equality, checked `i128` arithmetic, and scoped bounded quantifiers).
5. **Fail closed**: Resource exhaustion, workspace overflow, unsupported theories/semantics, incomplete quantifier instantiation, or any failed model/proof check returns `Unknown`.

---

## Implemented Theories (`src/smt/`)

| Module(s) | Theory / Engine | Role in Rhenium |
| --- | --- | --- |
| `status.rhn`, `wire.rhn` | `RSMT` v1 / `RSMR` v1 / `RSPF` v1 binary protocol + full opcode-level `validate_typed_dag` | Zero-copy C ABI boundary (`rhn_smt_solve`) rejecting ill-typed sorts/widths before solving |
| `sat_cdcl.rhn`, `bool_solver.rhn` | CDCL SAT (2WL + blocking literals, 1-UIP + minimization, EVSIDS, phase saving, Luby/LBD restarts, online RUP logging) | Core Boolean search engine and bit-blasting backend |
| `bv_aig.rhn`, `bv_solver.rhn` | Exact 1..128-bit `QF_BV` (word-level rewrites, known-bits propagation, hash-consed AIG + Tseitin lowering, add/sub/mul/udiv/urem/sdiv/srem/shifts/overflow/bit-ops) | Bitwise Rhenium obligations + LLVM `-O2` scalar refinement |
| `bigint.rhn`, `lia_simplex.rhn`, `lia_eval.rhn`, `lia_solver.rhn` | Arbitrary-precision `BigInt`/`BigRat`, Dutertre–de Moura Dual Simplex, Bland anti-cycling, integer B&B, Farkas certificates, restricted `QF_NIA` (Euclidean/truncating `div`/`mod`, interval-McCormick envelopes, bounded BV bridge) | Slice bounds, contracts, loop invariants, allocation sizes, alignment/stride arithmetic |
| `uf_array.rhn`, `entry.rhn` | `QF_UF`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange` (structural CSE + O(N) DAG memoization, Ackermannization, McCarthy `select`/`store` read-over-write, finite-domain extensionality, nested 8-deep substitution stack) | Pure `spec` functions, `forall` invariants, LLVM symbolic memory/GEP/`memcpy` refinement |

---

## Four-Phase Verified Bootstrap

```text
PHASE 1 (Seed compiler — solver-free C++17):
  ProofKernel + Source + SmtCommon + SmtBackendNone
    -> rheniumc_stage0

PHASE 2 (Initial solver build — proved & compiled by rheniumc_stage0):
  rheniumc_stage0 [-O2 --smt-solver=none --no-abort-alloc --allow-prover-steps --emit-certificate=...]
    -> src/smt/*.rhn  (12 modules: .o, .rhi, .rhcert + rhenium_smt.h)
    -> ar rcsD -> librhenium_smt.a

PHASE 3 (Full toolchain & fixed-point parity — `make`, `make verify-fixed-point`):
  librhenium_smt.a + SmtBackendRhenium
    -> rheniumc, rhenium-fmt, rhenium-lsp, rhenium-verify-cert, rhenium-doc
  Recompiles src/smt/*.rhn with rheniumc [--smt-solver=none --no-abort-alloc --allow-prover-steps --emit-certificate=... -O2]
    -> asserts 26/26 byte-identical .o, .rhi, rhenium_smt.h, and librhenium_smt.a

PHASE 4 (Kernel-only self-verification & translation validation — `make verify-certs`):
  rheniumc [-O2 --smt-solver=rhenium --no-abort-alloc --emit-certificate=... --verify-translation]
    -> recompiles all 12 src/smt/*.rhn modules with default kernel-only ProofKernel checking + native TV
    -> asserts 26/26 byte-identical parity against the initial solver build
    -> replays all 23/23 .rhcert files (12 SMT + 8 std + 3 json) via `rhenium-verify-cert`
```

---

## Measured Differential Parity & Verification Evidence

Offline differential parity sweeps compare `librhenium_smt` (running in-process with `PATH=/usr/bin:/bin`, with every `UNSAT` proof checked against the original `SmtQuery` by `SmtProofChecker` and every `SAT` model evaluated by `EvaluateSmtQueryModel`) against Z3 5.5.0, Bitwuzla 0.11.1, and cvc5 1.5.0:

| Suite | Queries | Rhenium (SAT / UNSAT / UNK) | Disagreements | UNSAT Proofs Checked |
| --- | ---: | --- | ---: | ---: |
| `QF_BV` | 500 | 274 / 226 / 0 (100.0%) | **0** | 226 / 226 |
| `QF_LIA` | 500 | 297 / 202 / 1 (99.8%) | **0** | 202 / 202 |
| `QF_NIA` | 300 | 190 / 101 / 9 (97.0%) | **0** | 101 / 101 |
| `QF_AUFBV` | 200 | 70 / 130 / 0 (100.0%) | **0** | 130 / 130 |
| `QF_AUFLIA` + `ForallRange` | 200 | 45 / 155 / 0 (100.0%) | **0** | 155 / 155 |
| **Total** | **1,700** | **876 / 814 / 10 (99.4%)** | **0** | **814 / 814** |

Undecided (`unknown`) counts (1 in `QF_LIA`, 9 in `QF_NIA`) are strictly fail-closed completeness limits rather than soundness disagreements (`0 / 1,700` disagreements).

Additional verification gates:
- **Zero-external-solver test suite (`PATH=/usr/bin:/bin make check -j4`):** Full C++17 unit/integration tests, 26/26 fixed-point parity, 26/26 self-verification parity, and 23/23 standalone kernel-only `.rhcert` certificate checks.
- **Standalone certificate breakdown across the 12 SMT modules (`10,505` obligations):**
  - Seed & fixed-point builds (`--smt-solver=none --allow-prover-steps`): **0/12** default kernel-only replay, **12/12** with `--allow-prover-steps` (`4,631` interval + `5,874` `DomainStep`).
  - Final self-verification build (`--smt-solver=rhenium --emit-certificate=... --verify-translation`): **12/12** default kernel-only replay (`4,631` interval + `5,874` Farkas, `0` `DomainStep`).
- **Bit-exact `.rhcert` determinism:** Bit-identical across fresh invocations and across worker thread counts (`-j1 == -j4` in `ProofKernel_test`).
- **Real-world corpus (`-O2 --no-abort-alloc --verify-translation`, `PATH=/usr/bin:/bin`):** `rhenium-doc` (8 modules), `std.*` (8 modules), `libs/json/*` (3 modules), and `examples/chacha20_poly1305.rhn` build and verify cleanly.
- **Sanitizers & AArch64 parity:** Passes under `make SANITIZE=1 check-gtest` (ASan/UBSan) and on Linux AArch64.

---

## Pure C ABI & Wire Protocol (`RSMT` v1 / `RSMR` v1)

Entry point exported from `src/smt/entry.rhn`:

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

- **Independently checked outside the solver & prover:**
  - **Query-bound SMT proof checking (`SmtProofChecker`)**: Independently validates typed wire DAG sorts/widths, reconstructs bit-blasting, Tseitin gates, LP base constraints, disjunctions, division/remainder axioms, McCarthy array read-over-write lemmas, finite-domain extensionality, `ForallRange` unrollings, and acyclic UF/Array origins directly against the original `SmtQuery`, then replays RUP unit propagation or exact bounded multi-limb (`CheckBigInt`) Farkas refutations.
  - **Independent `SAT` model checking**: `EvaluateSmtQueryModel` evaluates every accepted `SAT` model directly against the original typed `SmtQuery` (canonical sorts/widths, exact array equality, checked `i128` arithmetic, scoped bounded quantifiers).
  - **Module-bound IR provenance checking (`ProofKernel`)**: During compilation with `--emit-certificate`, `ProofKernel` independently replays a dedicated minimal abstract interpreter over `VerificationIR`, validates every `Interval`, `FarkasTree`, `RupProof`, `FloatInterval`, `EnumMembership`, and `ConstantEval` obligation against IR-derived operand bounds, path assumptions, SSA-versioned mutable places, and unique `(fn, inst, kind, clause_index)` coverage, and rejects non-elementary `DomainStep` witnesses.
  - **Standalone certificate checking (`rhenium-verify-cert`)**: Replays serialized `.rhcert` witness arithmetic, unique coverage, `ir_hash` binding, and strict rejection of `DomainStep`/`ConstantEval`/0-obligation certificates by default without access to `VerificationIR`. Full IR-to-witness provenance requires module-bound verification (automatic with `--emit-certificate`); standalone `rhenium-verify-cert` attests serialized witness integrity and replay rather than re-deriving IR semantics.
- **Remaining TCB boundaries:**
  - Frontend parsing, type/alias/`secret` checking, `VerificationIR` lowering, `ProofKernel` / `SmtProofChecker` themselves, and LLVM machine code generation (after optional `-O2` translation validation) remain inside the TCB.
  - Loop-bearing LLVM functions in `--verify-translation` fall back to bounded differential + structural/ABI checking (`--require-formal-tv` forbids structural-only fallback; `--require-exact-formal-tv` forbids differential fallback as well).

---

## Capability-Tiered Bootstrap & C++ vs. Rhenium Ownership Strategy

Rhenium preserves a **pure from-scratch C++ bootstrap** (zero prebuilt binary blobs, zero trusting-trust loop) while writing high-leverage subsystems directly in verified Rhenium without duplicating complex implementations:

1. **Permanent Minimal Seed Compiler (C++17, zero external solver dependencies):** Frontend (Lexer, Parser, TypeChecker, VerificationIR lowering), Tier-1 Prover, isolated `ProofKernel` / `SmtProofChecker`, and LLVM codegen glue (`SmtBackendNone.cpp`, 20 LOC).
2. **Verified Rhenium Subsystems (canonical implementation, compiled by the seed compiler):**
   - Built-in Tier-2 SMT solver (`src/smt/*.rhn`) — in-process verification backend.
   - Documentation generator (`tools/rhenium-doc/`) — verified Rhenium core over `std.*`, `json.string`, and the opt-in C11 OS shim.
   - Planned future Rhenium migrations outside the seed compiler: `rhenium-fmt`, `rhenium-c-import`, and symbolic encoding helpers for `TranslationValidator`.
3. **Single-Owner Rule:** Avoid parallel C++ and Rhenium implementations of the Parser, TypeChecker, or Tier-1 Prover unless the seed compiler is explicitly frozen.
