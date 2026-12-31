# Rhenium

Rhenium is a statically verified systems programming language with C-like syntax, exact-width integers and IEEE-754 floats, portable SIMD, constant-time `secret` types, and LLVM native code generation. Every slice index, sub-range, integer overflow, shift width, divisor, float-to-integer conversion, lexical lifetime, and user contract is proved at compile time with zero compiler-inserted runtime bounds checks.

> **Status (`v0.1.0`):** Pre-stable release focused on sequential and portable SIMD systems programming on Linux x86-64 and AArch64. Structured concurrency and GPU targets are planned post-`v0.1.0`.

- **Documentation:** [rhenium-lang.org](https://rhenium-lang.org) ([llms.txt](https://rhenium-lang.org/llms.txt))
- **Installation & Building:** [docs/building.md](docs/building.md) · [Releases](https://github.com/rhenium-lang/rhenium/releases)

## Parse a framed record and compare its tag

Untrusted wire bytes, portable 128-bit SIMD, and `secret` tag comparison—proved safe at compile time with zero loop invariants and zero inserted bounds checks (82 bytes on generic x86-64 `-O2` with LLVM 21, empty `nm -u`):

```rhenium
module demo.open_record;

pub enum OpenError: u8 {
    truncated = 1,
    bad_tag = 2,
}

must_use pub union Opened {
    const u8[] body;
    OpenError err;
}

/// Parse `[u16 length][body][16-byte tag]` and compare the tag against
/// `expected_tag`, which the caller has computed over the authenticated bytes.
pub Opened open_record(const u8[] msg, const secret u8[] expected_tag)
requires expected_tag.len == 16
{
    if (msg.len < 18) {
        return .err(.truncated);
    }
    const usize n = usize(load_be16(msg, 0));
    if (n > msg.len - 18) {
        return .err(.truncated);
    }
    const secret u8x16 want = vload_bytes(u8x16, expected_tag, 0);
    const secret mask16 diff = vload_bytes(u8x16, msg, 2 + n) != want;
    if (declassify(vany(diff))) {
        return .err(.bad_tag);
    }
    return .body(msg[2..2 + n]);
}
```

| One-line mutation | Compile-time rejection |
| --- | --- |
| Change `msg.len < 18` to `msg.len < 2` | ``error[proof]: cannot establish that `-` does not overflow`` (`msg.len = 2`) |
| Change `msg.len - 18` to `msg.len - 2` | `error[proof]: cannot establish that this sub-slice range is in bounds` (`n = 1, msg.len = 18`) |
| Remove `declassify(...)` | ``error[type]: cannot branch on `secret` condition in `if` `` |

## What is proved—and what remains trusted

**Proved before LLVM code generation:** slice and array bounds, integer overflow outside `wrapping { ... }`, shift widths, divisors, float-to-integer conversions, lexical lifetimes, linear `consume` handles, and user `requires`/`ensures`/`invariant`/`decreases` contracts. Raw pointers and C FFI are quarantined inside `unsafe { ... }`.

Compilation fails if any required obligation remains unproved; passing `--minimal-tcb` removes the prover from the trusted computing base by requiring elementary witnesses checked by Rhenium's isolated ~33.6k LOC checkers (`ProofKernel` ~25.6k LOC + `SmtProofChecker` ~8.0k LOC), which are independent of LLVM, the parser, and proof search.

**Trusted or outside scope:** the frontend parser, type/alias/`secret` checker, `VerificationIR` lowering, `ProofKernel` and `SmtProofChecker` themselves; functional behavior omitted from your contracts; foreign C callers upholding exported `requires`/`noalias` contracts; LLVM machine code generation (after optional `--verify-translation`); and CPU microarchitectural side channels beyond source/IR `secret` discipline. See [Proof Kernel & TCB Boundaries](docs/site/concepts/02-proof-kernel-and-tcb.md).

## Quick start

Building requires only GNU Make, a C++17/C11 compiler, and LLVM 19–22 headers/`libLLVM`—**no external SMT solver and no Python** for `make`, `make check`, and `make docs` (GoogleTest is needed only for `make check`; `libclang` is optional for `rhenium-c-import`).

```bash
make -j"$(nproc)"
./build/bin/rheniumc --check examples/base64_codec.rhn
./build/bin/rheniumc -O2 examples/base64_codec.rhn -o /tmp/rhenium-base64 && /tmp/rhenium-base64
./build/bin/rheniumc --check --minimal-tcb --emit-certificate=/tmp/gcd.rhcert examples/gcd.rhn
./build/bin/rhenium-verify-cert --minimal-tcb /tmp/gcd.rhcert
./build/bin/rhenium-fmt --in-place examples/gcd.rhn
```

## No Rhenium runtime library

Rhenium has no garbage collector, unwinder, scheduler, or language support library to link. `open_record` above compiles to a native object with zero undefined symbols on both x86-64 and AArch64 Linux.

External symbols appear only when you use features that require them: runtime-sized arrays (`T[n]`) call `calloc` and `free` (plus `abort` unless you write an `else` handler; `--no-abort-alloc` makes handlers mandatory), predeclared `print`/`write_*` call POSIX `write`, `cpu_has` uses `getauxval` on Linux AArch64, optional `std.io`/`std.os` call the small C11 shim `runtime/rhenium_os.c`, and LLVM may emit standard memory, `libm`, or compiler-rt helpers (`memcpy`, `floor`, `__addtf3`). Executables linked via `rheniumc -o` link normal platform CRT, `libc`, and `libm`; emit `.o` files with `--emit-obj` for freestanding linking. See the [object-symbol table](docs/site/concepts/04-portable-assembly-model.md).

## Libraries, SMT solver, and benchmarks

- **Verified libraries & codecs:** `std.core.*` / `std.{io,os}` (`std/`), experimental RFC 8259 JSON (`libs/json/`, powering `rhenium-lsp` and `rhenium-doc`), RFC 8439 ChaCha20-Poly1305 cryptographic showcase (`examples/chacha20_poly1305.rhn`), and SIMD `zlib` + `png` libraries at [github.com/rhenium-lang/libs](https://github.com/rhenium-lang/libs).
- **Paired C-parity benchmarks:** Clean-room paired kernels against Clang `-O2` (same `libLLVM`) and bitstream-compatible scalar `zlib 1.2.11` live at [github.com/rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks).
- **Built-in SMT solver (`src/smt/`):** Written in verified Rhenium so no external solver binary is needed, cross-checked differentially against Z3, Bitwuzla, and cvc5. Across 1,700 differential queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange`), it decided 1,690 (876 `SAT`, 814 `UNSAT` all independently checked by `SmtProofChecker`), returned fail-closed `unknown` on 10, and had **0 disagreements** with Z3, Bitwuzla, and cvc5.

## Building and bootstrap

Rhenium builds from source with no prebuilt binary blobs and no network access. A solver-free C++17 seed compiler proves and compiles the built-in SMT solver (`src/smt/*.rhn`), and the finished toolchain rebuilds and self-verifies it to byte-identical artifacts (`make verify-fixed-point`, `make verify-certs`). Only the built-in SMT solver, standard library, JSON library, and documentation generator are written in Rhenium; the compiler frontend, prover, and proof checkers are C++17.

See [docs/building.md](docs/building.md) for prerequisites, `STATIC_LLVM=0` vs. `STATIC_LLVM=1`, and bootstrap reproduction.

## Documentation and license

- [Documentation site](https://rhenium-lang.org) · [Language reference](docs/language.md) · [Grammar](spec/grammar.md) · [Rhenium Builtin Catalog (`spec/builtins.def`, 140 entries)](spec/builtins.def)
- [Building & bootstrap](docs/building.md) · [Proofs](docs/proofs.md) · [SMT architecture](docs/smt-solver.md) · [C/C++ exports](docs/foreign-exports.md) · [C API import](docs/c-interop.md) · [LSP](docs/lsp.md)

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT) at your option. See [GOVERNANCE.md](GOVERNANCE.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
