# Rhenium

Rhenium is a systems language for the parts of a C or C++ project that cannot afford a memory bug: parsers, codecs, and cryptographic kernels. The compiler proves that every slice and array index is in bounds, no integer overflows outside `wrapping { ... }`, and every contract you write holds. If it cannot prove a safety condition, compilation stops—showing a concrete counterexample when available. What compiles is an ordinary native library with zero compiler-inserted bounds checks and no Rhenium runtime library—and you can export its proofs for offline verification.

> **Status (`v0.1.0`):** Pre-stable release focused on sequential and portable SIMD systems programming on Linux x86-64 and AArch64. Structured concurrency and GPU targets are planned post-`v0.1.0`.

- **Website & Docs:** [rhenium-lang.org](https://rhenium-lang.org) · [Documentation](https://rhenium-lang.org/docs/) · [llms.txt](https://rhenium-lang.org/llms.txt)
- **Installation & Building:** [docs/building.md](docs/building.md) · [Releases](https://github.com/rhenium-lang/rhenium/releases)

## Parse a framed record and compare its tag

This function takes untrusted wire bytes, validates the length prefix, and compares a 16-byte tag without branching on individual secret bytes. The two `if` checks on `msg.len` are the only length guards in the program; the compiler proves they are sufficient:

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

Compiled with `rheniumc -O2 --emit-obj`, `open_record` emits 82 bytes of x86-64 machine code with zero undefined symbols (`nm -u` is empty).

Break any of these checks and compilation stops:

| One-line mutation | Compile-time rejection |
| --- | --- |
| Change `msg.len < 18` to `msg.len < 2` | ``error[proof]: cannot establish that `-` does not overflow`` (`msg.len = 2`) |
| Change `msg.len - 18` to `msg.len - 2` | `vload_bytes(u8x16, msg, 2 + n)`: `error[proof]: cannot establish that this sub-slice range is in bounds` (`n = 1, msg.len = 18`) |
| Remove `declassify(...)` | ``error[type]: cannot branch on `secret` condition in `if` `` |

## What is proved—and what remains trusted

**Proved at compile time:** all slice and array indexing is in bounds; integers do not overflow outside `wrapping { ... }`; shift widths, divisors, and float-to-integer conversions are valid; references do not outlive their data; linear `consume` handles are consumed cleanly; and user `requires`/`ensures`/`invariant`/`decreases` contracts hold. Raw pointers and foreign C calls are allowed only inside `unsafe { ... }`.

If any required obligation remains unproved, compilation fails. With `--minimal-tcb`, you do not have to trust the prover either: every proof must be re-checked by Rhenium's isolated checkers (`ProofKernel.cpp` ~25.9k LOC + `SmtProofChecker.cpp` ~8.0k LOC; ~33.9k LOC combined), which are independent of LLVM, the parser, and proof search.

**Still trusted:** the parser, the type/alias/`secret` checker, `VerificationIR` lowering, the proof checkers themselves (`~33.9k LOC` C++17), and LLVM (`--verify-translation` adds structural-safety and loop-free SMT refinement checks on LLVM's optimizer).

**Not covered:** behavior omitted from your contracts, foreign C callers that violate exported `requires`/`noalias` contracts (which is UB across `export c`), and CPU microarchitectural timing channels beyond source/IR `secret` discipline. See [Proof Kernel & TCB Boundaries](docs/site/concepts/02-proof-kernel-and-tcb.md).

## Quick start

Build the compiler, verify the included Base64 codec, and run it.

**Prerequisites:** Linux, GNU Make, a C++17/C11 compiler, and LLVM 19–22 development files—no external SMT solver and no Python are required for `make`, `make check`, or `make docs` (GoogleTest is needed only for `make check`; `libclang` is optional for `rhenium-c-import`).

```bash
make -j"$(nproc)"
./build/bin/rheniumc --check examples/base64_codec.rhn
./build/bin/rheniumc -O2 examples/base64_codec.rhn -o /tmp/rhenium-base64 && /tmp/rhenium-base64
```

Export an offline proof certificate, check it with the standalone verifier, or format code:

```bash
./build/bin/rheniumc --check --minimal-tcb --emit-certificate=/tmp/gcd.rhcert examples/gcd.rhn
./build/bin/rhenium-verify-cert --minimal-tcb /tmp/gcd.rhcert
./build/bin/rhenium-fmt --in-place examples/gcd.rhn
```

## No Rhenium runtime library

Rhenium has no garbage collector, unwinder, scheduler, or language support library to link. `open_record` above compiles to an object file with zero undefined symbols on both x86-64 and AArch64 Linux.

Platform symbols appear only when you opt into features that need them: runtime-sized arrays (`T[n]`) call `calloc` and `free` (plus `abort` unless you write an `else` handler; `--no-abort-alloc` makes handlers mandatory), predeclared `print`/`write_*` call POSIX `write`, `cpu_has` uses `getauxval` on Linux AArch64, optional `std.io`/`std.os` call `runtime/rhenium_os.c`, and LLVM may emit standard helpers (`memcpy`, `floor`, `__addtf3`). Executables built with `rheniumc -o` link normal platform CRT, `libc`, and `libm`; use `--emit-obj` for freestanding objects. See the [object-symbol table](docs/site/concepts/04-portable-assembly-model.md).

## Libraries, solver, and benchmarks

- **Verified libraries & codecs:** `std.core.*` / `std.{io,os}` (`std/`), experimental RFC 8259 JSON (`libs/json/`, powering `rhenium-lsp` and `rhenium-doc`), an RFC 8439 ChaCha20-Poly1305 example (`examples/chacha20_poly1305.rhn`), and SIMD `zlib` + `png` libraries at [github.com/rhenium-lang/libs](https://github.com/rhenium-lang/libs).
- **Benchmarks:** Matched Rhenium and Clang `-O2` kernels (same `libLLVM`), refinement-type microbenchmarks, and a bitstream-compatible scalar `zlib` port (compared against `zlib 1.3.1.2-audit`), including wins, losses, and reproduction scripts: [github.com/rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks).
- **Built-in solver (`src/smt/`):** Written in Rhenium (memory- and bounds-verified) so there is no external solver to install. Across 1,700 differential queries (`QF_BV`, `QF_LIA`, `QF_NIA`, `QF_AUFBV`, `QF_AUFLIA` + `ForallRange`), it never disagreed with Z3, Bitwuzla, or cvc5 (1,690 decided, 10 fail-closed `unknown`).

## Building and bootstrap

Rhenium builds from source with no prebuilt binary blobs and no network access. A solver-free C++17 seed compiler proves and builds the built-in SMT solver (`src/smt/*.rhn`), and the finished toolchain rebuilds it and confirms byte-for-byte identical artifacts (`make verify-fixed-point`, `make verify-certs`). The built-in solver, standard library, JSON library, and documentation generator are written in Rhenium; the compiler frontend, prover, and proof checkers are C++17.

See [docs/building.md](docs/building.md) for prerequisites, `STATIC_LLVM=0` vs. `STATIC_LLVM=1`, and bootstrap reproduction.

## Documentation and license

- [Website](https://rhenium-lang.org) · [Documentation](https://rhenium-lang.org/docs/) · [Language reference](docs/language.md) · [Grammar](spec/grammar.md) · [Rhenium Builtin Catalog (`spec/builtins.def`, 140 entries)](spec/builtins.def)
- [Building & bootstrap](docs/building.md) · [Proofs](docs/proofs.md) · [SMT architecture](docs/smt-solver.md) · [C/C++ exports](docs/foreign-exports.md) · [C API import](docs/c-interop.md) · [LSP](docs/lsp.md)

Dual-licensed under [Apache-2.0](LICENSE-APACHE) or [MIT](LICENSE-MIT) at your option. See [GOVERNANCE.md](GOVERNANCE.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
