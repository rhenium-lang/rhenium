# Rhenium

Rhenium is a proof-gated systems language with C-familiar declarations,
exact-width integers and IEEE floating-point values, explicit memory views,
and ahead-of-time LLVM code generation. A source file reaches LLVM only after
parsing, type checking, and safety proof complete without errors.

```text
.rhn source -> lexer/parser -> typed AST -> VerificationIR -> verifier/prover
                                                             -> LLVM IR
                                                             -> executable/library
```

The compiler has one frontend and one backend. The formatter and language
server consume the same lexer, AST, parser, semantic model, prover, and
diagnostic types as the command-line compiler.

## Quick start

Build the tools:

```bash
make
  rhenium_fmt \
  rhenium_lsp
```

Compile and run the Base64 example:

```bash
rheniumc \
  ./examples/base64_codec.rhn \
  -o /tmp/rhenium-base64
/tmp/rhenium-base64
```

Check a program without emitting code:

```bash
rheniumc --check ./program.rhn
```

Print verified LLVM IR:

```bash
rheniumc --emit-ir ./program.rhn
```

Build the C/C++ export example as a static library and generated header:

```bash
rheniumc \
  --static-library --emit-header=/tmp/foreign_exports.h \
  -o /tmp/libforeign_exports.a \
  ./examples/foreign_exports.rhn
```

Format a file and run the complete test suite:

```bash
rhenium-fmt --in-place ./program.rhn
make test
```

## Language at a glance

```rhenium
module examples.first;

u8 first(noalias const u8[] input)
requires input.len > 0
{
    return input[0];
}

i32 main() {
    const u8[3] bytes = b"abc";
    print(bytes);
    return i32(first(bytes));
}
```

Important rules:

- `uN` and `iN` preserve their exact declared width; values are never promoted
  implicitly.
- An unsuffixed integer literal is an exact ideal constant and acquires a type
  only from a unique declaration, operand, argument, return, or indexing
  context. A suffix remains binding when explicit width intent matters.
- `float16`, `float32`, `float64`, and `float128` preserve their exact IEEE
  binary format; floating widths are never promoted implicitly.
- Postfix type constructors apply left to right: `u8*[64]` is an array of 64
  byte pointers, while `u8[64]*` is a pointer to a 64-byte array.
- `T[]` is a pointer-and-length view; half-open `seq[start..end]` sub-slicing,
  local/returned slices, and slices inside `struct` and tagged `union` values
  are statically checked by lexical lifetime/escape analysis.
- `struct` declarations support C LP64 layout, `const` fields, contextual and
  typed compound literals, and prover-checked `invariant` clauses; tagged
  `union` values require exhaustive payload `match`.
- `defer` executes cleanup statements in LIFO order across every scope exit,
  and `consume struct` / `consume` parameters enforce linear resource ownership
  against leaks and double-close at compile time.
- `T[count] values;` is a runtime-sized automatic owner: its call-free
  unsigned extent is proved, captured once, heap-backed today, and released on
  every scope exit without using a dynamic stack allocation.
- `noalias` is a caller contract proved from argument origins at every
  safe-language call; `export`/`extern` is the explicit foreign ABI boundary.
  `out` passes a mutable result location that must be disjoint from every other
  memory argument at the call.
- `requires`, ordinary branch facts, integer widths, affine relations, known
  bits, congruences, inferred fixed-step recurrences, and explicit additional
  loop invariants feed the prover. Ordinary arithmetic must be proved
  non-overflowing; `wrapping { ... }` is the explicit modulo region and forbids
  function calls. An unresolved bounds, divisor, shift, overflow, conversion,
  or call-contract obligation is a compile error.
- `goto name;` and `name:` provide validated function-local jumps. The prover
  joins resolved predecessor states and iterates backward edges to a
  fail-closed fixed point.
- Range-`for` iterates arrays and slices directly. C-style
  `for (initializer; condition; iteration)` uses Rhenium declarations and
  sends `continue` through the iteration clause; common descending bounds are
  inferred without a repeated invariant. Uniform paired cursor recurrences are
  widened and narrowed conservatively, which removes proof-only bounds branches
  from the Base64 example.
- `lut` builds static lookup tables at compile time; `bits[A..B]` performs
  endian-independent bit extraction.

Fourteen executable programs live in [examples](examples/README.md),
including Base64, CRC-32, UTF-8 validation, wildcard matching, a zero-copy TLV
packet parser with linear session handles, and a compact regular-expression
matcher. A separate source demonstrates C/C++ exports.
Every executable is compiled, linked, and run; the foreign source is archived,
included from generated C/C++ declarations, linked, and called by both host
languages in the test suite.

## Documentation

- [Documentation index](docs/README.md)
- [Language reference](docs/language.md)
- [Canonical grammar](grammar.md)
- [Type checking and proofs](docs/proofs.md)
- [Compiler architecture](docs/compiler.md)
- [C/C++ exports and native libraries](docs/foreign-exports.md)
- [Deferred C API import architecture](docs/c-interop.md)
- [Hosted standard I/O](docs/standard_library.md)
- [Formatter](docs/formatter.md)
- [Language server](docs/lsp.md)
- [VS Code extension](../../tools/vscode-rhenium/README.md)
- [Build targets and validation](docs/tooling.md)
