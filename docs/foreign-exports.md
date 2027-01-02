# C and C++ exports

Rhenium can produce a native object, static archive, or shared library whose
proved functions are callable from C and C++. The compiler can generate the
matching declaration header from the same typed AST used for LLVM lowering.
There is no separately maintained binding file.

## Linkage syntax

```rhenium
module interop.math;

export c u32 c_add(u32 left, u32 right) {
    wrapping {
        return left + right;
    }
}

export c++ u64 add(u32 left, u32 right) {
    return u64(left) + u64(right);
}
```

`export c` emits the source function name with C linkage. Bare `export` remains
an alias for `export c` so existing Rhenium source keeps its ABI. `export c++`
uses the GCC/Clang Itanium C++ ABI. Dotted module components become nested C++
namespaces, so the second function above is declared as
`interop::math::add` and emitted as `_ZN7interop4math3addEjj`.

Rhenium's top-level namespace does not permit overloads, so C++ result type
and parameter-type overloading are not source features. A module-less C++
export is placed in the C++ global namespace. The first implementation targets
the 64-bit LP64 GCC/Clang ABI used by the supported Linux targets; it does not
claim Microsoft C++ ABI compatibility. Selecting a non-Linux target for a
translation unit containing `export c++` is therefore a compile error rather
than an attempt to emit a plausible but incorrect symbol.

## Generated header and ABI types

`--emit-header` writes a header that is valid as both C and C++. C exports are
inside an `extern "C"` block when a C++ compiler reads it. C++ exports and any
enum types used by their signatures are inside the namespaces derived from the
module.

The accepted boundary is intentionally narrower than Rhenium's internal type
system:

| Rhenium | Generated declaration / ABI |
| --- | --- |
| `bool` | `bool` |
| `u8`…`u64`, `i8`…`i64` at widths 8/16/32/64 | matching `<stdint.h>` type |
| `usize`, `isize` | `size_t`, `ptrdiff_t` |
| `float32`, `float64`, `float128` | `float`, `double`, `__float128` |
| `enum E: T` | underlying `T` for C; `enum class E: T` for C++ |
| `T*`, `const T*` | matching pointer type |
| `T[]`, `const T[]` parameter | pointer followed by `size_t` length |
| `out T value` | `T* value` |
| `void` | function result or pointer element |

Arbitrary-width integers other than 8, 16, 32, and 64 bits, `float16`, arrays
by value, slices outside parameter position, and dynamic owners have no current
foreign declaration ABI and are rejected on an exported signature. Narrow
integer, boolean, and enum arguments/results carry the target ABI's explicit
sign/zero-extension attributes in LLVM.

For predictable headers and bounded mangling work, one export may flatten to at
most 127 ABI parameters, a C++ module may contain at most 32 namespace
components, and deeply nested pointer signatures have a fixed 64-substitution
mangling budget. These limits are diagnosed at the declaration rather than
silently truncating a name.

For example, this Rhenium parameter:

```rhenium
export c u8 first(noalias const u8[] bytes)
requires bytes.len > 0usize
{
    return bytes[0usize];
}
```

is declared as:

```c
uint8_t first(const uint8_t* bytes, size_t bytes_len);
```

The foreign caller must uphold every `requires`, `noalias`, and `out`
condition. These are compile-time facts for Rhenium callers and do not become
hidden checks in an exported function. The generated header records that rule,
but C and C++ type systems cannot prove it.

## Guarded C-boundary wrappers (`--checked-exports`)

Pass `--checked-exports` to `rheniumc` to generate a guarded C-callable
wrapper `<sym>_checked(...)` alongside each `export c` symbol (and matching
declarations plus `rhenium_checked_status_t` in `--emit-header`). Each wrapper
takes the same parameters as `<sym>` (plus a trailing `out_result` pointer for
non-`void` returns), omits LLVM `noalias`/`nonnull`/`readonly` parameter
attributes on the wrapper itself, and validates boundary contracts **before**
invoking the zero-check proved kernel `<sym>`:

- `RHENIUM_CHECKED_OK = 0`: all checks passed and the kernel returned normally.
- `RHENIUM_CHECKED_ERR_NULL_POINTER = 1`: null `out`, `out_result`, or
  non-empty slice pointer.
- `RHENIUM_CHECKED_ERR_OVERLAP = 2`: pairwise byte-interval overlap involving a
  mutable slice, `out`, `out_result`, or `noalias` slice.
- `RHENIUM_CHECKED_ERR_PRECONDITION = 3`: a `requires` clause evaluated to
  `false` or overflowed.
- `RHENIUM_CHECKED_ERR_REFINEMENT = 4`: a type refinement, enum case,
  memory-resident `bool` byte (`> 1`), struct invariant, or `out` entry
  invariant failed.
- `RHENIUM_CHECKED_ERR_SIZE_OVERFLOW = 5`: slice byte size overflowed `size_t`
  / `INT64_MAX` or `ptr + byte_len` wrapped the address space.
- `RHENIUM_CHECKED_ERR_MISALIGNED = 6`: a non-null pointer (`out`,
  `out_result`, non-empty slice, or typed raw pointer) did not meet target ABI
  alignment.

Constructs that cannot be soundly validated at the C boundary (such as
quantified `forall` preconditions, `noalias` raw pointers without lengths,
refined raw-pointer pointees, arbitrary calls in `requires`, or runtime
branches on `secret` data) fail closed at compile time. Callers must still
ensure referenced buffers are mapped for their stated lengths and are not
mutated concurrently by another thread during the call.

## Building libraries

Using [`examples/foreign_exports.rhn`](../examples/foreign_exports.rhn):

```bash
rheniumc \
  --static-library \
  --emit-header=/tmp/foreign_exports.h \
  -o /tmp/libforeign_exports.a \
  examples/foreign_exports.rhn
```

`--static-library` defaults to `lib<source-stem>.a`; an explicit path may also
be written as `--static-library=PATH`. The compiler emits one private PIC
object, archives it with `llvm-ar`, and atomically replaces the requested
archive so stale members cannot survive a rebuild. `RHENIUM_AR` overrides the
archiver.

Build a shared library with:

```bash
rheniumc \
  --shared-library \
  --emit-header=/tmp/foreign_exports.h \
  -o /tmp/libforeign_exports.so \
  examples/foreign_exports.rhn
```

`--shared-library` defaults to `lib<source-stem>.so` on Linux (pass `-o lib<name>.dylib` on macOS or `-o <name>.dll` on Windows). It invokes the native
compiler driver with `-shared`; `RHENIUM_CC` overrides that driver. Object-only
output and a library mode are mutually exclusive. Header and library artifacts
are written only after parsing, type checking, and proof all succeed.

## Calling from C and C++

A C translation unit sees only the C exports:

```c
#include "foreign_exports.h"

int main(void) {
    const uint8_t bytes[] = {42};
    return c_add(20, 22) == 42 && first(bytes, 1) == 42 && c_echo(1) == 1 ? 0 : 1;
}
```

```bash
cc -I/tmp consumer.c /tmp/libforeign_exports.a -o /tmp/consumer-c
```

A C++ translation unit sees both linkage families:

```cpp
#include "foreign_exports.h"

int main() {
    using interop::math::Mode;
    return c_add(1, 2) == 3
            && interop::math::add(40, 2) == 42
            && interop::math::echo(Mode::on) == Mode::on
        ? 0
        : 1;
}
```

```bash
c++ -std=c++20 -I/tmp consumer.cpp /tmp/libforeign_exports.a -o /tmp/consumer-cxx
```

The compiler test suite performs these C and C++ compile-link-run checks with
the generated header and archive, and separately links and runs a C caller
against a generated shared library.
