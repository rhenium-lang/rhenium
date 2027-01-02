---
title: 6. C Porting & FFI Interop
section: Tutorials
---

# 6. C Porting & FFI Interop

Rhenium is designed to drop cleanly into existing C and C++ codebases—and to make porting critical C parsers, codecs, and libraries (`zlib`, `libpng`, crypto primitives) systematic rather than an architectural rewrite.

## Exporting Verified Rhenium to C and C++

Mark entrypoints `export c` (C linkage, all targets) or `export c++` (Itanium C++ name mangling on 64-bit LP64 Linux targets) and pass `--emit-header=PATH` to generate an exact, compile-ready header file.

Slices flatten cleanly at the C ABI boundary (`const T[]` to `(const T* ptr, size_t len)` and mutable `T[]` to `(T* ptr, size_t len)`), and `noalias` documents a pointer-disjointness contract that foreign C callers must uphold:

```rhenium check
module tut.c_export;

/// Compute the exact byte sum of a buffer from C.
/// Returns `-1` if the buffer exceeds the 16 MiB contract bound.
export c i64 rhn_buffer_checksum(noalias const u8[] data) {
    if (data.len > 16_777_216) {
        return -1;
    }
    u64 sum = 0;
    for (usize i = 0; i < data.len; i++)
    invariant i <= data.len
    invariant sum <= u64(i) * 255
    decreases data.len - i {
        sum += u64(data[i]);
    }
    return i64(sum);
}
```

Compile to a static library plus C header:

```bash
rheniumc -O2 --static-library \
  --emit-header=libchecksum.h \
  -o libchecksum.a \
  c_export.rhn
```

> [!IMPORTANT]
> Keep `export c` entrypoints **precondition-free** (`requires`-free) whenever possible—or pass `--checked-exports` for companion guarded C wrappers. Validate raw foreign lengths at the C boundary and call internal contract-rich `pub` functions; note that foreign C callers still remain responsible for valid readable/writable backing storage and `noalias` non-overlap.

## Calling Foreign C Functions (`extern unsafe` & `rhenium-c-import`)

When Rhenium code needs to call an existing C library, write a compact `.capi` allowlist specification and compile it into a target-stamped `.rhi` interface with `rhenium-c-import`, quarantining foreign calls inside explicit `unsafe { ... }` blocks.

Create `zlib.capi`:

```text
c_api c.zlib {
    header "<zlib.h>";
    import crc32, adler32, compressBound;
    link "z";
}
```

Generate the target-stamped `.rhi` interface:

```bash
mkdir -p build
rhenium-c-import zlib.capi -o build/c.zlib.rhi
```

Then import `c.zlib` with `-I build` and call its imported foreign C functions inside an explicit `unsafe { ... }` wrapper that validates slice lengths and handles errors cleanly.

## C-to-Rhenium Translation Checklist

Porting real C libraries (`zlib` and `png` among the 45 verified libraries in [github.com/rhenium-lang/libs](https://github.com/rhenium-lang/libs), `zlib-scalar` in [github.com/rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks), JSON parsers, and cryptographic primitives) into verified Rhenium modules established a repeatable set of transformations:

1. **Replace raw `(ptr, len)` pointers with `const T[]` / `T[]` slices** and mark output buffers `noalias` so LLVM matches C `restrict` auto-vectorization (on `export c`, remember C callers must uphold `noalias` disjointness).
2. **Use `out Struct` for stateful C context pointers** (like `z_stream*` or `PngInfo*`) and pass large read-only lookup structs by `const` parameter on internal Rhenium calls (passed by immutable reference internally, avoiding stack copies; `export c` follows standard platform C ABI).
3. **Wrap intentional bit-twiddling overflow in `wrapping { ... }`** while leaving index, length, and stride arithmetic checked outside `wrapping`.
4. **Replace C `malloc` / `free` scratch buffers with fallible runtime arrays** `u8[n] tmp else { return .err(.out_of_memory); };` and compile with `--no-abort-alloc`.
5. **Use compile-time feature flags (`cfg("...")`)** instead of `#ifdef` preprocessor macros so both build configurations are type-checked cleanly:

```rhenium check
module tut.cfg_mode;

const bool kUseFastMode = cfg("fast_mode");

pub u32 choose_window_bits()
ensures result == 12 || result == 15
{
    if (kUseFastMode) {
        return 12;
    }
    return 15;
}
```

Toggle compile-time flags on the CLI with `--cfg fast_mode=true` (or `-D fast_mode`).

## Next Steps

Dive into the **[Conceptual Guides](../concepts/01-prover-and-obligations.html)** to understand the prover lattice, Farkas proof kernel, memory model, and LLVM translation validator in detail.
