---
title: 6. C Porting & FFI Interop
section: Tutorials
---

# 6. C Porting & FFI Interop

Rhenium is designed to drop cleanly into existing C and C++ codebases—and to make porting critical C parsers, codecs, and libraries (`zlib`, `libpng`, crypto primitives) systematic and mechanical rather than an architectural rewrite.

## Exporting Verified Rhenium to C and C++

Mark entrypoints `export c` (C linkage) or `export cpp` (Itanium C++ name mangling) and pass `--emit-header=PATH` to generate an exact, compile-ready header file.

Slices (`const T[]`, `T[]`) flatten cleanly at the C ABI boundary into `(const T* ptr, size_t len)` pairs, and `noalias` maps onto standard pointer disjointness assumptions:

```rhenium check
module tut.c_export;

/// Compute the 32-bit Fletcher-style sum of a byte buffer from C.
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
> Keep `export c` entrypoints **precondition-free** (`requires`-free) whenever possible. Validate raw foreign lengths at the C boundary (returning a negative error code on invalid inputs) and then call internal contract-rich `pub` functions—that way, even an unverified C caller cannot violate a Rhenium precondition.

## Calling Foreign C Functions (`extern "C"` & `rhenium-c-import`)

When Rhenium code needs to call an existing C library, declare `extern "C"` signatures (or generate them automatically from C headers using `rhenium-c-import`) and quarantine raw pointer dereferences inside an explicit `unsafe { ... }` block:

```bash
# Automatically generate typed Rhenium FFI bindings from a C header
rhenium-c-import /usr/include/zlib.h -o zlib_ffi.rhn
```

## Mechanical C-to-Rhenium Translation Checklist

Porting `zlib` (inflate + deflate + CRC-32 + Adler-32) and `libpng` (all 5 color types, 1/2/4/8/12/16-bit, PLTE/tRNS/sBIT, Adam7 interlacing) from C into 5 verified Rhenium modules (`examples/png/`) established a repeatable pattern for mechanical C ports:

1. **Replace raw `(ptr, len)` pointers with `const T[]` / `T[]` slices** and mark output buffers `noalias` so LLVM matches or exceeds C `restrict` auto-vectorization.
2. **Use `out Struct` for stateful C context pointers** (like `z_stream*` or `PngInfo*`) and pass large read-only lookup structs by `const` parameter (automatically passed by immutable reference in the ABI, avoiding stack copies).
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
