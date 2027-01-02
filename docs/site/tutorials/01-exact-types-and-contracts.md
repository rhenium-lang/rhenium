---
title: 1. Exact Types and Contracts
section: Tutorials
---

# 1. Exact Types and Contracts

Rhenium eliminates the C integer promotion rules and undefined behavior that make low-level systems code fragile, while keeping C's familiar type-before-name syntax and direct machine representation.

## Exact-Width Integers and Contextual Literals

Rhenium provides signed and unsigned integers of exact bit width: `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`, `usize`, `isize`, plus arbitrary exact widths `uN` (`u1`..`u65535`) and `iN` (`i1`..`i65535`)—for example, `u6` holds `0..=63` and safely indexes a `T[64]` table without any bounds check.

Integer literals are **contextually typed**: they take the type required by their surrounding expression and are rejected at compile time if they do not fit. There are no silent integer promotions and no implicit narrowing conversions.

```rhenium check
module tut.exact_types;

pub u32 pack_rgb565(u8 r, u8 g, u8 b) {
    // Explicit narrowing/widening casts make every width transition visible.
    const u32 r5 = u32(r >> 3);
    const u32 g6 = u32(g >> 2);
    const u32 b5 = u32(b >> 3);
    return (r5 << 11) | (g6 << 5) | b5;
}

const u8[64] kBase64Alphabet =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

pub u8 base64_digit(u6 idx) {
    // `u6` carries range 0..=63, which lets the prover discharge `kBase64Alphabet[idx]` without any runtime bounds check.
    return kBase64Alphabet[usize(idx)];
}
```

## Checked Arithmetic vs. Explicit `wrapping` Blocks

Outside a `wrapping { ... }` block, `+`, `-`, `*`, `/`, `%`, and unary `-` are **statically overflow-checked**: the prover must demonstrate that no input satisfying the function's `requires` contracts can overflow or divide by zero. When modular two's-complement wraparound is genuinely desired (as in hash functions, CRCs, or cipher rounds), place it in an explicit lexical `wrapping { ... }` block:

```rhenium check
module tut.arithmetic;

/// Safe midpoint without `(a + b)` overflow.
pub u32 midpoint(u32 a, u32 b)
ensures !(a <= b) || (result >= a && result <= b)
ensures !(b < a) || (result >= b && result <= a)
{
    if (a <= b) {
        const u32 half = (b - a) / 2;
        return a + half;
    }
    const u32 half = (a - b) / 2;
    return b + half;
}

/// FNV-1a 32-bit hash uses intentional modular multiplication inside `wrapping`.
pub u32 fnv1a_32(const u8[] data)
requires data.len <= 16_777_216
{
    u32 h = 2166136261;
    for (usize i = 0; i < data.len; i++)
    invariant i <= data.len
    decreases data.len - i {
        h ^= u32(data[i]);
        wrapping {
            h *= 16777619;
        }
    }
    return h;
}
```

If an arithmetic operation can overflow outside `wrapping`, `rheniumc` rejects the program at compile time:

```rhenium compile_fail
module tut.overflow_rejected;

pub u32 bad_sum(u32 a, u32 b) {
    // Rejected: `a + b` can exceed `u32.max` when both inputs are unconstrained.
    return a + b;
}
```

## Slices, `const` Mutability, and Exact `requires` Bounds

Slices (`const T[]` for read-only views, `T[]` for mutable views) carry their pointer and element length together. A `const` array or `const T[]` slice can never coerce to a mutable `T[]` slice.

When proving accumulator overflow freedom, derive the precondition directly from the exact type maximum—for example, `usize(u32.max / 255)` (= 16,843,009 bytes) is the exact largest slice whose byte sum always fits in `u32`:

```rhenium check
module tut.slices;

/// Sum all bytes into a `u32` using the exact representable length bound.
pub u32 sum_bytes(const u8[] data)
requires data.len <= usize(u32.max / 255)
ensures result <= u32(data.len) * 255
{
    u32 acc = 0;
    for (usize i = 0; i < data.len; i++)
    invariant i <= data.len
    invariant acc <= u32(i) * 255
    decreases data.len - i {
        acc += u32(data[i]);
    }
    return acc;
}

/// Copy `count` bytes from `src[src_off..]` into `dst[dst_off..]`.
pub void copy_window(
    const u8[] src,
    usize src_off,
    noalias u8[] dst,
    usize dst_off,
    usize count
)
requires src_off <= src.len
requires count <= src.len - src_off
requires dst_off <= dst.len
requires count <= dst.len - dst_off
{
    for (usize i = 0; i < count; i++)
    invariant i <= count
    decreases count - i {
        dst[dst_off + i] = src[src_off + i];
    }
}
```

> [!TIP]
> Write offset bounds as `pos <= buf.len` and `count <= buf.len - pos` rather than `pos + count <= buf.len`. The subtraction form cannot overflow `usize` even when `pos` and `count` are near `usize.max`.

## Refinement Types (`type ... where`)

When a value constraint applies across many functions, encode it once as a refinement type so the invariant travels with the value:

```rhenium check
module tut.refinements;

pub type Percentage = u8 where 0 ..= 100;

pub u32 scale_value(u32 value, Percentage pct)
requires value <= 40_000_000
ensures result <= 40_000_000
{
    return (value * u32(pct)) / 100;
}
```

## Loop `invariant` and Optional `decreases`

Loops support two verification clauses:

1. **Inductive safety (`invariant`)**: facts preserved across every iteration (such as index bounds and running accumulator bounds) needed to prove array indexing and arithmetic safe.
2. **Optional termination (`decreases`)**: when supplied, the prover verifies that the non-negative integer measure strictly decreases on every back-edge, ruling out infinite loops. Omitting `decreases` on ordinary executable loops leaves termination unchecked—useful for event loops or intentionally unbounded drivers (`decreases` is required on `lemma` loops and recursive `spec` functions).

In the next tutorial, you will combine structs, tagged unions, sub-slices, linear `consume` handles, and `defer` to build a zero-copy binary parser.
