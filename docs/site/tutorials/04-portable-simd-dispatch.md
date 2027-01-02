---
title: 4. Portable SIMD & CPU Dispatch
section: Tutorials
---

# 4. Portable SIMD & CPU Dispatch

Writing hand-tuned SIMD in C usually forces a painful tradeoff: either maintain duplicate AVX2, AVX-512, and NEON intrinsics with raw pointer arithmetic (and risk buffer overruns or SIGILL on older CPUs), or trust compiler auto-vectorization and accept unpredictable performance.

Rhenium gives you **portable, bounds-proved SIMD types** (`u8x16`, `u8x32`, `u32x4`, `u32x8`, `u32x16`, `u64x2`, `f32x4`, `f32x8`, `f64x2`, `f64x4`, and more) paired with statically checked **`target_feature(...)`** specialization and runtime **`cpu_has(...)`** dispatch.

## Portable 128-Bit Vector Operations

All 128-bit vector types compile cleanly to baseline SSE2 on x86-64 and NEON on AArch64 without requiring special CPU feature guards for baseline operations (`vpshufb` uses SSSE3 on x86-64). Every `vload_bytes` and `vstore_bytes` call carries a compile-time bounds obligation checking that `off + sizeof(Vec) <= slice.len`:

```rhenium check
module tut.simd_portable;

/// Convert ASCII lowercase bytes (`'a'..'z'`) to uppercase in-place using 16-lane SIMD.
pub void ascii_to_upper_simd(u8[] buf)
requires buf.len <= 16_777_216
{
    const u8x16 v_a = u8x16(97);    // 'a'
    const u8x16 v_z = u8x16(122);   // 'z'
    const u8x16 v_diff = u8x16(32); // 'a' - 'A'

    usize i = 0;
    while (i + 16 <= buf.len)
    invariant i <= buf.len
    decreases buf.len - i {
        const u8x16 v = vload_bytes(u8x16, buf, i);
        const mask16 is_lower = (v >= v_a) & (v <= v_z);
        u8x16 upper = u8x16(0);
        wrapping {
            upper = v - v_diff;
        }
        vstore_bytes(buf, i, vselect(is_lower, upper, v));
        i += 16;
    }
    while (i < buf.len)
    invariant i <= buf.len
    decreases buf.len - i {
        const u8 c = buf[i];
        if (c >= 97 && c <= 122) {
            buf[i] = c - 32;
        }
        i++;
    }
}
```

> [!NOTE]
> Vector arithmetic in Rhenium follows the same rule as scalar arithmetic: lane-wise `+`, `-`, `*` inside a `wrapping { ... }` block use modular lane wraparound (`paddb`, `psubb`, `add v.16b`), while `vadd_sat` and `vsub_sat` emit hardware saturating arithmetic (`paddusb`, `uqadd`).

## Lane Shuffles, Masks, and Horizontal Reductions

`vshuffle` validates every lane index at compile time against the vector width, `vpshufb` performs dynamic 16-byte table lookup (lowering to SSSE3 `pshufb` or AArch64 NEON `tbl`), and `vmovemask` / `vhsum` / `vsad` bridge vector lanes back to scalars:

```rhenium check
module tut.simd_masks;

/// Find the offset of the first `needle` byte in `buf`, or `buf.len` if absent.
pub usize find_byte_simd(const u8[] buf, u8 needle)
requires buf.len <= 16_777_216
ensures result <= buf.len
{
    const u8x16 vn = u8x16(needle);
    usize i = 0;
    while (i + 16 <= buf.len)
    invariant i <= buf.len
    decreases buf.len - i {
        const u8x16 chunk = vload_bytes(u8x16, buf, i);
        const u32 mask = u32(vmovemask(chunk == vn) & 0xffffffff);
        if (mask != 0) {
            const usize lane = usize(ctz32(mask));
            if (lane < 16) {
                return i + lane;
            }
        }
        i += 16;
    }
    while (i < buf.len)
    invariant i <= buf.len
    decreases buf.len - i {
        if (buf[i] == needle) {
            return i;
        }
        i++;
    }
    return buf.len;
}
```

## Runtime Multi-Versioning with `target_feature` and `cpu_has`

To exploit wider ISA extensions—such as AVX2 (`u8x32`, `u32x8`), AVX-512 (`u32x16`), x86-64 `pclmul`, or AArch64 `pmull`—annotate the fast kernel with `target_feature("...")` and guard calls with `cpu_has("...")`.

The compiler treats `target_feature("avx2")` as a **static precondition**: calling an AVX2 function without either inheriting `target_feature("avx2")` or dominating the call with `if (cpu_has("avx2"))` is a compile-time error, preventing unguarded calls to CPU extensions outside your baseline `--mcpu` target:

```rhenium check
module tut.simd_dispatch;

target_feature("avx2") u64 dot_sad_avx2(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= 16_777_216
{
    u64 acc = 0;
    usize i = 0;
    while (i + 32 <= a.len)
    invariant i <= a.len
    invariant acc <= u64(i) * 255
    decreases a.len - i {
        acc += vsad(vload_bytes(u8x32, a, i), vload_bytes(u8x32, b, i));
        i += 32;
    }
    while (i < a.len)
    invariant i <= a.len
    invariant acc <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        if (x >= y) {
            acc += u64(x - y);
        } else {
            acc += u64(y - x);
        }
        i++;
    }
    return acc;
}

pub u64 sad_dispatched(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= 16_777_216
{
    if (a.len >= 32 && cpu_has("avx2")) {
        return dot_sad_avx2(a, b);
    }
    u64 acc = 0;
    usize i = 0;
    while (i + 16 <= a.len)
    invariant i <= a.len
    invariant acc <= u64(i) * 255
    decreases a.len - i {
        acc += vsad(vload_bytes(u8x16, a, i), vload_bytes(u8x16, b, i));
        i += 16;
    }
    while (i < a.len)
    invariant i <= a.len
    invariant acc <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        if (x >= y) {
            acc += u64(x - y);
        } else {
            acc += u64(y - x);
        }
        i++;
    }
    return acc;
}
```

Calling a `target_feature` function without a `cpu_has` check fails verification:

```rhenium compile_fail
module tut.simd_unguarded;

target_feature("avx2") u64 fast_only(const u8[] a)
requires a.len == 32
{
    return vsad(vload_bytes(u8x32, a, 0), u8x32(0));
}

pub u64 unsafe_call(const u8[] a)
requires a.len == 32
{
    // Rejected: caller does not hold `target_feature("avx2")` and did not check `cpu_has("avx2")`.
    return fast_only(a);
}
```

## Real-World Examples

- **[`crypto.chacha20_poly1305` API Reference](../api/chacha20_poly1305.html)** — Constant-time RFC 8439 ChaCha20-Poly1305 AEAD with `target_feature("avx512f")`/`target_feature("avx2")` and `cpu_has` dispatch.
- **[Verified SIMD Libraries (`github.com/rhenium-lang/libs`)](https://github.com/rhenium-lang/libs)** — Verified SIMD `zlib` (CLMUL CRC-32, AVX2 Adler-32) and `png` codecs.
- **[Portable SIMD Builtins Reference](../reference/builtins-simd.html)** — Complete reference of verified SIMD load/store, arithmetic, shuffle, mask, and reduction intrinsics.
