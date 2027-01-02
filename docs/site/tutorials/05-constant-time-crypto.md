---
title: 5. Constant-Time Cryptography
section: Tutorials
---

# 5. Constant-Time Cryptography

Timing side channels turn mathematically strong ciphers into broken implementations: a single secret-dependent branch, cache-line table lookup, variable-time division, or compiler-inserted `cmov`-to-branch optimization can leak key bits across cores or over a network.

Rhenium enforces constant-time discipline **in the source type system and LLVM IR**: qualifying a type with `secret` statically forbids secret-dependent control flow, memory indexing, shifts, and division (backend instruction selection and CPU microarchitecture remain outside this model).

## What `secret` Permits and Forbids

| Operation on `secret` Data | Status | Reason |
| --- | --- | --- |
| Bitwise ops (`&`, `|`, `^`, `~`), shifts/rotations with public counts | Allowed | Constant-latency ALU instructions |
| Add/sub/mul, `mul_wide_u64`, `addc_u64`, `subb_u64` | Allowed | Constant-time on modern 64-bit x86-64 / AArch64 cores (older 32-bit/embedded cores may have variable-latency multipliers) |
| SIMD lane arithmetic & `vshuffle` (`secret u32x4`, `secret u32x8`) | Allowed | Fixed-lane vector ops |
| Branchless `ct_select(cond, a, b)` | Allowed | Lowers via opaque barrier preventing LLVM IR branch folding (scalars up to 64 bits, `bool`, and SIMD masks; wider scalars use bitwise masking) |
| `if (s)`, `while (s)`, `s ? a : b`, `match (s)` | **Rejected** | Secret-dependent control flow |
| `arr[s]`, `s_buf[secret_idx]` | **Rejected** | Secret-dependent cache-line access |
| `a / s`, `a % s`, `a << s`, `a >> s` | **Rejected** | Variable-latency divider / secret shift |
| Implicit conversion from `secret T` to public `T` | **Rejected** | Requires explicit `declassify(expr)` |

## Constant-Time MAC Comparison and Branchless Selection

To compare two 16-byte authentication tags without leaking the first differing byte, accumulate XOR differences over all 16 bytes and call `declassify(...)` once on the final boolean:

```rhenium check
module tut.ct_mac;

/// Return `true` iff `expected` and `actual` match without secret-dependent branches.
pub bool ct_verify_tag16(const secret u8[] expected, const u8[] actual)
requires expected.len == 16
requires actual.len == 16
{
    secret u8 diff = 0;
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i {
        diff |= expected[i] ^ actual[i];
    }
    return declassify(diff == 0);
}

/// Conditional constant-time subtraction (`x - p` if `x >= p`, reducing modulo `p` when `x < 2 * p`).
pub secret u64 ct_sub_if_ge(secret u64 x, u64 p)
requires p >= 1
{
    const secret bool ge = x >= p;
    secret u64 reduced = 0;
    wrapping {
        reduced = x - p;
    }
    return ct_select(ge, reduced, x);
}
```

Attempting to branch on a `secret` byte or use a `secret` index into a lookup table is rejected at compile time:

```rhenium compile_fail
module tut.ct_branch_rejected;

pub bool leaky_compare(const secret u8[] a, const u8[] b)
requires a.len == 16
requires b.len == 16
{
    for (usize i = 0; i < 16; i++)
    invariant i <= 16
    decreases 16 - i {
        // Rejected: branching on a `secret bool` leaks the position of the first mismatch.
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}
```

```rhenium compile_fail
module tut.ct_index_rejected;

pub secret u8 leaky_sbox(const u8[] sbox, secret u8 x)
requires sbox.len == 256
{
    // Rejected: indexing memory with a `secret` value leaks cache timing.
    return sbox[usize(x)];
}
```

## Multi-Precision Constant-Time Arithmetic (`mul_wide_u64` & `addc_u64`)

Field arithmetic in Poly1305 ($\bmod\ 2^{130} - 5$), Curve25519, and RSA needs full 128-bit products and explicit carry chains without branching. Rhenium provides `mul_wide_u64`, `addc_u64`, and `subb_u64` as first-class constant-time intrinsics (lowering to `mul`/`adc`/`sbb` on x86-64 and `mul`/`umulh`/`adds`/`adcs` on AArch64):

```rhenium check
module tut.ct_bigint;

/// Add two 128-bit secret integers `(a0, a1) + (b0, b1)` in constant time.
pub void add128_secret(
    secret u64 a0,
    secret u64 a1,
    secret u64 b0,
    secret u64 b1,
    out secret u64 out0,
    out secret u64 out1,
    out secret u64 carry_out
)
{
    secret u64 c0 = 0;
    secret u64 c1 = 0;
    out0 = addc_u64(a0, b0, 0, c0);
    out1 = addc_u64(a1, b1, c0, c1);
    carry_out = c1;
}

/// Multiply two 64-bit secret limbs into a 128-bit `(lo, hi)` product in constant time.
pub void mul64x64_secret(
    secret u64 a,
    secret u64 b,
    out secret u64 lo,
    out secret u64 hi
)
{
    lo = mul_wide_u64(a, b, hi);
}
```

> [!WARNING]
> Treat every `declassify(...)` call as an auditable security boundary. In a full AEAD construction such as `examples/chacha20_poly1305.rhn`, `declassify` appears at three distinct boundary kinds: emitting ciphertext bytes, emitting the 16-byte authentication tag, and returning the single-bit MAC verification result.

## Full Cryptographic Case Study

Inspect **[`crypto.chacha20_poly1305` API Reference](../api/chacha20_poly1305.html)** to see a complete ChaCha20-Poly1305 AEAD tested against RFC 8439 vectors, combining `secret u32x16` AVX-512, `secret u32x8` AVX2, portable `secret u32x4` SIMD, and constant-time radix-$2^{64}$ Poly1305.
