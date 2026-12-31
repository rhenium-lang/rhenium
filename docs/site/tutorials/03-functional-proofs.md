---
title: 3. Functional Correctness Proofs
section: Tutorials
---

# 3. Functional Correctness Proofs

Proving that code cannot crash is only the first half of verification. Rhenium also lets you prove **functional correctness**—that a function actually computes the right mathematical result—using `ensures` postconditions, `old(...)`, pure `spec` functions, `lemma` proofs, bounded `forall` quantifiers, and independently checkable `.rhcert` certificates.

## Postconditions (`ensures`) and Pre-State (`old`)

Every `ensures` clause is verified against all return paths of the function and then exported opaquely in the module's `.rhi` interface. Callers rely solely on the contract, never re-analyzing the callee's body:

```rhenium check
module tut.postconditions;

/// Clamp `x` into `[lo, hi]` with proved range and in-range identity guarantees.
pub i64 clamp_i64(i64 x, i64 lo, i64 hi)
requires lo <= hi
ensures result >= lo
ensures result <= hi
ensures !(x >= lo && x <= hi) || result == x
{
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

/// Swap two values in place, proving exact pre/post-state exchange via `old(...)`.
pub void swap_u32(out u32 a, out u32 b)
ensures a == old(b)
ensures b == old(a)
{
    const u32 tmp = a;
    a = b;
    b = tmp;
}
```

## Pure `spec` Functions and `lemma` Declarations

A `spec` function is a side-effect-free specification helper that exists only for verification (it emits zero machine code). A `lemma` is a ghost function whose proof establishes an algebraic or inductive identity that callers can invoke as a zero-cost proof hint:

```rhenium check
module tut.spec_lemma;

/// Pure mathematical specification for saturating addition capped at `cap`.
pub spec u64 sat_add(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
{
    return a > cap - b ? cap : a + b;
}

/// Lemma proving `sat_add` is commutative and bounded above by `cap`.
pub lemma sat_add_comm(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures sat_add(a, b, cap) == sat_add(b, a, cap)
ensures sat_add(a, b, cap) <= cap
{
    if (a > cap - b) {
        return;
    }
}

/// Add two capped counters using `sat_add_comm` as a zero-cost proof hint.
pub u64 add_capped(u64 a, u64 b, u64 cap)
requires a <= cap
requires b <= cap
ensures result == sat_add(b, a, cap)
{
    sat_add_comm(a, b, cap);
    return a > cap - b ? cap : a + b;
}
```

> [!TIP]
> Use `assert` statements inside complex functions as intermediate proof checkpoints. Breaking a multi-step arithmetic derivation into two or three short `assert` steps keeps verification focused instead of triggering deep SMT search.

## Bounded `forall` Quantifiers Over Slices

When a function establishes a property over every element of a slice—such as initializing a buffer, validating ASCII, or maintaining a sorted prefix—state it with a bounded `forall` quantifier:

```rhenium check
module tut.forall_proofs;

/// Fill `buf` with `value` and prove every element equals `value` upon return.
pub void fill_bytes(u8[] buf, u8 value)
requires buf.len <= 1_048_576
ensures forall (usize k in 0 .. buf.len) buf[k] == value
{
    for (usize i = 0; i < buf.len; i++)
    invariant i <= buf.len
    invariant forall (usize k in 0 .. i) buf[k] == value
    decreases buf.len - i {
        buf[i] = value;
    }
}

/// Copy `src` into `dst` and prove element-wise equality across the entire slice.
pub void copy_bytes(const u8[] src, noalias u8[] dst)
requires src.len <= 1_048_576
requires dst.len == src.len
ensures forall (usize k in 0 .. dst.len) dst[k] == src[k]
{
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    invariant forall (usize k in 0 .. i) dst[k] == src[k]
    decreases src.len - i {
        dst[i] = src[i];
    }
}
```

## Emitting and Checking `.rhcert` Proof Certificates

Compilation fails if any required obligation remains unproved; passing `--minimal-tcb` removes the prover from your trusted computing base by requiring elementary `ProofKernel` witnesses for every obligation (modules that rely on quantified or `spec`-heavy proofs stay in default mode, while arithmetic and bounds modules such as `examples/gcd.rhn` certify directly under `--minimal-tcb`):

```bash
rheniumc --check --minimal-tcb --emit-certificate=proof.rhcert examples/gcd.rhn
rhenium-verify-cert --minimal-tcb proof.rhcert
```

In `--minimal-tcb` mode, every proof obligation must produce an elementary witness checked by Rhenium's isolated `ProofKernel` (using Farkas linear-programming certificates and interval/congruence checks). See **[Proof Kernel & TCB Boundaries](../concepts/02-proof-kernel-and-tcb.html)** for the full mathematical formulation.
