---
title: Constant-Time Security Model
section: Concepts
---

# Constant-Time Security Model

Cryptographic implementations fail catastrophically when execution timing, branch prediction history, or data-cache access patterns depend on secret keys or plaintexts. Rhenium embeds a **security-type information-flow discipline** directly into the language and LLVM IR lowering so secret-dependent control flow, indexing, and variable-latency operations are rejected at compile time rather than audited manually after the fact.

## Observational Non-Interference

Partition a program's inputs into **public** inputs $p$ (nonces, message lengths, associated data, protocol headers) and **secret** inputs $s$ (keys, plaintexts, authentication tags, private exponents). Define the source/IR leakage trace $\text{Obs}(P, p, s)$ as the ordered sequence of:

- Program counter (control-flow branch) decisions executed,
- Memory addresses loaded and stored (cache-line trace), and
- Variable-latency operand values (integer division operands and secret shift counts).

A Rhenium function $P$ without `declassify` satisfies **constant-time observational non-interference** at the language and LLVM-IR level:

$$\forall p,\; \forall s_1, s_2.\quad \text{Obs}(P, p, s_1) \;=\; \text{Obs}(P, p, s_2)$$

In words: two executions with identical public inputs and arbitrary secret inputs execute the **exact same sequence of branches, memory addresses, and constant-latency IR operations**.

## Security Lattice and Typing Rules

Every scalar, vector, array, and slice element type carries a security label $\ell \in \{\text{Public}, \text{Secret}\}$ forming the two-point lattice:

$$\text{Public} \;\sqsubseteq\; \text{Secret}$$

The type checker enforces four core rules:

1. **Monotonic Promotion**: A public value may flow into a `secret` binding or operand (`Public` $\to$ `Secret`), and any binary operation combining a `secret` and a `public` operand yields a `secret` result ($\ell_1 \sqcup \ell_2$).
2. **No Implicit Downgrade**: A `secret T` value **cannot** flow into a `public T` binding, return value, or function parameter except through an explicit **`declassify(expr)`** expression.
3. **Public Control-Flow & Address Invariant**:
   - Every branch condition (`if`, `while`, `for`, `?:`, `match`, `&&`, `||`) must have label $\text{Public}$.
   - Every array/slice index (`a[i]`, `a[i..j]`) and memory offset (`vload_bytes(..., off)`) must have label $\text{Public}$.
4. **Constant-Latency ALU Restriction**:
   - Integer division `/` and remainder `%` reject `secret` operands.
   - Bit shifts `<<` and `>>` allow a `secret` left-hand value only when the shift count is $\text{Public}$.

## Protecting Constant-Time Selection Across LLVM `-O2`

A well-known pitfall in C cryptography is that LLVM's middle-end optimizer (`SimplifyCFG`, `InstCombine`) can legally convert a branchless bitwise mask `((m & a) | (~m & b))` or `select i1` back into a conditional branch when it estimates a branch is faster.

Rhenium prevents middle-end branch re-introduction at the LLVM IR boundary:

- **`ct_select(cond, a, b)`** sign-extends the `secret bool` condition to a full-width integer mask (`sext i1` to `iN`, or `i8` for `secret bool`), passes that mask through an opaque inline-assembly barrier (`asm sideeffect "", "=r,0"`) for scalar widths up to 64 bits, `bool`, and vector masks (wider scalar integers `> 64` bits use bitwise masking without the scalar inline-asm barrier), and blends the operands with bitwise `(a & mask) | (b & ~mask)`. Because the barrier makes the mask opaque to LLVM's IR optimizer, `SimplifyCFG` and `InstCombine` cannot fold `ct_select` back into a secret-dependent branch, and `--verify-translation` asserts that these inline-assembly barriers are preserved across `-O2`.
- All `secret` vectors (`secret u32x4`, `secret u32x8`, `secret u32x16`) lower to lane-level vector IR operations rather than scalar secret-dependent branches (still inspect emitted machine assembly for production cryptography).

## Auditing `declassify(...)` Boundaries

Because every transition from `Secret` back to `Public` must be spelled `declassify(...)`, source-level information-flow review can focus directly on the exact list of `declassify` sites (alongside inspecting generated assembly for target-specific backend/microarchitectural behavior):

- **Ciphertext output**: public by definition after encryption with a fresh nonce.
- **Authentication tag output**: public wire value emitted at the end of `aead_seal`.
- **MAC verification boolean**: single bit `declassify(diff == 0)` computed only after XOR-accumulating all 16 tag bytes.

> [!CAUTION]
> **Threat model boundary:** The `secret` qualifier enforces constant-time discipline at the Rhenium type-system and LLVM-IR level. LLVM's machine code generation (instruction selection, register allocation, and target-specific backend peepholes) and CPU microarchitectural side channels (speculative execution, power/EM leakage, silent stores, or data-dependent multiplier timing on older cores) remain outside this model. Always verify generated assembly on your target CPU when shipping production cryptography, and pair `secret` typing with audited cryptographic protocols (fresh nonces, authenticate-then-decrypt).
