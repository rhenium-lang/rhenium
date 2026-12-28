---
title: Constant-Time Security Model
section: Concepts
---

# Constant-Time Security Model

Cryptographic implementations fail catastrophically when execution timing, branch prediction history, or data-cache access patterns depend on secret keys or plaintexts. Rhenium embeds a **security-type information-flow discipline** directly into the language and LLVM lowering so constant-time guarantees are verified at compile time rather than audited manually in disassembly.

## Observational Non-Interference

Partition a program's inputs into **public** inputs $p$ (nonces, message lengths, associated data, protocol headers) and **secret** inputs $s$ (keys, plaintexts, authentication tags, private exponents). Define the hardware leakage trace $\text{Obs}(P, p, s)$ as the ordered sequence of:

- Program counter (control-flow branch) addresses executed,
- Memory addresses loaded and stored (cache-line trace), and
- Variable-latency operand values (integer division operands and variable shift counts).

A Rhenium function $P$ without `declassify` satisfies **constant-time observational non-interference**:

$$\forall p,\; \forall s_1, s_2.\quad \text{Obs}(P, p, s_1) \;=\; \text{Obs}(P, p, s_2)$$

In words: two executions with identical public inputs and arbitrary secret inputs execute the **exact same sequence of branches, memory addresses, and constant-latency instructions**.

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

A well-known pitfall in C cryptography is that LLVM's middle-end optimizer (`SimplifyCFG`, `InstCombine`) can legally convert a branchless bitwise mask `((m & a) | (~m & b))` or `select i1` back into a conditional branch when it thinks a branch is faster.

Rhenium prevents this at the codegen boundary:

- **`ct_select(cond, a, b)`** lowers through an opaque value barrier (`asm ""` / `optnone` fence on the mask predicate) before blending `a` and `b`, forcing x86-64 `cmov` / bitwise mask (`pand`/`pandn`/`por`) and AArch64 `csel` / `bsl` and blocking `SimplifyCFG` from ever re-introducing secret-dependent jumps.
- All `secret` vectors (`secret u32x4`, `secret u32x8`, `secret u32x16`) keep lane-level vector instructions intact across `-O2`.

## Auditing `declassify(...)` Boundaries

Because every transition from `Secret` back to `Public` must be spelled `declassify(...)`, security review of a cryptographic module reduces to inspecting the exact list of `declassify` sites:

- **Ciphertext output**: public by definition after encryption with a fresh nonce.
- **Authentication tag output**: public wire value emitted at the end of `aead_seal`.
- **MAC verification boolean**: single bit `declassify(diff == 0)` computed only after XOR-accumulating all 16 tag bytes.

> [!CAUTION]
> The `secret` type system guarantees constant-time execution in compiled Rhenium code, including against cache-timing and branch-predictor attacks, but does not model physical power/EM side channels or hardware speculative execution beyond standard architectural control flow. Always pair `secret` typing with audited cryptographic protocols (fresh nonces, authenticate-then-decrypt).
