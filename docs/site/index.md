---
title: Rhenium Programming Language
section: Get Started
---

# Rhenium

**Verified systems programming with C-like directness, portable SIMD, constant-time `secret` types, and zero runtime bounds checks.**

Rhenium compiles `.rhn` source modules to native x86-64 and AArch64 machine code via LLVM. Before code generation begins, the compiler proves every array index, slice sub-range, integer arithmetic operation, shift width, divisor, pointer dereference, and user-supplied `requires`/`ensures` contract at compile time—emitting `nsw`/`nuw`/`noalias` LLVM IR with zero inserted runtime bounds checks.

## Verification and Compilation Pipeline

<svg viewBox="0 0 820 148" width="100%" role="img" aria-label="Rhenium compilation and verification pipeline" style="max-width:820px;display:block;margin:1.25rem 0;font-family:var(--font-mono);font-size:12px;">
  <defs>
    <marker id="rhn-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">
      <path d="M 0 1 L 10 5 L 0 9 z" fill="var(--rhn-muted)" />
    </marker>
  </defs>
  <rect x="6" y="34" width="128" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="70" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">.rhn Source</text>
  <text x="70" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Lexer + Parser</text>

  <line x1="134" y1="65" x2="162" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="166" y="34" width="142" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="237" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Type &amp; Secret</text>
  <text x="237" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Tier 0 + Lifetimes</text>

  <line x1="308" y1="65" x2="336" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="340" y="20" width="174" height="90" rx="4" fill="var(--rhn-accent-tint)" stroke="var(--rhn-accent)" stroke-width="1.5"/>
  <text x="427" y="46" text-anchor="middle" fill="var(--rhn-ink)" font-weight="700">VerificationProver</text>
  <text x="427" y="66" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Tier 1: SSA AI (E-graph)</text>
  <text x="427" y="84" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">Tier 2: Self-Hosted SMT</text>
  <text x="427" y="101" text-anchor="middle" fill="var(--rhn-accent-ink)" font-size="10.5">→ .rhcert Proof Kernel</text>

  <line x1="514" y1="65" x2="542" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="546" y="34" width="132" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="612" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">LLVM -O2</text>
  <text x="612" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">+ Translation Val</text>

  <line x1="678" y1="65" x2="706" y2="65" stroke="var(--rhn-muted)" stroke-width="1.4" marker-end="url(#rhn-arr)"/>

  <rect x="710" y="34" width="104" height="62" rx="4" fill="var(--rhn-surface)" stroke="var(--rhn-border-strong)" stroke-width="1.2"/>
  <text x="762" y="60" text-anchor="middle" fill="var(--rhn-ink)" font-weight="600">Native ELF</text>
  <text x="762" y="79" text-anchor="middle" fill="var(--rhn-muted)" font-size="11">x86-64 / ARM64</text>
</svg>

## What Rhenium Looks Like

### Proved Slice Indexing with Zero Runtime Checks

Every arithmetic operation is overflow-checked statically unless placed inside an explicit `wrapping { ... }` block. Contracts (`requires`, `ensures`, `invariant`, `decreases`) travel across module boundaries in binary `.rhi` interfaces:

```rhenium check
module demo.slice_sum;

/// Sum all bytes in a bounded buffer with proved overflow freedom and termination.
pub u64 sum_bytes(const u8[] data)
requires data.len <= 16_777_216
ensures result <= u64(data.len) * 255
{
    u64 acc = 0;
    for (usize i = 0; i < data.len; i++)
    invariant i <= data.len
    invariant acc <= u64(i) * 255
    decreases data.len - i {
        acc += u64(data[i]);
    }
    return acc;
}
```

### Portable Verified SIMD with Runtime Dispatch

First-class vector types (`u8x16`, `u8x32`, `u32x4`, `u32x8`, `u32x16`, `u64x2`) and hardware intrinsics (`vload_bytes`, `vsad`, `clmul_u64x2`, `vpshufb`) verify alignment-free slice bounds and CPU feature preconditions statically:

```rhenium check
module demo.simd_sad;

target_feature("avx2") u64 sad_avx2(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= 16_777_216
{
    u64 total = 0;
    usize i = 0;
    while (i + 32 <= a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        const u8x32 va = vload_bytes(u8x32, a, i);
        const u8x32 vb = vload_bytes(u8x32, b, i);
        total += vsad(va, vb);
        i += 32;
    }
    while (i < a.len)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        if (x >= y) {
            total += u64(x - y);
        } else {
            total += u64(y - x);
        }
        i++;
    }
    return total;
}

pub u64 sad(const u8[] a, const u8[] b)
requires a.len == b.len
requires a.len <= 16_777_216
{
    if (a.len >= 32 && cpu_has("avx2")) {
        return sad_avx2(a, b);
    }
    u64 total = 0;
    for (usize i = 0; i < a.len; i++)
    invariant i <= a.len
    invariant total <= u64(i) * 255
    decreases a.len - i {
        const u8 x = a[i];
        const u8 y = b[i];
        if (x >= y) {
            total += u64(x - y);
        } else {
            total += u64(y - x);
        }
    }
    return total;
}
```

> [!NOTE]
> `cpu_has("avx2")` discharges the `target_feature("avx2")` precondition on `sad_avx2` inside the guarded branch. Calling `sad_avx2` outside a matching `cpu_has("avx2")` guard is a compile-time error.

## Measured Real-World Benchmarks

Two production-grade codebases ship in `examples/` and pass full cross-architecture parity (x86-64 and AArch64) with zero `unsafe` blocks and `--no-abort-alloc`:

| Workload | Implementation | Speed / Ratio | Verification Status |
| --- | --- | ---: | --- |
| Self-Hosted SMT Solver (`librhenium_smt`) | `smt/*.rhn` (12 modules, CDCL/BV/LIA/NIA/UF/Arrays) | 2.34× faster than Z3 (1,700 VCs) | 0/1,700 mismatches; Stage 4 `--strict-kernel` 12/12; Stage 1=2=4 bit-exact |
| PNG Decode (2048×2048 RGBA) | `examples/png/` vs. system `libpng 1.6.37` | 1.35× faster | 188/188 cross-arch parity, 0 `unsafe` |
| PNG Encode L6 Adaptive (Path A) | `examples/png/` vs. system `libpng 1.6.37` | SHA-256 bit-exact | Proved + `--verify-translation` |
| IEEE CRC-32 (`clmul_u64x2`) | `zlib.checksum` (PCLMUL / PMULL) | Hardware line-rate | Proved x86-64 & AArch64 |
| RFC 8439 ChaCha20-Poly1305 | `examples/chacha20_poly1305.rhn` | AVX-512 / AVX2 / 128-bit | Constant-time `secret` proved |
| Documentation Generator (`rhenium-doc`) | `tools/rhenium-doc/` (7 Rhenium modules over `std.*`, zero custom C) | Sub-10 ms site build | Proved + ASan/LSan/UBSan + AArch64 bit-exact |

## Quickstart

```bash
# Type-check and prove a module without emitting machine code
rheniumc --check hello.rhn

# Compile with full LLVM -O2, DWARF debug info, OOM safety, and translation validation
rheniumc -O2 -g --no-abort-alloc --verify-translation -o hello hello.rhn

# Emit an independently verifiable proof certificate
rheniumc --check --strict-kernel --emit-certificate=hello.rhcert hello.rhn

# Format source canonically
rhenium-fmt --write hello.rhn
```

## Where to Go Next

- **[Installation & Building](getting-started/installation.html)** — Set up `rheniumc`, `rhenium-fmt`, `rhenium-lsp`, and the VS Code extension.
- **[Your First Verified Program](getting-started/first-project.html)** — Build a multi-module project with `.rhi` interfaces, C headers, and certificates.
- **[Tutorials](tutorials/01-exact-types-and-contracts.html)** — Six hands-on lessons from exact integers to portable SIMD and constant-time crypto.
- **[Concepts](concepts/01-prover-and-obligations.html)** — Mathematical foundations of the prover, Farkas proof kernel, memory model, and translation validation.
- **[Builtins Reference](reference/builtins-scalar.html)** — Complete single-source-of-truth catalog of all 140 compiler builtins and types.
