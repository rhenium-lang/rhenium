---
title: Your First Verified Program
section: Get Started
---

# Your First Verified Program

This walkthrough creates a two-module Rhenium project: a verified bounded ring-buffer cursor library (`math.ringbuf`) and a caller module (`app.main`) that imports its compiled `.rhi` interface, emits a kernel-checked `.rhcert` proof certificate, emits a C header, and compiles to native object files.

## 1. Write a Verified Ring-Buffer Module

Create `ringbuf.rhn`. Notice how `//!` documents the module itself, `///` documents public items and struct fields, and `invariant` guarantees structural consistency at every boundary:

```rhenium check
//! Bounded ring-buffer index arithmetic with statically proved wraparound.
module math.ringbuf;

/// Cursor tracking read/write positions inside a fixed-capacity buffer.
pub struct RingCursor {
    /// Current read offset (`< cap`).
    usize head;
    /// Number of occupied slots (`<= cap`).
    usize len;
    /// Fixed positive capacity (`1 ..= 65536`).
    usize cap;

    invariant cap >= 1;
    invariant cap <= 65536;
    invariant head < cap;
    invariant len <= cap;
}

/// Initialize `c` as an empty cursor with capacity `cap`.
pub void cursor_init(usize cap, out RingCursor c)
requires cap >= 1
requires cap <= 65536
ensures c.cap == cap
ensures c.head == 0
ensures c.len == 0
modifies c
{
    c = { .head = 0, .len = 0, .cap = cap };
}

/// Compute the write slot index `(head + len) mod cap` without division or overflow.
pub usize cursor_write_slot(RingCursor c)
ensures result < c.cap
{
    const usize sum = c.head + c.len;
    if (sum >= c.cap) {
        return sum - c.cap;
    }
    return sum;
}

/// Advance `c` after pushing one element, returning `false` if already full.
pub bool cursor_push(out RingCursor c)
ensures c.cap == old(c.cap)
modifies c
{
    if (c.len == c.cap) {
        return false;
    }
    c.len += 1;
    return true;
}
```

## 2. Check, Emit Module Interface, and Certify

Compile `ringbuf.rhn` into a binary module interface, proof certificate, and optimized object file. Compilation fails if any required obligation remains unproved; `--emit-certificate` removes the prover from the trusted computing base by default by requiring elementary `ProofKernel` witnesses:

- `build/math.ringbuf.rhi` — binary module interface (signatures, layouts, and opaque contracts)
- `build/math.ringbuf.rhidoc` — companion documentation binary consumed by `rhenium-lsp`
- `build/ringbuf.rhcert` — deterministic binary proof certificate verified offline by `rhenium-verify-cert`
- `build/ringbuf.o` — native optimized object file

```bash
mkdir -p build
rheniumc -O2 -g --no-abort-alloc --verify-translation \
  --emit-interface=build/math.ringbuf.rhi \
  --emit-certificate=build/ringbuf.rhcert \
  --emit-obj=build/ringbuf.o \
  ringbuf.rhn

rhenium-verify-cert build/ringbuf.rhcert
```

> [!IMPORTANT]
> Separate compilation is strictly modular. Callers see only `math.ringbuf.rhi`'s contracts (`requires`, `ensures`, `modifies`, struct `invariant`), never the body of `ringbuf.rhn`. Editing an implementation without changing its contract never invalidates callers' proofs.

## 3. Import `math.ringbuf` and Export a C-Callable Entrypoint

Create `main.rhn`. It imports `math.ringbuf`, validates raw foreign lengths at the C boundary (keeping the `export c` entrypoint precondition-free), uses `rb.cursor_write_slot` to prove every `dst[slot]` write in bounds with zero runtime checks, and exports a standard C function:

```rhenium
module app.main;

import math.ringbuf as rb;

/// Push bytes from `src` into a ring buffer of capacity `dst.len`,
/// returning the number of bytes written (or `-1` if `dst.len` or `src.len` is out of range).
export c i64 ring_write_batch(noalias u8[] dst, noalias const u8[] src) {
    if (dst.len < 1 || dst.len > 65536 || src.len > 65536) {
        return -1;
    }
    rb.RingCursor cur = { .head = 0, .len = 0, .cap = 1 };
    rb.cursor_init(dst.len, cur);
    usize written = 0;
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    invariant written <= i
    invariant cur.cap == dst.len
    decreases src.len - i {
        const usize slot = rb.cursor_write_slot(cur);
        if (!rb.cursor_push(cur)) {
            break;
        }
        dst[slot] = src[i];
        written += 1;
    }
    return i64(written);
}
```

Compile `main.rhn` against `build/math.ringbuf.rhi` and emit the standalone C header:

```bash
rheniumc -O2 -g --no-abort-alloc --verify-translation \
  -I build \
  --emit-certificate=build/main.rhcert \
  --emit-header=build/ring_app.h \
  --emit-obj=build/main.o \
  main.rhn

rhenium-verify-cert build/main.rhcert
```

`build/ring_app.h` declares:

```c
int64_t ring_write_batch(uint8_t* dst, size_t dst_len, const uint8_t* src, size_t src_len);
```

Because `dst` and `src` are marked `noalias`, foreign C callers must pass valid, non-overlapping buffers matching `dst_len` and `src_len`. Link `build/ringbuf.o` and `build/main.o` directly into any C or C++ program—with no Rhenium runtime library required.

## 4. Machine-Readable Diagnostics and Proof Caching

For CI pipelines, LSP integrations, and automated workflows, enable JSON diagnostics and a persistent content-addressed proof cache:

```bash
rheniumc --check \
  --diagnostics=json \
  --proof-cache=.rhenium-cache/vc.cache \
  ringbuf.rhn
```

Unchanged verification conditions reuse cached SMT verdicts (`--proof-cache=PATH`). For per-function incremental caching across entire builds, pass `--proof-cache-dir=DIR` (`.rhfn` cache files keyed by canonical function IR, callee contracts, and compiler options).
