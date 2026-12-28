---
title: Your First Verified Program
section: Get Started
---

# Your First Verified Program

This walkthrough creates a two-module Rhenium project: a verified checksum library (`math.ringbuf`) and a caller module (`app.main`) that imports its compiled `.rhi` interface, checks proofs with `--strict-kernel`, emits a C header, and compiles to a native binary.

## 1. Write a Verified Library Module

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

    invariant cap >= 1 && cap <= 65536;
    invariant head < cap;
    invariant len <= cap;
}

/// Construct an empty cursor with capacity `cap`.
pub RingCursor cursor_new(usize cap)
requires cap >= 1 && cap <= 65536
ensures result.cap == cap
ensures result.head == 0
ensures result.len == 0
{
    return RingCursor{ .head = 0, .len = 0, .cap = cap };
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

/// Advance the cursor after pushing one element, returning `false` if already full.
pub bool cursor_push(out RingCursor dst, RingCursor src)
ensures dst.cap == src.cap
{
    if (src.len == src.cap) {
        dst = src;
        return false;
    }
    dst = RingCursor{ .head = src.head, .len = src.len + 1, .cap = src.cap };
    return true;
}
```

## 2. Check, Emit Module Interface, and Certify

Compile the library module into three artifacts:

- `math.ringbuf.rhi` — binary module interface (signatures, layouts, and opaque contracts)
- `math.ringbuf.rhidoc` — companion documentation binary automatically consumed by `rhenium-lsp`
- `ringbuf.o` — native optimized object file

```bash
rheniumc -O2 -g --no-abort-alloc --verify-translation \
  --emit-interface=build/math.ringbuf.rhi \
  --emit-certificate=build/ringbuf.rhcert \
  --emit-obj=build/ringbuf.o \
  ringbuf.rhn
```

> [!IMPORTANT]
> Separate compilation is strictly modular. Callers see only `math.ringbuf.rhi`'s contracts (`requires`, `ensures`, `modifies`, struct `invariant`), never the body of `ringbuf.rhn`. Editing an implementation without changing its contract never invalidates callers' proofs.

## 3. Export a C-Callable Entrypoint

Any `export c` function automatically maps Rhenium slices (`const u8[]`, `u8[]`) onto standard C `(ptr, len)` pairs and generates a standalone `.h` header via `--emit-header`:

```rhenium check
module app.entry;

/// Return the index of the first matching byte in `haystack`, or `-1` if absent.
export c i64 find_byte(noalias const u8[] haystack, u8 needle) {
    if (haystack.len > 16_777_216) {
        return -2;
    }
    for (usize i = 0; i < haystack.len; i++)
    invariant i <= haystack.len
    decreases haystack.len - i {
        if (haystack[i] == needle) {
            return i64(i);
        }
    }
    return -1;
}
```

Generate the C header and object file:

```bash
rheniumc -O2 --emit-header=build/entry.h --emit-obj=build/entry.o entry.rhn
```

`build/entry.h` declares:

```c
int64_t find_byte(const uint8_t* haystack, size_t haystack_len, uint8_t needle);
```

## 4. Machine-Readable Diagnostics and Proof Caching

For CI pipelines, LSP integrations, and automated workflows, enable JSON diagnostics and a persistent content-addressed proof cache:

```bash
rheniumc --check \
  --diagnostics=json \
  --proof-cache=.rhenium-cache/vc.cache \
  ringbuf.rhn
```

Unchanged verification conditions hit the cache in microseconds, keeping incremental verification fast even on multi-thousand-line codecs.
