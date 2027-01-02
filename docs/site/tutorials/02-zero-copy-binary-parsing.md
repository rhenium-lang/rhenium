---
title: 2. Zero-Copy Binary Parsing
section: Tutorials
---

# 2. Zero-Copy Binary Parsing

Binary network protocols and file formats are a classic source of buffer over-reads, integer overflows on length prefixes, and forgotten cleanup paths. In this tutorial, you will parse a length-prefixed framing format in Rhenium using:

- `struct` with built-in structural `invariant` clauses
- `must_use union` tagged sums for exhaustive error handling
- Sub-slices (`buf[start..end]`) and unaligned endian loads (`load_be16`)
- Linear `consume struct` handles and `defer` for deterministic resource finalization

## Defining Wire Errors and Structural Invariants

A `must_use` tagged union rejects accidental ignored returns—callers must inspect the parse outcome or explicitly discard it with `_ = expr;`:

```rhenium check
module tut.wire_types;

pub enum ParseError: u8 {
    truncated_header = 1,
    bad_magic = 2,
    truncated_payload = 3,
    payload_too_large = 4,
}

/// Bounds-checked slice span inside a packet buffer (`begin <= end`).
pub struct Span {
    usize begin;
    usize end;

    invariant begin <= end;
}

/// Decoded frame header with verified payload offsets inside `src`.
pub struct FrameView {
    u16 kind;
    u16 flags;
    Span payload;
}

must_use pub union FrameResult {
    FrameView ok;
    ParseError err;
}

/// Parse an 8-byte big-endian frame header:
/// `[0..2] magic=0x5248 ("RH"), [2..4] kind, [4..6] flags, [6..8] payload_len`.
pub FrameResult parse_frame(const u8[] pkt, usize off)
requires pkt.len <= 16_777_216
requires off <= pkt.len
{
    if (pkt.len - off < 8) {
        return .err(.truncated_header);
    }
    const u16 magic = load_be16(pkt, off);
    if (magic != 0x5248) {
        return .err(.bad_magic);
    }
    const u16 kind = load_be16(pkt, off + 2);
    const u16 flags = load_be16(pkt, off + 4);
    const usize plen = usize(load_be16(pkt, off + 6));
    const usize body_start = off + 8;
    if (pkt.len - body_start < plen) {
        return .err(.truncated_payload);
    }
    const usize body_end = body_start + plen;
    return .ok(FrameView{
        .kind = kind,
        .flags = flags,
        .payload = Span{ .begin = body_start, .end = body_end },
    });
}
```

## Sub-Slicing and Exhaustive `match`

Callers inspect tagged union results using an exhaustive `match` expression. The compact 4-byte frame helper below (`[0..2] magic, [2..4] payload_len`) illustrates zero-copy sub-slicing and modular verification: because `parse_payload_len` exposes no `ensures` contract tying `.len(n)` back to `pkt.len`, `checksum_first_frame` validates `n` before slicing `pkt[4..(4 + n)]`:

```rhenium check
module tut.wire_dispatch;

pub enum ParseError: u8 {
    truncated = 1,
    bad_magic = 2,
}

must_use pub union PayloadLen {
    usize len;
    ParseError err;
}

PayloadLen parse_payload_len(const u8[] pkt)
requires pkt.len <= 16_777_216
{
    if (pkt.len < 4) {
        return .err(.truncated);
    }
    if (load_be16(pkt, 0) != 0x5248) {
        return .err(.bad_magic);
    }
    const usize n = usize(load_be16(pkt, 2));
    if (pkt.len - 4 < n) {
        return .err(.truncated);
    }
    return .len(n);
}

pub u32 checksum_first_frame(const u8[] pkt)
requires pkt.len <= 16_777_216
{
    match (parse_payload_len(pkt)) {
        .err(_) => {
            return 0;
        }
        .len(n) => {
            // Modular verification: `parse_payload_len` is opaque without an `ensures`
            // clause tying `.len(n)` back to `pkt.len`, so the caller validates `n`.
            if (pkt.len < 4 || n > pkt.len - 4) {
                return 0;
            }
            const u8[] body = pkt[4..(4 + n)];
            u32 sum = 0;
            for (usize i = 0; i < body.len; i++)
            invariant i <= body.len
            decreases body.len - i {
                wrapping {
                    sum += u32(body[i]);
                }
            }
            return sum;
        }
    }
}
```

## Linear `consume struct` Handles and `defer`

When a parser or emitter opens a scoped resource (a checksum state, a frame writer, or a balanced XML/HTML tag), marking the guard struct `consume` makes it **linear**: every control-flow path must pass the handle to a `consume` parameter exactly once. Neither leaking it nor double-closing it will compile.

Pairing `consume` with `defer` keeps exit-path bookkeeping uniform: in `emit_guarded` below, each branch must consume `guard` via `end_section`, while `defer` updates `active_depth` on every exit path:

```rhenium check
module tut.linear_defer;

/// Linear token proving an emitted section has been properly closed.
pub consume struct SectionGuard {
    u32 start_offset;
}

pub SectionGuard begin_section(u32 off, out u32 depth)
requires depth < 1024
ensures depth == old(depth) + 1
{
    depth += 1;
    return SectionGuard{ .start_offset = off };
}

pub u32 end_section(consume SectionGuard g, out u32 depth)
requires depth >= 1
ensures depth == old(depth) - 1
{
    depth -= 1;
    return g.start_offset;
}

pub u32 emit_guarded(u32 off, bool abort_early, out u32 active_depth)
requires active_depth == 0
ensures active_depth == 0
{
    u32 depth = active_depth;
    SectionGuard guard = begin_section(off, depth);
    defer {
        active_depth = depth;
    }
    if (abort_early) {
        const u32 s = end_section(guard, depth);
        return s;
    }
    const u32 s = end_section(guard, depth);
    return s;
}
```

Forgetting to close a `consume` handle on any branch is rejected immediately:

```rhenium compile_fail
module tut.leak_rejected;

pub consume struct LockToken {
    u32 id;
}

void release(consume LockToken t) {
    const u32 _ = t.id;
}

pub void leaky(bool bail) {
    LockToken tok = LockToken{ .id = 1 };
    if (bail) {
        // Rejected: `tok` is never consumed along the early-return path.
        return;
    }
    release(tok);
}
```

> [!IMPORTANT]
> For runtime-sized temporary buffers inside parsers, compile with `--no-abort-alloc` and use fallible heap arrays `u8[n] buf else { return .err(.out_of_memory); };` (adding an `out_of_memory` variant to your error enum). The compiler automatically emits cleanup on every exit path and forbids implicit abort-on-OOM allocations.
