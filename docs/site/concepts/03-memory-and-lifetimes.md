---
title: Memory Safety & Lifetimes
section: Concepts
---

# Memory Safety & Lifetimes

Rhenium enforces spatial memory safety, temporal (use-after-free) safety, aliasing discipline, and deterministic resource management **without garbage collection and without lifetime annotation parameters**.

## Lexical Regions Instead of Lifetime Annotations

Values in Rhenium follow strict **lexical region containment**:

- Every local variable and stack array belongs to the lexical block that declared it.
- Slices (`const T[]` / `T[]`) and views are non-owning borrows whose lifetime is bounded by the underlying owner.
- Returning a view pointing to a local stack variable or storing a shorter-lived slice into an `out` parameter with a wider lexical scope is rejected statically at compile time.

Formally, if region $R_{\text{inner}} \subset R_{\text{outer}}$ denotes lexical nesting, an assignment of a reference with region $R_{\text{src}}$ into a slot of region $R_{\text{dst}}$ requires:

$$R_{\text{dst}} \subseteq R_{\text{src}}$$

This covers the vast majority of C-style systems code (codecs, parsers, network servers, numerical kernels) with zero lifetime syntax noise (`'a`, `'b`).

## `const` Immutability and `noalias` Disjointness

Rhenium tracks mutability on both bindings and slice views:

- A `const T[N]` array or `const T[]` view can never be passed where a mutable `T[]` slice is expected—preventing `.rodata` write faults and silent const mutation.
- Marking a slice parameter `noalias` (or `out`) asserts that it does not overlap any other memory argument at the call site—including unannotated or `const` slice arguments (only immutable literals such as `b"..."` are treated as non-aliasing).

At every **internal Rhenium call site**, the compiler statically proves pairwise origin disjointness:

$$\forall i \ne j.\; (\text{noalias}(p_i) \lor \text{out}(p_i)) \implies \text{Origin}(a_i) \cap \text{Origin}(a_j) = \emptyset$$

When the prover discharges disjointness, LLVM receives exact `noalias` and `readonly` parameter attributes—unlocking vectorization and load hoisting equivalent to C `restrict`. On **`export c` / `export c++` boundaries**, `noalias` is a contract on the foreign C/C++ caller: just like C `restrict`, the Rhenium compiler cannot inspect separate C translation units, so callers across the FFI boundary must uphold disjointness themselves.

## `out` Parameters and Definite Initialization

C programs routinely pass pointers to uninitialized structs (`PngInfo* info`) or carry-out words (`uint64_t* carry_out`). In Rhenium, `out T param` formalizes this pattern:

- The callee must definitely initialize or validly update `param` before returning.
- Any `struct` with `invariant` clauses passed via `out` is checked to satisfy all invariants upon return.
- Combined with `modifies`, the prover knows which caller variables can change across a call and preserves all facts about untouched variables automatically.

## Linear `consume` Handles and `defer`

Heap buffers, file descriptors, locks, and protocol guards must be finalized exactly once.

- A **`consume struct`** value has **linear** ownership: moving it into a `consume` parameter transfers ownership and invalidates the caller's binding; leaving scope with an unconsumed handle—or attempting to use it twice—is a compile-time error.
- **`defer { ... }`** registers a lexical cleanup block that runs in LIFO order on every exit path from the enclosing scope (normal fallthrough, `return`, `break`, `continue`), and is verified alongside every path's `consume` obligations.

## Fallible Heap Allocation (`--no-abort-alloc`)

Runtime-sized temporary arrays use the syntax `T[n] buf` (automatic RAII deallocation at block exit). By default, an allocation failure aborts cleanly. For production libraries, kernels, and parsers where OOM must never abort the host process, pass **`--no-abort-alloc`**:

```rhenium check
module concepts.oom_safe;

pub enum AllocErr: u8 {
    too_large = 1,
    out_of_memory = 2,
}

must_use pub union SumResult {
    u64 value;
    AllocErr err;
}

pub SumResult scratch_sum(const u8[] src)
requires src.len <= 1_048_576
{
    if (src.len == 0) {
        return .value(0);
    }
    u8[src.len] copy else {
        return .err(.out_of_memory);
    };
    u64 acc = 0;
    for (usize i = 0; i < src.len; i++)
    invariant i <= src.len
    invariant acc <= u64(i) * 255
    decreases src.len - i {
        copy[i] = src[i];
        acc += u64(copy[i]);
    }
    return .value(acc);
}
```

Under `--no-abort-alloc`, every runtime-sized array declaration **must** supply an `else { ... }` OOM handler that exits the current scope, eliminating compiler-inserted OOM `abort()` calls from runtime array allocations.

## Explicit `unsafe` Quarantine

Raw pointer dereferences and indexing (`*p`, `p[i]`), pointer arithmetic, address-of (`&x`), `raw_ptr`, and `extern unsafe` C calls are allowed only inside an explicit `unsafe { ... }` block (raw pointer types `T*` may be named in signatures and compared against `null` outside `unsafe`). Pure modules across `src/smt/`, the six freestanding `std.*` modules (`std.{ascii,buf,fmt,math,span,utf8}`), `libs/json/`, `examples/chacha20_poly1305.rhn`, and the rendering core of `tools/rhenium-doc/` contain **zero `unsafe` blocks**, keeping auditing focused strictly on the FFI boundaries in `std.io`, `std.os`, and `tools/rhenium-doc/src/main.rhn`.
