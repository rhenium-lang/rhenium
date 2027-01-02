# Standard library and hosted I/O

Rhenium's standard library provides eight verified modules under a flat `std.*`
namespace, packaged in three static archives across a freestanding and a hosted
tier, plus a small predeclared byte-output prelude:

- **Freestanding (`std.ascii`, `std.buf`, `std.fmt`, `std.math`, `std.span`,
  `std.utf8`)**: pure, zero-`unsafe`, zero-OS, zero-allocation Rhenium modules
  packaged in `librhenium_std_core.a` for bare-metal, embedded, kernel, and
  `--no-abort-alloc` programs (bulk byte copies and fills may reference
  `memcpy`/`memset`/`memmove`, as in `-ffreestanding` C).
- **Hosted (`std.io`, `std.os`)**: a minimal linear-handle OS boundary packaged
  in `librhenium_std_hosted.a` and backed by an opt-in C11 runtime shim
  (`runtime/rhenium_os.c`, archived as `librhenium_os_runtime.a`; POSIX and
  experimental Win32 MinGW64). Programs that do not import `std.io` or `std.os`
  carry zero dependency on either hosted archive.

| Module | Source | Archive | Environment | Allocation | `unsafe` |
| --- | --- | --- | --- | --- | --- |
| `std.ascii` | `std/ascii.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.buf` | `std/buf.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.fmt` | `std/fmt.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.math` | `std/math.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.span` | `std/span.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.utf8` | `std/utf8.rhn` | `librhenium_std_core.a` | Freestanding | None | None |
| `std.io` | `std/io.rhn` | `librhenium_std_hosted.a` + `librhenium_os_runtime.a` | Hosted (POSIX; experimental Win32 MinGW64) | None in Rhenium code; Win32 shim may heap-allocate for path conversion | Internal FFI shim calls |
| `std.os` | `std/os.rhn` | `librhenium_std_hosted.a` + `librhenium_os_runtime.a` | Hosted (POSIX; experimental Win32 MinGW64) | None in Rhenium code; Win32 shim may heap-allocate for path conversion | Internal FFI shim calls; public `unsafe` `init_args`/`init_wargs` |
| Predeclared prelude (`print`, `eprint`, `write_stdout`, `write_stderr`) | Built in | None (direct POSIX `write`) | Hosted (POSIX) | None | None |

Every `std.*` module is compiled with `--no-abort-alloc --emit-certificate=... --verify-translation`
and verified offline by `rhenium-verify-cert` (enforcing kernel-only witnesses by default).

---

## Specification-only functions

Rhenium has no hardcoded mathematical specification intrinsics in the prelude.
Instead, programs define pure ghost specifications directly in Rhenium using
`spec` functions, `lemma` declarations, and bounded `forall` quantifiers
(for example, `examples/n_choose_k.rhn`). All `spec`, `lemma`, `assert`, and
contract clauses are verified at compile time and erased before LLVM code
generation.

---

## Predeclared hosted byte output

Four byte-oriented output functions are predeclared without an `extern`
declaration or `import`:

```rhenium
isize write_stdout(const u8[] bytes);
isize write_stderr(const u8[] bytes);
void print(const u8[] text);
void eprint(const u8[] text);
```

A compatible byte array or byte-string literal converts to the slice parameter
at a call; mutable and read-only slices are both accepted, including embedded
zero bytes. `print` and `eprint` append a trailing newline and ignore write
errors.

These predeclared functions currently lower directly to the POSIX `write` ABI on
descriptors 1 and 2. For portable POSIX and Win32 output that loops on short
writes and `EINTR`, use `std.io.write_stdout_all` and `std.io.write_stderr_all`.

The identifiers `print`, `eprint`, `write_stdout`, `write_stderr`, and `write`
are reserved at top level, along with `calloc`, `free`, and `abort` used by
runtime-sized array lowering.

---

## Freestanding modules (pure, zero-`unsafe`, zero-OS, zero-allocation)

### `std.span` (`std/span.rhn`)

Byte-range types, slice operations, and constant-time comparison:

- `RawSpan { usize start; usize end; }` — unchecked half-open byte range
  suitable for storage in runtime-sized arrays.
- `Span { usize start; usize end; invariant start <= end; }` — verified
  half-open range.
- `span_valid(RawSpan s, usize limit) -> bool`, `span_len(Span s) -> usize`
- `slice_eq(const u8[] a, const u8[] b) -> bool`
- `slice_cmp(const u8[] a, const u8[] b) -> i32` (unsigned lexicographic order: `-1`, `0`, `1`)
- `slice_copy(noalias u8[] dst, noalias const u8[] src) -> usize`
- `slice_fill(u8[] dst, u8 val)`
- `slice_starts_with`, `slice_ends_with`
- `slice_find_byte(const u8[] hay, usize start, u8 needle) -> usize` (returns `hay.len` if absent)
- `slice_rfind_byte(const u8[] hay, u8 needle) -> usize` (returns `hay.len` if absent)
- `slice_find_eol(const u8[] hay, usize start) -> usize`
- `ct_eq(const secret u8[] a, const secret u8[] b) -> secret bool` — compares
  every byte without secret-dependent branches and returns a `secret bool` that
  callers must explicitly `declassify(...)` at output boundaries. Slice lengths
  are public; mismatched lengths return `false` immediately.

### `std.buf` (`std/buf.rhn`)

Bounded, atomic, sticky-failure output writers and checked little/big-endian
input readers over caller-owned buffers:

- `Writer { usize pos; usize cap; bool overflow; invariant pos <= cap; }`
  - `writer_init(usize cap, out Writer w)`
  - `writer_remaining(Writer w) -> usize`, `writer_written(Writer w) -> usize`
  - `put_u8`, `put_slice`, `put_u16_le/be`, `put_u32_le/be`, `put_u64_le/be`
  - **Atomic sticky-failure behavior**: once `w.overflow` is `true`, or when
    fewer bytes than needed remain in `w.cap - w.pos`, `w.overflow` is set to
    `true` and neither `w.pos` nor `dst` is modified; subsequent writes are
    no-ops. The compiler statically proves `w.pos <= w.cap`,
    `w.cap == dst.len`, and `w.pos >= old(w.pos)` across calls (exported in the
    `.rhi` contract); the sticky `overflow` and untouched-byte properties are
    verified by the standard-library runtime test suite (`std_core_test`).
- `Reader { usize pos; usize len; invariant pos <= len; }`
  - `reader_init(usize len, out Reader r)`, `reader_remaining(Reader r) -> usize`
  - `must_use bool` operations: `take_u8`, `take_u16_le/be`, `take_u32_le/be`,
    `take_u64_le/be`, and `take_slice(const u8[] src, out Reader r, usize count, out span.Span out_span)`
    (`ensures out_span.end <= src.len`). Failure leaves `r.pos` unchanged and
    writes zero / `[0, 0)`.

### `std.fmt` (`std/fmt.rhn`)

Allocation-free integer formatting into `std.buf.Writer` and strict ASCII
integer parsing:

- Formatting (atomic with respect to `Writer.overflow`):
  - `put_u64_dec`, `put_i64_dec` (handles `i64.min` without signed overflow)
  - `put_u64_hex`, `put_u64_hex_upper`, `put_u64_hex_padded(dst, w, val, min_width, uppercase)`
- Parsing (`enum ParseError { empty = 1, invalid_char = 2, overflow = 3 }`,
  `must_use union ParseU64Result`, `must_use union ParseI64Result`):
  - `parse_u64`, `parse_i64` (accepts `i64.min` and `-0`, rejects leading `+`,
    bare `-`, whitespace, and separators), `parse_u64_hex` (accepts `[0-9a-fA-F]+`,
    no `0x` prefix).

`std.fmt` covers integer formatting and parsing only; the standard library does
not provide floating-point formatting or parsing.

### `std.ascii` (`std/ascii.rhn`)

ASCII-only byte classification, case folding, and whitespace trimming:

- `is_digit`, `is_hex`, `is_alpha`, `is_upper`, `is_lower`, `is_alnum`
- `is_space` (`0x09..=0x0D` and `0x20`), `is_hspace` (`0x09` and `0x20`)
- `to_lower`, `to_upper`, `eq_ignore_case`
- `trim_range(const u8[] src, usize begin, usize end, out usize out_lo, out usize out_hi)`

### `std.utf8` (`std/utf8.rhn`)

Strict RFC 3629 UTF-8 validation and scalar-value decoding:

- `validate(const u8[] s) -> bool`
- `next_codepoint(const u8[] s, usize pos, out u32 cp, out usize next) -> bool`
  (`ensures cp <= 0x10_FFFF`, `ensures next >= pos`, `ensures next <= s.len`).

Rejects overlong encodings, UTF-16 surrogates (`U+D800..U+DFFF`), code points
above `U+10FFFF`, and truncated sequences. Accepts embedded NUL, BOM, and
Unicode noncharacters; path-level NUL rejection belongs at `std.io`/`std.os`.

### `std.math` (`std/math.rhn`)

- `min_*`, `max_*`, `clamp_*` (`requires lo <= hi`) for `u32`, `u64`, `usize`, `i32`, `i64`
- `must_use bool align_up_usize(usize val, usize align, out usize out_val)` (rejects zero, non-powers-of-two, and overflow)
- `must_use bool` checked arithmetic: `checked_add/sub/mul` for `u64`, `usize`, and `i64`
- Saturating unsigned arithmetic: `saturating_add/sub` for `u64` and `usize`

---

## Hosted modules: `std.io` and `std.os` (opt-in OS boundary)

The hosted tier pairs two verified Rhenium modules (`std/io.rhn`, `std/os.rhn`)
with a C11 shim (`runtime/rhenium_os.c`, compiled with
`-std=c11 -Wall -Wextra -Wpedantic -Werror` on POSIX and experimental Win32
MinGW64).

### `std.io` (`std/io.rhn`)

- `enum IoError : u8` (`invalid_arg`, `not_found`, `permission_denied`,
  `already_exists`, `not_directory`, `is_directory`, `name_too_long`,
  `bad_handle`, `buffer_too_small`, `no_space`, `resource_exhausted`,
  `unsupported`, `io_error`)
- `consume struct File { const u64 handle; invariant handle != 0; }`
- `must_use union OpenResult { File ok; IoError err; }`
- `must_use union IoResult { void ok; IoError err; }`
- Operations:
  - `open_read(const u8[] path) -> OpenResult` (rejects empty paths, embedded NUL, and directories; sets `O_CLOEXEC` on POSIX; UTF-8 -> UTF-16 on Win32)
  - `create_truncate(const u8[] path) -> OpenResult`
  - `close(consume File f) -> IoResult`
  - `read(File f, u8[] dst, out usize n) -> IoResult` (`ensures n <= dst.len`; retries `EINTR`; short reads allowed)
  - `read_all(File f, u8[] dst, out usize n) -> IoResult` (`ensures n <= dst.len`; loops until EOF and probes 1 byte on full buffer to detect `buffer_too_small` without trusting `file_size`)
  - `write_all(File f, const u8[] src) -> IoResult` (loops on short writes and `EINTR`; does not alter process-wide `SIGPIPE` handling on POSIX)
  - `write_stdout_all(const u8[] src) -> IoResult`, `write_stderr_all(const u8[] src) -> IoResult`
  - `file_size(File f, out u64 size) -> IoResult` (regular files only)
  - `read_file_into(const u8[] path, u8[] dst, out usize n) -> IoResult` (`ensures n <= dst.len`)
  - `write_file(const u8[] path, const u8[] src) -> IoResult` (checks both `write_all` and `close`)
  - `mkdir_all(const u8[] path) -> IoResult` (verifies existing components are directories)

#### Ownership boundary for `File`

`File` is a linear `consume struct`: forgetting to close it on any control-flow
path, closing it twice, or using it after `close` is a compile-time error. For
read-only cleanup, pair `open_read` with `defer { _ = io.close(f); }`; for write
paths, call `io.close(f)` explicitly so flush/close errors are checked.

Linear ownership here is **cooperative**: Rhenium structs do not yet have
module-private fields, so callers must obtain `File` values only from
`std.io.open_read` / `std.io.create_truncate` and must not manually construct
`File { .handle = ... }`. When moving a `File` into a tagged union, always use a
qualified constructor (`OpenResult.ok(f)`) rather than shorthand `.ok(f)`.

### `std.os` (`std/os.rhn`)

- `enum OsError : u8` (`invalid_arg`, `out_of_range`, `not_found`,
  `buffer_too_small`, `invalid_encoding`, `not_initialized`, `system_error`)
- `must_use union OsResult { void ok; OsError err; }`
- Hosted startup registration (no hidden constructors or `/proc` reads):
  - `pub unsafe void init_args(i32 argc, c_char** argv)` (from `export c i32 main(i32 argc, c_char** argv)`)
  - `pub unsafe void init_wargs(i32 argc, u16** wargv)` (from `export c i32 wmain(i32 argc, u16** argv)` on Windows)
- Queries:
  - `arg_count() -> usize`
  - `arg_copy(usize idx, u8[] dst, out usize n) -> OsResult` (`ensures n <= dst.len`)
  - `env_copy(const u8[] name, u8[] dst, out usize n) -> OsResult` (`ensures n <= dst.len`; rejects empty names, embedded NUL, and `'='`; distinguishes `not_found` from empty values)
  - `monotonic_ns(out u64 ns) -> OsResult` (`CLOCK_MONOTONIC` / overflow-safe `QueryPerformanceCounter`)

`std.os` intentionally omits `exit(i32)` so process termination flows through
`main`'s `i32` return value, preserving `defer` cleanups and linear handle checks.

---

## Building and linking

With GNU Make (`Makefile`):

- Freestanding programs link `build/lib/librhenium_std_core.a` (interfaces in
  `build/std/ifaces/`) with no OS runtime dependency.
- Hosted programs additionally link `build/lib/librhenium_std_hosted.a` and
  `build/lib/librhenium_os_runtime.a` (`runtime/rhenium_os.c`).

Example CLI program using `std.io` and `std.os`:

```rhenium
import std.io;
import std.os;

i32 run() {
    if (os.arg_count() < 2) {
        _ = io.write_stderr_all(b"usage: cat1 <file>\n");
        return 2;
    }
    u8[1024] path_buf;
    usize plen = 0;
    match (os.arg_copy(1, path_buf, plen)) {
        .err(_) => { return 2; }
        .ok => {}
    }
    usize cap = 65_536;
    u8[cap] data else { return 1; };
    usize n = 0;
    match (io.read_file_into(path_buf[0..plen], data, n)) {
        .err(_) => { return 1; }
        .ok => {
            match (io.write_stdout_all(data[0..n])) {
                .ok => { return 0; }
                .err(_) => { return 1; }
            }
        }
    }
}

export c i32 main(i32 argc, c_char** argv) {
    unsafe {
        os.init_args(argc, argv);
    }
    return run();
}
```
