# C API import and `unsafe` foreign boundary

Rhenium imports C APIs through a standalone, target-aware, `libclang`-backed
interface generator (`rhenium-c-import`) and isolates raw foreign memory
operations inside explicit `unsafe { ... }` blocks. Exporting proved Rhenium
definitions to C/C++, generating headers, and building native libraries are
documented separately in [C and C++ exports](foreign-exports.md).

## Architecture

The C frontend runs once when a binding `.rhi` interface is generated, never
during ordinary `.rhn` compilation or `rhenium-lsp` updates. `rhenium-c-import`
loads `libclang` (`libclang.so` on Linux, `libclang.dylib` on macOS) dynamically via `dlopen`, keeping `rheniumc` and
`rhenium-lsp` free of any `libclang` dependency:

```text
c_api spec + headers + allowlist + target triple + sysroot + defines
                                |
                                v
                        rhenium-c-import
                                |
                    +-----------+-----------+
                    |                       |
                    v                       v
      target-stamped .rhi v7         optional companion C shim
   (opaque structs, extern unsafe,     object (--shim-obj) and
    enums, aliases, link metadata)        -l<lib> metadata
                    |
                    v
           import posix.dirent;
```

## Binding specification (`c_api`)

A `.capi` specification selects the target module name, headers, an explicit
symbol allowlist, and native link libraries or shim objects:

```text
c_api posix.dirent {
    header "<dirent.h>";
    header "dirent_shim.h";
    import DIR, opendir, closedir, dirent_next_name;
    link "c";
}
```

Generate the target-stamped `.rhi` interface with `rhenium-c-import`:

```bash
rhenium-c-import \
  --target=x86_64-unknown-linux-gnu \
  --shim-obj=build/dirent_shim.o \
  -I include \
  -o ifaces/posix.dirent.rhi \
  dirent.capi
```

Then import it like any ordinary Rhenium module:

```rhenium
import posix.dirent;
```

`rheniumc` verifies that the imported `.rhi` target triple matches the active
compilation target (rejecting cross-target mismatches), preserves link library
(`-l<lib>`) and shim object metadata from `.rhi` automatically during native
linking, and requires all calls to imported `extern unsafe` functions to appear
inside an explicit `unsafe { ... }` block.

## `unsafe` foreign boundary and types

- `unsafe { ... }`: required for raw pointer dereference (`*p`), pointer
  indexing (`p[i]`), address-of (`&x`), `raw_ptr(seq)` (extracting a raw
  pointer from a slice or array while preserving `const`), and calling
  `extern unsafe` functions. Even inside `unsafe`, `const` pointee immutability
  and checked integer arithmetic remain enforced; unknown foreign writes
  conservatively invalidate affected prover region/element facts.
- `extern struct Name;`: declares an opaque foreign record usable only behind
  pointers (`Name*` / `const Name*`). Instantiating or dereferencing an opaque
  struct by value is a compile error even inside `unsafe`.
- `null`: typed null pointer literal comparable with `==` and `!=` in safe and
  unsafe code.
- Target-correct C scalar aliases: `c_char`, `c_schar`, `c_uchar`, `c_short`,
  `c_ushort`, `c_int`, `c_uint`, `c_long`, `c_ulong`, `c_longlong`,
  `c_ulonglong`, `c_size_t`, `c_ssize_t`, and `c_void`.

## Narrow ABI subset

`rhenium-c-import` accepts:

- C integer, boolean, and IEEE floating-point scalars mapped to exact target
  widths;
- enums (preserving declared cases) and evaluated object-like integer macros;
- opaque records listed in the `import` allowlist (emitting `pub extern struct`);
- pointers (`T*`, `const T*`, `c_void*`, `const c_void*`) to scalars or
  allowlisted opaque records;
- non-variadic function declarations (emitting `pub extern unsafe` with
  `noalias` preserved from C `restrict` parameters).

The importer explicitly rejects unsupported ABI constructs instead of guessing
calling conventions:

- structs or unions passed or returned by value (wrap in a companion C shim
  compiled with the same Clang target);
- variadic or unprototyped functions;
- function-pointer callbacks;
- pointers to records omitted from the `import` allowlist;
- bitfields, vectors, and complex numbers.

## Safe wrapper pattern: POSIX directory iteration

The test suite (`c_importer_test`) validates this boundary
end to end with POSIX `opendir` / `readdir` / `closedir`:

- `<dirent.h>` exposes opaque `DIR*`, `opendir`, and `closedir`, while a small
  C shim (`dirent_shim.c`) copies `struct dirent::d_name` into a caller-owned
  buffer and distinguishes end-of-stream from error without exposing
  library-owned `struct dirent*` pointers;
- a safe Rhenium module wraps `DIR*` inside a linear `consume struct Directory`
  handle, returns a tagged `union` (`OpenDirResult`) on `null` failure,
  schedules `defer close_directory(dir);`, and keeps every `unsafe` call
  contained inside the wrapper so callers never write `unsafe` or leak file
  descriptors.

## Command-line options (`rhenium-c-import`)

- `-o PATH`, `--emit-interface=PATH`: write target-stamped `.rhi` interface.
- `--target=TRIPLE`: set Clang target triple.
- `--sysroot=DIR`: set Clang sysroot directory.
- `-I DIR`: add C header search directory.
- `-D MACRO[=VAL]`: define C preprocessor macro.
- `--shim-obj=PATH`: record a companion C shim object in `.rhi` link metadata.
- `--emit-summary`: print generated Rhenium declarations for inspection.

## References

- [Clang `libclang` C API](https://clang.llvm.org/doxygen/group__CINDEX.html)
- [Linux `readdir(3)`](https://man7.org/linux/man-pages/man3/readdir.3.html)
- [Microsoft x64 calling convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention)
