# Deferred C API import architecture

Status: import design only. C API imports are not scheduled for immediate
implementation, and none of the import syntax sketched below is currently
accepted. Exporting proved Rhenium definitions to C/C++, generating headers,
and building native libraries are implemented separately; see
[C and C++ exports](foreign-exports.md).

## Decision

Rhenium should eventually import C APIs through a target-aware, Clang-backed
interface generator. It should not grow a second C lexer, preprocessor, parser,
or ABI classifier, and it should not parse platform headers during every
Rhenium compilation or language-server update.

The importer will establish declaration and ABI compatibility. It will not
claim that an arbitrary C implementation is memory-safe. Raw imported calls
belong to an explicit trusted foreign boundary; ordinary Rhenium programs
should normally consume reviewed safe wrappers.

This work is deferred. A narrow importer can be implemented independently of
solver-backed proof, but direct safe manipulation of foreign memory depends on
the later region, provenance, and escape-analysis work.

## Current boundary

`extern` currently declares one native C ABI function manually. In the other
direction, `export c` and `export c++` publish proved Rhenium definitions. The
LLVM backend can lower scalar, pointer-shaped, slice, and scalar-`out`
parameters, while the host linker resolves symbols available from its default
environment. This is enough for small known declarations such as hosted byte
output and for host code to consume Rhenium libraries.

It is not a C header import mechanism. Rhenium currently has no:

- source-level module imports;
- named opaque or foreign record types;
- C record/union layout representation;
- nullable-pointer or owned-handle model;
- approved raw-pointer access boundary;
- target-aware C integer aliases;
- declaration-provided calling convention or link-library metadata;
- importer for macros, enum constants, inline functions, or attributes.

The driver also does not yet collect native libraries from imported modules.
Executable and shared-library links use a C compiler driver with no
module-supplied link arguments; static-library output uses an archiver.

## Proposed pipeline

The C frontend must run once when a binding artifact is built, not once per
consumer:

```text
headers + symbol allowlist + target triple + sysroot + defines
                             |
                             v
                    Clang-based C importer
                             |
                 +-----------+-----------+
                 |                       |
                 v                       v
     compact target-stamped       optional C shim object
       Rhenium interface          and native link metadata
                 |
                 v
        ordinary Rhenium import
```

The exact source and build syntax is deliberately undecided. A binding
description could conceptually select a small API:

```text
c_api posix.dirent {
    header "<dirent.h>";
    import DIR, dirent, opendir, readdir, closedir;
    link "c";
}
```

A Rhenium consumer would then use the generated module through an ordinary
import, rather than naming a host header directly:

```rhenium
import posix.dirent;
```

Keeping header paths, feature-test macros, sysroots, and native libraries in
the binding/build description makes builds reproducible and keeps application
source independent of one developer machine.

## Interface artifact

The generated interface should be a compact ID-indexed declaration table, not
a serialized C AST and not generated implementation code disguised as source.
It should contain only the selected transitive declaration closure:

- target triple, data-layout identity, sysroot identity, and importer version;
- canonical C type kind, width, signedness, size, and alignment;
- enum and evaluated integer/string constant values;
- opaque/incomplete record identity;
- record field offsets and layout only when that capability is enabled;
- function symbol name, parameter/result types, variadic status, and calling
  convention;
- relevant `const`, `restrict`, nullability, and supported access attributes;
- required native libraries, import libraries, frameworks, or companion shim;
- a content hash over headers and all preprocessing/target inputs.

The compiler must reject an interface produced for a different target or
incompatible toolchain description. The LSP should memory-map or otherwise
load the indexed artifact once, materialize declarations lazily, and share it
across translation units. A platform binding such as Win32 must not allocate a
full Rhenium AST for every imported header declaration.

Clang already provides the preprocessing, target type model, attribute
handling, and AST needed by a standalone importer. The importer should remain
a separate build tool so `rheniumc` and `rhenium-lsp` do not acquire a live
Clang frontend or perform header discovery while processing a `.rhn` file.

## Initial ABI subset

The first importer, when scheduled, should intentionally be narrow:

- C integer and Boolean scalars with target-correct widths;
- explicit C aliases such as `c_int`, `c_long`, `c_size_t`, and `c_wchar_t`;
- enums and evaluated object-like constants;
- pointers to scalar or opaque/incomplete record types;
- nonvariadic function declarations;
- symbol names, native calling conventions, and link-library metadata;
- `const`, `restrict`, and explicit nullability where the header supplies it.

The following should initially be rejected or normalized through a generated C
shim:

- records or unions passed or returned by value;
- variadic or unprototyped calls;
- bitfields, vector types, complex numbers, and target extensions;
- function-like macros and ABI-relevant static inline functions;
- callbacks whose lifetime can escape the call;
- direct foreign record-field or raw-pointer access in safe Rhenium.

Knowing a record's field offsets is not sufficient to emit every C call.
Platform ABIs may coerce, split, or indirectly pass aggregates according to
rules beyond source layout. A Clang-compiled shim is the conservative first
answer for such signatures; Rhenium must not guess.

## Safety and proof boundary

A C header normally does not state complete buffer extents, ownership,
lifetimes, alias relations, error-state behavior, or whether a returned pointer
is borrowed. Therefore an imported declaration is not automatically a safe
Rhenium declaration.

The raw foreign tier should obey these rules:

- imported functions are impure and have conservative observable/unknown
  memory effects by default;
- returned raw pointers have unknown provenance and lifetime unless a reviewed
  binding contract states otherwise;
- `restrict` may become a caller-proved `noalias` obligation;
- `const` may restrict writes through that parameter but is not a general
  purity claim;
- missing nullability, bounds, ownership, or effects remain unknown;
- contracts supplied by a binding overlay are explicit trusted axioms about
  the foreign implementation, not the result of proving its header;
- unresolved foreign memory facts never silently become permission for safe
  pointer access.

Future binding overlays may describe `requires`, `ensures`, `reads`, `writes`,
`borrows`, `returns_owned`, and `consumes`. Useful Clang attributes or Windows
SAL annotations may seed those declarations, but the generated result must be
inspectable and conservative when annotations are incomplete.

No compiler can prove an arbitrary precompiled C library memory-safe from its
header. The library, shim, and reviewed binding contract necessarily become
part of the trusted computing base. The purpose of the explicit boundary is to
keep that trust small and visible while retaining proof-gated safety in normal
Rhenium code.

## Directory iteration acceptance case

`opendir`, `readdir`, and `closedir` are a useful first acceptance case because
they require all of the important distinctions:

- `DIR` is an opaque resource handle;
- a path is a NUL-terminated C string rather than a Rhenium byte slice;
- `opendir` can fail with a null result;
- `readdir` returns library-owned record storage and null represents either end
  of the stream or an error;
- only part of `struct dirent` is portable, and its name storage cannot be
  treated as a fixed-size ordinary Rhenium array;
- the directory handle must be closed exactly once on every exit path.

The raw generated module may expose these facts only inside the trusted
foreign layer. The normal standard-library API should instead copy each name
into caller-owned storage:

```rhenium
DirectoryError open_directory(
    const u8[] path,
    out Directory directory
);

DirectoryRead next_directory_entry(
    Directory directory,
    u8[] name,
    out usize name_len
);

void close_directory(consume Directory directory);
```

This is conceptual future syntax. A small C adapter can perform C-string
conversion, inspect `dirent`, distinguish end/error, and copy the name. Local
`consume` invalidation plus structured cleanup or a future `defer` mechanism
can prevent reuse and leaks without imposing a general borrow checker. Copying
the name prevents a library-owned `dirent*` from escaping into safe code.

The same safe directory surface can use `FindFirstFileW`, `FindNextFileW`, and
`FindClose` on Windows, including explicit UTF-8/UTF-16 conversion. The raw C
modules remain platform-specific; the ordinary Rhenium wrapper need not be.

## Cross-target and Windows requirements

C imports are always target-specific. The importer must use target headers and
the target sysroot, never the build host's layouts during cross compilation.
It must preserve the C data model and Clang-selected calling convention rather
than assuming that similarly named integer types have the same width.

Windows additionally requires import-library metadata, DLL symbol spelling,
calling-convention attributes where relevant, target feature macros, and
careful handling of the `A`/`W` API families. These requirements are another
reason to use Clang and target-stamped artifacts instead of textual declaration
translation.

Runtime `dlopen`/`dlsym`, `LoadLibrary`/`GetProcAddress`, or a `libffi`-style
dynamic dispatcher are separate facilities. They should not be the normal C
import implementation: ordinary imports should remain statically typed direct
calls with no reflection runtime.

## Performance and reproducibility rules

- Never parse C headers in the Rhenium parser.
- Never invoke Clang as part of ordinary `.rhn` parsing, proving, completion, or
  hover handling.
- Require an explicit symbol allowlist; do not expose an entire platform SDK by
  default.
- Cache interfaces by all content, target, sysroot, and preprocessing inputs.
- Store names once in an interned string table and declarations in dense
  records suitable for mapped read-only access.
- Materialize Rhenium semantic entries lazily and preserve source locations
  back to the binding description and originating header.
- Build each optional shim with the same Clang target configuration used by
  the importer.
- Make target mismatch, stale interfaces, unsupported ABI constructs, and
  missing native libraries deterministic diagnostics.

## Deferred implementation sequence

No item below is an immediate work commitment. When C interop is scheduled,
the preferred order is:

1. Implement ordinary Rhenium module imports and a compact interface format.
2. Propagate module-owned native link metadata through object and executable
   production.
3. Add target-correct C scalar aliases, opaque foreign types, nullability, and
   an explicit trusted foreign-call boundary.
4. Build the standalone Clang importer and build-system `c_api` rule with selective
   imports and deterministic caching.
5. Support scalar/pointer nonvariadic calls and generate C shims for rejected
   aggregate signatures.
6. Use POSIX directory iteration as the Linux conformance test and provide a
   safe copying wrapper.
7. Add a matching Windows directory implementation and cross-target artifact
   validation.
8. Only after region/provenance work, consider direct foreign record views,
   callbacks, ownership summaries, and zero-copy borrowed data.

The narrow importer does not need to wait for solver-backed verification.
General safe pointer and record access should remain deferred until the Phase 5
memory model can express provenance, lifetime, offset, extent, and escape.

## Required validation when scheduled

- Compare imported scalar, enum, calling-convention, size, alignment, and field
  facts against a C program compiled by the same target Clang.
- Compile/link/run a Linux directory-listing example through the safe wrapper.
- Cross-compile and run the equivalent Windows wrapper where a runner exists.
- Reject target-mismatched and stale interface artifacts.
- Reject unsupported aggregate, variadic, callback, and raw-memory signatures
  instead of approximating their ABI.
- Verify that missing NUL termination, ignored nullable results, insufficient
  output buffers, repeated close, use after consume, and escaped borrowed
  records cannot enter the safe subset.
- Keep large platform-interface load and LSP completion time under explicit
  allocation, memory, and latency budgets.

## References

- [Clang LibTooling](https://releases.llvm.org/20.1.0/tools/clang/docs/LibTooling.html)
- [Linux `readdir(3)`](https://man7.org/linux/man-pages/man3/readdir.3.html)
- [Microsoft x64 calling convention](https://learn.microsoft.com/en-us/cpp/build/x64-calling-convention)
