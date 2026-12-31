# Compiler architecture

Rhenium is an ahead-of-time compiler. The production path is deliberately
linear and every consumer shares it:

```text
Lexer -> Parser -> TypeChecker -> VerificationIR -> IR verifier -> Prover
      -> ProofKernel (.rhcert) -> LLVMCodeGenerator (optional TranslationValidator)
      -> linker/archiver -> executable or library
```

The formatter stops after parsing and uses the token trivia plus AST. The
language server runs through the prover for diagnostics, then builds its symbol
index from that same AST and semantic model.

## Frontend

`rhenium_frontend` owns:

- source positions, spans, diagnostics, and source-file loading;
- tokenization with retained trivia;
- the AST and recursive-descent parser;
- validated integer, floating-point, and byte-literal decoding;
- exact type resolution and expression typing;
- deterministic VerificationIR lowering and structural verification;
- interval/relation proof analysis over VerificationIR;
- canonical hosted-I/O declarations.

Integer literal magnitude and suffix boundaries are decoded when the parser
creates the literal AST node. Semantic analysis consumes that compact parsed
metadata and records the contextually selected concrete type for every ideal
literal expression. VerificationIR and LLVM generation consume the semantic
value and type rather than reparsing or guessing from source spelling, so
suffix, width, and overflow rules cannot drift between passes. Floating-point
and byte literals continue to use the shared validated decoders in
`Literals.cpp`. Valid float decoding records the numeric source extent and
selected IEEE width without converting through a host C++ floating type; LLVM
parses the separator-free decimal spelling directly at the destination IR
width.

The lexer and parser use a zero-allocation streaming frontend model. `Lexer` borrows
one `std::string_view` and returns one trivially-copyable `Token` at a time.
Token spelling and leading trivia are views into that source; neither is copied
or separately allocated. Keywords come from a fixed compile-time table, not a
runtime hash map. A successful lex therefore performs no heap allocation.
Diagnostics own their messages only on an error path.

`Parser` owns the lexer plus only its current and previous tokens. It does not
retain a token vector, duplicate the source, or scan a materialized token array
for lookahead. Valid-parse allocations belong to the resulting AST: nodes,
owned identifier/literal spellings, and child collections. The formatter also
walks a streaming lexer, and the language server does not cache a second token
representation. Regression tests stream one million lines with zero lexer
allocations and verify that adding one million lines of trivia does not change
the parser's allocation count for an otherwise identical AST. The same test is
applied to runtime array extent expressions: only their expression AST nodes
allocate, regardless of intervening source size.

Top-level declarations are collected before function bodies are checked. A
single top-level namespace covers functions, globals, enums, and hosted names;
cross-kind collisions are diagnosed before LLVM sees them. Expression entries
in `SemanticModel` record their exact type, interval, resolved AST declaration
identity, lvalue state, and mutability.

Type-checked source is lowered to compact VerificationIR with dense semantic,
CFG, SSA, place, region, and provenance IDs. The standalone verifier checks
the IR before it reaches the prover. Proof terms use operation enums and child
IDs rather than formatted expression strings; symbol terms use dense
function/place identity. Lexical shadowing is unambiguous and writes
structurally invalidate dependent terms. Fact states use sparse ID-indexed
copy-on-write chunks from reusable paged arenas, with sorted inline relation
sets instead of node-allocating term maps.

Floating constants, arithmetic, comparisons, `finite(x)`, rounding intrinsics
(`trunc`, `floor`, `ceil`, `round`), and float/integer conversions have
distinct VerificationIR operation/type tags tracked by the `FloatRange` IEEE
domain. Proved rounded float-to-integer conversions lower to
`llvm.{trunc,floor,ceil,round}.f*` followed by `fptosi`/`fptoui`.

## Mandatory proof gate

`Compiler::Compile` invokes the prover only after lexing, parsing, and type
checking succeed. Code generation begins only when all three semantic flags are
true:

```text
type_checked && proof_checked && proof_complete
```

`LLVMCodeGenerator` checks this invariant independently. An embedding cannot
skip the frontend and obtain IR from an unproved model. Contracts therefore
remain compile-time facts: a `requires` clause emits no hidden branch, trap, or
assertion in the callee. The prover also establishes that ordinary arithmetic
is non-wrapping before the backend may attach LLVM no-wrap promises.

See [proofs.md](proofs.md) for the current fact domain and obligations.

## LLVM backend

`rhenium_codegen` uses the LLVM C API (LLVM 19–22). LLVM headers are resolved
by `Makefile` (`LLVM_CONFIG` / `LLVM_INCDIR`); the executable resolves the shared
library at runtime. Set `RHENIUM_LLVM_LIBRARY` to an exact library path when a
non-default installation is required.

The backend:

- creates target-specific LLVM integer, IEEE `half`/`float`/`double`/`fp128`,
  array, pointer, and function types;
- lowers slices to pointer/length argument pairs;
- passes large internal `const` struct parameters (> 16 bytes) by read-only
  pointer (`readonly noalias` when proved disjoint) at the native ABI level to
  eliminate redundant stack copies in C-style `const Foo*` ports while keeping
  value semantics in source;
- gives non-exported definitions internal linkage, preserves C export names,
  emits GCC/Clang Itanium names for C++ exports, and attaches `noalias` only
  after safe-language call sites have passed origin-disjointness checking;
- adds target ABI sign/zero-extension attributes to narrow scalar foreign
  arguments and results;
- attaches read-only parameter attributes;
- lowers scalar `out` parameters to pointers;
- lowers arrays, strings, lookup tables, enums, bit extraction, calls, and all
  structured control flow directly to LLVM;
- lowers runtime-sized automatic arrays to one `calloc`, a captured length,
  either an explicit user `else { ... }` OOM handler (zero `@abort`, with
  `nobuiltin` on `@calloc` so `-O2` preserves the OOM path) or an
  allocation-failure `abort`, and reverse-order `free` calls on every lexical
  or explicit lifetime-ending edge (interleaved with LIFO `defer` cleanups);
- emits verified DWARF debug metadata (`DICompileUnit`, `DISubprogram`,
  `DIType`, `DILocalVariable`, `DILexicalBlock`, `DILocation`) via
  `LLVMDIBuilder` when `-g` / `--debug-info` is enabled, surviving `-O2`
  inlining and passes cleanly;
- emits range-`for` as a length-driven induction loop;
- emits C-style `for` as condition/body/iteration/exit blocks, with `continue`
  targeting the iteration block and loop-initializer storage scoped through
  the exit;
- marks proved ordinary signed/unsigned arithmetic with `nsw`/`nuw` and leaves
  explicitly wrapping arithmetic unflagged;
- emits floating arithmetic and ordered comparisons without fast-math flags,
  and uses LLVM floating extend/truncate and signed/unsigned-integer-to-float
  operations only for explicit source conversions;
- casts shift counts to the left operand width after proof;
- lowers proved checked signed division directly at native width, and guards
  wrapping signed division and signed remainder on `divisor == -1` at native
  width instead of widening to `bit_width + 1`;
- verifies the module with LLVM, runs LLVM's `default<O2>` middle-end pass
  pipeline when optimization is enabled, re-verifies, and—when
  `--verify-translation` is enabled—validates pre-opt against post-`-O2` IR via
  `:rhenium_translation_validator` (structural safety invariants, formal
  Alive2 poison/UB SMT refinement checks, exact 1..128-bit differential
  interpretation, or optional external `alive-tv`) before emitting an object.

The native linker driver links `-lm` on non-Windows targets so LLVM rounding
libcalls emitted at `-O0` (`trunc`/`floor`/`ceil`/`round`) resolve cleanly
without extra flags.

`float128` arithmetic remains LLVM `fp128` all the way through object emission.
LLVM may select target instructions or compiler-runtime helper calls, and the
native compiler driver supplies those helpers while linking. Rhenium does not
currently carry a parallel software binary128 implementation. If a future
freestanding target lacks compatible helpers, the repository's `quad`
implementation is a candidate source to copy and adapt into that target
runtime; it must not become a compiler-side C++ dependency or a second set of
constant-folding semantics.

Runtime array ownership is represented in the backend's lexical scope stack,
separately from ordinary scalar locals. `return`, `break`, `continue`, and
`goto` first emit cleanups down to the destination scope. A backward jump to a
point before a declaration ends the old lifetime; reaching the declaration
again creates a fresh allocation. Expression evaluation precedes return
cleanup, so a returned scalar may be loaded from an array before its storage is
released.

No input-sized LLVM `alloca` is emitted. The language promises automatic
lifetime, not stack placement; heap lowering is the safe baseline. A future
stack-promotion pass may use a fixed entry-block slot only after proof of a
small maximum byte count. Whole-stack availability requires target probing and
call-chain/recursion summaries and is intentionally a separate resource-proof
problem.

The target implementation initializes x86 and AArch64 backends and currently
requires a 64-bit target data layout, matching the implemented `usize`/`isize`
model. With no target option it uses LLVM's host triple. `--target TRIPLE`
selects another initialized 64-bit target; object-only cross compilation does
not invoke a host linker.

## Driver and linking

The public entry point is:

```cpp
Rhenium::CompileResult
Rhenium::Compiler::Compile(
    const std::string& source,
    const Rhenium::CompileOptions& options
) const;
```

`CompileOptions` selects check-only operation, optimization, target triple,
LLVM IR output, object output, generated-header output, and a linked output kind
(`Executable`, `StaticLibrary`, or `SharedLibrary`). `CompileResult` contains
the verified IR, generated foreign header, ordered diagnostics, and explicit
header/object/linked-output status flags. The legacy `executable_linked` flag
remains true only for successful executable output.

For executable or shared output, the driver writes a private temporary PIC
object, launches a C compiler driver with `posix_spawnp`, waits for it, reports
a driver diagnostic on failure, and removes the object. Shared output adds
`-shared`. `RHENIUM_CC` overrides the linker driver. Otherwise the pinned
system Clang is preferred, followed by `/usr/bin/clang` and then `clang` on
`PATH`.

Static-library output invokes `llvm-ar rcs` (or `RHENIUM_AR`) on the private
object. It builds a temporary archive beside the destination and renames it
over the requested path only after success. This avoids retaining a stale
member from an earlier archive and avoids replacing a good archive when the
archiver fails.

Generated headers come directly from typed export declarations. C exports are
wrapped in `extern "C"` for C++ readers; C++ exports are placed into nested
module namespaces and use the same Itanium type encoder as LLVM symbol naming.
That encoder keeps module components as source views and substitution entries
as fixed-array structural records referencing the semantic types; it does not
allocate maps or per-substitution strings.
See [foreign-exports.md](foreign-exports.md) for the supported ABI types and
caller obligations.

The driver loads imported `.rhi` v6 module interfaces from `-I` /
`--module-path`, verifies target-triple compatibility and SHA-256 dependency
hashes, and propagates any recorded `-l<lib>` link libraries and companion C
shim objects automatically to the native linker. See
[c-interop.md](c-interop.md) for `rhenium-c-import`.

## Command line

```text
rheniumc [OPTIONS] INPUT.rhn [MORE.rhn|OBJ.o|LIB.a ...]
```

`INPUT.rhn` may be `-` for standard input. Important modes and options are:

- `--check`: lex, parse, type-check, and prove without LLVM work;
- `--emit-ir` / `--emit-ir=PATH`: print or write verified IR;
- `--emit-obj` / `--emit-obj=PATH`: emit an object without linking;
- `--emit-interface` / `--emit-interface=PATH`: emit a binary `.rhi` interface;
- `--emit-certificate` / `--emit-certificate=PATH`: emit a binary `.rhcert`
  proof certificate verifiable offline by `rhenium-verify-cert`;
- `--minimal-tcb` (legacy alias `--strict-kernel`): require 100% elementary kernel-verified witnesses (reject
  all fallback `DomainStep`s);
- `--emit-header` / `--emit-header=PATH`: generate a C/C++ declaration header;
- `--checked-exports`: emit defensive `<sym>_checked(...)` C-boundary wrappers
  (and declarations in `--emit-header`) validating nullability, alignment,
  slice size/address overflow, pairwise overlap, type refinements/enums/bools/invariants,
  and `requires` clauses before calling each proved `export c` kernel;
- `--static-library` / `--shared-library`: build a static or shared library;
- `-I DIR`, `--module-path=DIR`: search directory for `.rhi` interfaces;
- `-o PATH`: choose the executable or library path;
- `--target TRIPLE`: choose an LLVM target;
- `--mcpu=CPU`: choose target CPU tuning (`generic`, `native`, or an LLVM CPU
  name; `native` resolves host CPU and features automatically when targeting the
  host triple);
- `--mattr=FEATURES`: pass comma-separated LLVM target feature flags (e.g.
  `+avx2,+bmi2`);
- `--cfg NAME[=true|false]`, `-D NAME[=true|false]`: define a compile-time
  `cfg("NAME")` boolean flag (default `true` when `=value` is omitted);
- `--diagnostics=text|json`: select human-readable or JSON diagnostics;
- `--smt-solver=...`, `--smt-rlimit=N`, `--proof-cache=PATH`,
  `--proof-cache-dir=DIR`: configure Tier-2 SMT fallback, per-VC cache file,
  and persistent SHA-256 content-addressed per-function proof cache directory
  (also configurable via `RHENIUM_PROOF_CACHE`; setting `RHENIUM_PROOF_CACHE=`
  empty disables disk caching);
- `--no-abort-alloc`: forbid bare infallible `T[n] buf;` runtime arrays;
- `--max-stack-bytes=N`: enforce static call-graph worst-case stack budget;
- `--verify-translation` / `--translation-validator=builtin|alive-tv`: run
  Alive2-style pre-opt vs post-`-O2` LLVM IR translation validation;
- `-g`, `--debug-info`: emit DWARF debug information;
- `-O0` / `-O2`: select backend optimization.

Contradictory modes are rejected before the input is read. Exit status is `0`
for success, `1` for compilation/I/O failure, and `2` for invalid invocation.

All frontend diagnostics use one source-aware renderer. It prints the file,
line, column, semantic phase, source line, exact caret/underline, and notes;
terminal color is enabled only for an interactive stderr and respects
`NO_COLOR`.
