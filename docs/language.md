# Rhenium language specification

Status: implemented language reference for Rhenium v0.1.

This document describes the syntax and semantics accepted by `rheniumc`.

## 1. Design goals

Rhenium keeps C's direct execution model while making the properties most
often hidden by C explicit:

- every integer operation has a declared width and signedness;
- integer promotions and implicit narrowing do not exist;
- arrays own storage with a fixed or runtime-captured length, while slices are
  exactly pointer/length views;
- aliasing promises are explicit with `noalias`;
- contracts and static proofs replace implicit bounds checks;
- bit extraction is independent of byte order and object representation;
- normal compilation produces LLVM IR, native objects, and platform binaries.

Rhenium is not an ownership language. It has no general borrow checker or
standard container runtime. Runtime-sized local arrays are the one
compiler-managed owner: they have an automatic lexical lifetime and cannot be
copied. A narrow escape analysis prevents their temporary views, and other
views, from outliving automatic storage.

## 2. Source files and modules

UTF-8 source files use `.rhn`. Identifiers are currently ASCII letters, digits,
and `_`, with a non-digit first character. `//` and `/* ... */` introduce line
and block comments.

A source file may begin with a dotted module declaration:

```rhenium
module text.search.wildcard;
```

Module names identify declarations and debug information. They do not run an
initializer. Global `const` values must be compile-time values.

## 3. Declaration style

The canonical spelling puts types before names, including function results:

```rhenium
export c inline usize encoded_len(usize count)
requires count <= 3usize * (usize.max / 4usize)
{
    return ((count + 2usize) / 3usize) * 4usize;
}
```

There is no `fn` marker and no result arrow. This is intentionally more
familiar to C programmers while keeping the type separate from the declared
name. Prefix memory types and name-before-type
declarations are rejected rather than maintained as alternate spellings.

Top-level declarations are functions, structs (`struct`, linear
`consume struct`, and opaque `extern struct`), tagged unions (`union`), enums,
type aliases and refinement types (`type`), and compile-time constants. There
is no inheritance, metaclass, or runtime type object.

Built-in type spellings are reserved at top level. A function, enum, or global
therefore cannot shadow `bool`, `void`, an integer type such as `u32`, or a
floating type such as `float64`.

## 4. Integer, floating-point, and boolean types

`uN` and `iN` are unsigned and two's-complement signed integers of exactly `N`
bits, for `1 <= N <= 65535`. Examples include `u1`, `u6`, `i17`, and `u128`.
`usize` and `isize` have the target pointer width.

`bool` is a logical type with values `true` and `false`. Its LLVM
representation is `i1`, but it is not assignment-compatible with `u1`.

Integer literal suffixes select an exact type:

```rhenium
0xffu8
17i24
4096usize
```

An unsuffixed integer literal is an **ideal compile-time integer**. It has an
exact mathematical value but no machine type until a unique surrounding
context selects one. Contextual specialization is a property of literal
expressions only; it is not an integer promotion.

```rhenium
bool is_gregorian_leap_year(u32 year) {
    return year % 400 == 0 || year % 4 == 0 && year % 100 != 0;
}

u8 count = 3;           // 3 specializes to u8
count + 2;              // 2 specializes to u8; the result is u8
2 + count;              // specialization is symmetric
```

The following contexts select a type for an ideal integer expression:

- a typed global or local initializer;
- the destination of an ordinary or augmented assignment;
- a function result, argument, or explicit integer conversion;
- the concrete operand of a unary, arithmetic, bitwise, shift, or comparison
  expression;
- the concrete branch of a conditional expression; and
- an integer-only language position such as an otherwise-untyped subscript,
  bit bound, or lookup-table key, where `usize` is the canonical fallback.

Context propagates through an entire ideal expression, not merely to its root.
Consequently `return 1 + 2;`, `value + (1 + 2)`, `(1 + 2) < value`, and
`choose ? 1 : value` all use the surrounding concrete type. Every literal in
that ideal subtree must fit the selected type. The arithmetic operations then
execute in that exact type and retain their ordinary proof obligations.

If no unique concrete type exists, compilation fails instead of choosing a
default such as C's `int`:

```rhenium
void ambiguous() {
    1 + 2; // error: no context determines an integer type
}
```

A suffix is binding rather than a hint. It prevents contextual
specialization, so `u32_value + 1u64` remains an exact-type error. Likewise,
two concrete operands of different widths remain incompatible. A runtime
value of type `u8` is never silently widened or narrowed.

Converting to a non-integer type does not invent a source integer width.
Write `float64(7u32)` when converting a concrete integer, use `7.0` for a
floating literal, and use `true` rather than `bool(1)`. An ideal integer
expression passed directly to a floating-point or boolean conversion is
otherwise underconstrained and rejected.

The selected type must represent each literal. Thus `u8 byte = 255;` is
valid, while `u8 byte = 256;` and `byte + 300` are errors. Contextual
typing does not weaken checked arithmetic: `u32_value + 1` still requires a
proof that the `u32` addition cannot overflow. A negative ideal expression
requires a signed context; comparing an unsigned value with `-1` is an error,
while an unsigned comparison such as `value < 0` is diagnosed as an impossible
condition by the prover.

The current literal decoder and proof interval domain represent magnitudes up
to `u64.max`. Wider declared integer types still lower at their exact LLVM
width, but constants or proofs that require a magnitude above that limit are
rejected rather than truncated.

```rhenium
u8 narrow = 1u8;
u32 wide = 2u32;

wide = narrow;          // error
wide = u32(narrow);     // explicit and valid
narrow + wide;          // error: unequal operand types
```

There are no C integer promotions. Binary arithmetic and bitwise operators
require identical concrete operand types. A shift preserves the type of its
left operand; the shift count must be unsigned and less than that width.

Ordinary arithmetic is non-wrapping. The mathematical result of `+`, `-`, `*`,
unary `-`, and left shift must fit the result's exact declared type on every
reaching path. Signed division must exclude `MIN / -1`, and an explicit integer
or enum conversion must preserve the source value. The prover may establish
these facts from constants, exact widths, `requires`, and ordinary control-flow
conditions.
If it cannot, compilation fails before LLVM generation; Rhenium does not add a
hidden trap or overflow branch.

Intentional modular arithmetic is lexical and conspicuous:

```rhenium
u8 increment_modulo(u8 value) {
    u8 result = value;
    wrapping {
        result += 1u8;
    }
    return result;
}
```

Within `wrapping { ... }`, integer addition, subtraction, multiplication, unary
negation, left shift, their augmented forms, and value-changing integer/enum
conversions use modulo-`2^N` semantics at the destination width. Signed
`MIN / -1` also yields the declared-width modular result. Division or remainder
by zero and a shift count greater than or equal to the left operand width remain
proof errors: wrapping defines overflow, not otherwise undefined operations.
When reaching facts prove that a wrapping operation does not actually wrap,
the prover may also use its ordinary mathematical range and ordering facts.

No function call is permitted anywhere inside a wrapping block, including
hosted output and calls nested in another expression. A call could hide
arithmetic whose mode is not visible at the call site. Evaluate it before
entering the block instead. Explicit type conversions such as `u8(wide)` are
not function calls and remain available because conversion is one of the
operations whose modular intent the block expresses.

Conversion to `bool` is the always-defined test `value != 0`; conversion from
`bool` preserves its `0` or `1` value. Neither is an overflow operation.

After proof, ordinary add/subtract/multiply/negate/left-shift operations lower
with LLVM `nsw` when signed and `nuw` when unsigned; the corresponding
operations in a wrapping block carry neither promise. Right shifts and bitwise
operations already produce an exact-width value and do not need an overflow
mode.

### Floating point

Rhenium provides four IEEE 754 binary floating-point types:

| Rhenium type | LLVM type | Format |
| --- | --- | --- |
| `float16` | `half` | binary16 |
| `float32` | `float` | binary32 |
| `float64` | `double` | binary64 |
| `float128` | `fp128` | binary128 |

`float32` and `float64` are the ordinary portable computation widths.
`float16` and `float128` have the same language semantics, but their native ABI
and whether arithmetic uses hardware or compiler-runtime support are target
properties. The implemented foreign-export subset supports `float32`,
`float64`, and GCC/Clang `__float128`; it rejects `float16` until one generated
declaration spelling works consistently in both C and C++ on a supported ABI.

A bare `float8` is deliberately not a type. Eight-bit floating point has
multiple incompatible exponent/significand encodings and exceptional-value
rules. If Rhenium adds those formats, each type will name its format rather
than making `float8` target-dependent.

Floating literals are decimal and contain either a decimal point or an
exponent:

```rhenium
1.0
.5float32
6.022_140_76e23float64
1e-9float128
```

The optional suffix is the complete destination type name: `f32`, `f64`, and
`float8` are not aliases. An unsuffixed literal is an ideal floating constant.
An enclosing variable, parameter, return, conditional, unary, or binary
context specializes it to `float16`, `float32`, `float64`, or `float128`.
Without a concrete floating context it defaults to `float64`. Decimal digit
separators are accepted between digits. Hexadecimal floating literals are not
currently accepted.

Unary `+` and `-`, binary `+`, `-`, `*`, `/`, and all six comparisons operate
on floating values. Both operands must have the same exact type. There are no
implicit width changes, no implicit integer-to-float conversion, and no C
usual arithmetic conversions:

```rhenium
float32 single = 1.0;
float64 wide = 2.0float64;

wide = single;                 // error
wide = float64(single);        // explicit widening
single + wide;                 // error
single + 1u32;                 // error
wide = float64(7u32) / 2.0;    // explicit integer conversion
```

`%`, shifts, and bitwise operators are not defined for floating values.
Floating augmented assignment supports only `+=`, `-=`, `*=`, and `/=`.

Explicit conversion between floating widths uses IEEE rounding when the
destination is narrower and is exact when the destination can represent every
source value. Explicit conversion from `bool`, an integer, or an enum to a
floating type is always defined and may round.

Floating-to-integer conversion requires an explicit rounding operation
(`trunc`, `floor`, `ceil`, or `round`) nested inside the destination integer
conversion, and the prover must establish that the operand is finite and that
the rounded value fits `[Dest.min, Dest.max]`:

```rhenium
u8 unit_to_byte(float64 x)
requires finite(x) && x >= 0.0 && x <= 1.0
{
    return u8(round(x * 255.0));
}
```

Unrounded float-to-integer conversions such as `u8(x)` are rejected so rounding
direction is always explicit.

Floating arithmetic uses LLVM's ordinary IEEE operations with the default
round-to-nearest, ties-to-even mode and no fast-math flags. Signed zero,
subnormal values, infinities, and NaNs are preserved. Overflow produces an
infinity and division by zero produces an infinity or NaN; neither is an
integer-style proof error. `==`, `<`, `<=`, `>`, and `>=` are ordered, so they
are false when either operand is NaN. `!=` is true when the operands are
unordered, matching familiar C comparison behavior. A `wrapping` block does
not change floating semantics.

`finite(x)` tests whether a floating value is neither NaN nor infinite (lowered
as exact `(x - x) == 0.0`). The prover tracks an IEEE-754 interval and
finiteness abstract domain across comparisons, `finite(x)` guards, arithmetic,
widening/narrowing conversions, and `trunc`/`floor`/`ceil`/`round`, including
precision-boundary traps (such as `2147483647.0float32` rounding to `2^31`
outside `i32`).

### Type aliases, refinement types, and `must_use`

`type` declares a type alias or a prover-checked refinement (subset) type:

```rhenium
type Byte = u8;
type Month = u8 where 1..=12;
type NonEmpty = const u8[] where len > 0;
type UnitFloat = float64 where finite(self) && self >= 0.0 && self <= 1.0;
```

Refinement predicates bind `self` (and `len` for slice/array types), or use a
range shorthand (`where lo..hi` or `where lo..=hi`). The prover checks the
predicate on initialization, assignment, argument passing, and return, and
assumes it automatically on parameters and reads so invariants travel with
values instead of repeating `requires` clauses. Refined aliases serialize into
`.rhi` module interfaces when marked `pub`.

`must_use` may be attached to a non-`void` function, `type`, `struct`, `union`,
or `enum`. Discarding a `must_use` value as an expression statement is a type
error unless acknowledged explicitly with `_ = expr;` (linear `consume` values
still cannot be discarded with `_`).

## 5. Arrays, slices, and pointers

An array owns inline storage:

```rhenium
const u8[64] alphabet =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
```

For a literal extent, the length is part of the type and the object owns inline
storage. It has no constructor, allocator, header, capacity, destructor, or
reference count.

Type constructors follow the base type and apply from left to right:

```text
u8              one byte
u8[64]          array of 64 bytes
u8[]            writable slice of bytes
const u8[]      read-only slice of bytes
u8*             pointer to byte
u8*[64]         array of 64 pointers to byte
u8[64]*         pointer to an array of 64 bytes
u8[4][64]       array of 64 arrays of 4 bytes
```

Thus each suffix wraps the type already written to its left. This gives the
useful composition of C declarators without putting the declared name inside a
type grammar. For `u8[4][64] matrix`, `matrix[row][column]` has 64 rows of four
bytes each.

A final local array suffix may instead contain a runtime expression:

```rhenium
u32 n_choose_k(u32 n, u32 k) {
    if (k > n) {
        return 0u32;
    }
    u32[k] dp;
    // ...
}
```

`T[count] name;` declares a runtime-sized automatic array when `count` is
not a compile-time constant integer expression (literals and named `const`
integer expressions declare fixed-size arrays). This is an owning local object,
not a general first-class variable-length-array type. Its rules are:

- the extent is a call-free unsigned integer expression, evaluated exactly
  once at the declaration;
- the extent is captured, so `name.len` does not change if a scalar used to
  compute it is assigned later;
- the runtime suffix must be the final, outermost suffix, while its element may
  itself be a fixed array, as in `u8[4][rows]`;
- the prover must establish that `extent * sizeof(T)` fits `usize`;
- storage is zero-initialized, cannot be copied as a whole value, and is
  released automatically on fallthrough, `return`, `break`, `continue`, and
  every `goto` that ends its lexical lifetime;
- passing it to a compatible slice parameter creates only a temporary view.

The source-level guarantee is *automatic scoped storage*, not physical stack
placement. By default `T[count] name;` obtains storage with `calloc`,
terminates via `abort` if a nonempty allocation fails, and emits `free` on
every lifetime-ending control-flow edge.

To handle allocation failure explicitly without calling `abort()`, attach a
diverging `else` block:

```rhenium
i32 work(usize n)
requires n <= 4096
{
    u8[n] buf else {
        return -1;
    };
    return buf.len > 0 ? i32(buf[0]) : 0;
}
```

The `else` block must exit the enclosing scope (`return`, `break`, `continue`,
or `goto`), cannot reference the unallocated binding, runs outer `defer` and
linear cleanup checks, and is fully verified by the prover alongside the
success path (including `ensures`). Fallible declarations emit zero `@abort`
references and mark `@calloc` `nobuiltin` so `-O2` cannot assume away the OOM
handler. Passing `--no-abort-alloc` to `rheniumc` rejects any bare
infallible `T[count] name;` declaration. A zero extent is valid and remains
safe even if the host allocator returns null for it.

This avoids C VLA and raw `alloca` hazards: an input-controlled extent never
moves the native stack pointer, and a runtime-sized array contributes only its
16-byte `{ptr, len}` handle to a function's stack frame. Functions may declare
`stack_limit N` (and builds may pass `--max-stack-bytes=N`) to enforce a
conservative static worst-case call-graph stack budget in bytes. Call-graph
stack budgets propagate across module boundaries via `.rhi`
`computed_stack_bytes` and reject recursive cycles and unannotated `extern`
calls under an active budget.

Extent-expression safety and allocation byte size are separate obligations.
For example, on the current 64-bit target every successfully evaluated `u32`
extent for `u32[count]` fits the byte-size domain. If `count + 1u32` itself is
not proved non-wrapping, the compiler diagnoses that `+`; it does not add a
misleading second allocation-size diagnostic. `usize`-wide extents still need
a genuine upper bound when the element multiplication could overflow.

A slice is a non-owning view:

```text
u8[]          writable pointer and usize length
const u8[]    read-only pointer and usize length
```

At the native ABI boundary a slice parameter is flattened into pointer and
length arguments. `.len` returns its length. Passing an array to a compatible
slice is an implicit view conversion; integer conversions remain explicit.

Raw pointer types use `T*` and `const T*`, with `null` as the typed null
pointer literal and `extern struct Name;` for opaque foreign record handles.
C ABI scalar aliases (`c_char`, `c_schar`, `c_uchar`, `c_short`, `c_ushort`,
`c_int`, `c_uint`, `c_long`, `c_ulong`, `c_longlong`, `c_ulonglong`,
`c_size_t`, `c_ssize_t`, `c_void`) map to their exact target widths.

Pointer equality/inequality (`p == null`, `p != q`) is allowed in safe code,
while raw pointer dereference (`*p`), pointer indexing (`p[i]`), address-of
(`&x`), `raw_ptr(seq)`, and calls to `extern unsafe` C functions are permitted
only inside an explicit `unsafe { ... }` block. Even inside `unsafe`, `const`
pointee immutability, exact widths, and non-wrapping arithmetic remain enforced;
opaque `extern struct` values can never be dereferenced or instantiated by
value. See [c-interop.md](c-interop.md) for `rhenium-c-import` and safe
`consume` wrapper patterns.

Rhenium does not enforce Rust-style exclusive borrowing. Local view escape
analysis is deliberately narrow; constructs it cannot establish are rejected,
never silently treated as proved.

Local slices, `out T[]` parameters, slice returns, sub-slicing (`seq[start..end]`),
and slices inside `struct` and tagged `union` values are checked by lexical
lifetime/escape analysis so no view can outlive its backing array. By-value
array parameters and returns remain outside the native ABI; pass or return a
slice or struct instead.

## 6. Aliasing and parameter direction

`noalias` is an explicit promise corresponding to C `restrict` and LLVM
`noalias`:

```rhenium
usize encode(noalias const u8[] source, noalias u8[] destination)
requires destination.len >= encoded_len(source.len)
{
    // ...
}
```

The promise is made by the caller for the dynamic extent of the call. Every
safe-language call proves the annotated argument disjoint from the other
memory arguments using resolved storage origins. Distinct local owners,
distinct globals, and disjointness inherited from an enclosing `noalias`
parameter are accepted; repeated or unknown borrowed origins are compile
errors. This is local origin analysis, not an ownership or borrow discipline.
An `export` or `extern` declaration is the explicit foreign ABI boundary, and
its non-Rhenium caller must honor the promise.

`out` passes a mutable result location:

```rhenium
ParseError parse_decimal(const u8[] input, out u32 value) {
    value = 0u32;
    // ...
}
```

At the native ABI this is a pointer parameter. A call must supply a mutable
lvalue, and each `out` destination must be proved disjoint from every other
memory argument. This local rule is required because the callee may assign the
destination before using a fact reached through another formal; it is not a
general borrow discipline. Distinctness propagates when enclosing `out`
parameters are forwarded. `out` does not allocate or imply ownership.

## 7. Variables and constants

Local bindings are mutable by default and use `const` for immutable bindings:

```rhenium
const u8 tag = input[position];
usize position = 0usize;
position++;
```

`const` requires an initializer and cannot be assigned again. For pointer and
slice declarations (`const T*` and `const T[]`), `const` makes the pointee or
elements read-only while leaving the local binding rebindable, matching C.
Scalar function parameters are mutable local values, matching the C-familiar
spelling used by algorithms such as `k = min(k, n - k);`. Slice parameter
bindings remain stable views; their elements are mutable only when the slice
type is not `const`. An `out` parameter denotes the caller's mutable result
location.

Augmented assignments perform the named operation at the lvalue's exact type:
`+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, and `>>=`. Statement-only
postfix `++` and `--` increment or decrement a mutable concrete integer lvalue
by `1` (checked by default, wrapping inside `wrapping { ... }`) and are never
permitted as subexpressions.

Bitwise `&`, `^`, and `|` have higher precedence than relational and equality
comparisons, so `flags & mask == 0` parses as `(flags & mask) == 0`.
`sizeof(T)` and `alignof(T)` evaluate at compile time to exact `usize` byte
sizes and alignments.

Expression statements must contain a side-effecting call; pure no-op
expressions such as `a * b;` are rejected. There is no operand stack whose
residual value can affect later control flow.

## 8. Functions and control flow

Functions use braces and semicolon-terminated simple statements:

```rhenium
u64 gcd(u64 first, u64 second) {
    u64 left = first;
    u64 right = second;
    while (right != 0u64) {
        const u64 remainder = left % right;
        left = right;
        right = remainder;
    }
    return left;
}
```

Supported structured control flow is `if`/`else`, `while`, C-style `for`,
slice/array range-`for`, `break`, `continue`, and `return`. Function-local
labels and explicit `goto` are also available for low-level state machines and
cleanup paths:

Every evaluated boolean term in an `if`, `while`, conditional expression, or
`requires` clause must be possible under the reaching proof facts. A term that
the prover establishes is always false is a compile-time error, even when it is
one side of a larger `&&` or `||`. Short-circuited terms that cannot execute are
not diagnosed. In particular, `k < 0` is an error when `k` is `u32`; remove the
impossible test rather than using it as unsigned input validation.

Contract relations participate in the same check. After `requires k <= n`, an
`if (k > n)` condition is contradictory and therefore an error; it is not a
runtime validation path because the function may only be called when `k <= n`
has already been established.

`requires` clauses are evaluated in source order. A clause is an error when it
is already implied by the parameter types and preceding clauses. For example,
after `requires k <= n` and `requires n < u32.max`, another
`requires k < u32.max` is redundant. Ordered unsigned subtraction preserves
the corresponding range fact, so those first two clauses also prove that
`n - k + 1u32` cannot overflow.

```rhenium
retry:
attempt += 1u32;
if (attempt < limit) {
    goto retry;
}
goto finished;

finished:
return attempt;
```

A label is in a namespace separate from variables and must be unique within
its function. In the current safe subset, labels are direct children of the
function body: a jump may leave structured control flow, but it cannot enter a
nested block. A forward jump may not cross a local declaration, so no path can
bypass initialization. Backward jumps are permitted and re-execute any
declarations following the target in the ordinary way. If a backward or
outward jump ends a runtime-array lifetime, LLVM lowering releases that array
before branching.

Every targeted label lowers to a distinct VerificationIR block. The prover
joins all fallthrough and `goto` predecessors and iterates backward edges to a
fixed point before checking obligations. Delayed widening ensures convergence;
exhausting the proof budget marks verification unsupported and stops
compilation.

```rhenium
for (u8 byte in input) {
    checksum += u32(byte);
}
```

This lowers to a pointer/end or pointer/length induction loop. It never creates
an iterator object and cannot be affected by a discarded call result.

The C-style form uses Rhenium statements and declaration syntax inside the
familiar three-clause header:

```rhenium
for (usize index = 0usize; index < output.len; index++) {
    output[index] = 0u8;
}
```

The initializer may be empty, a local declaration, an assignment, or
an expression statement. The Boolean condition and iteration statement are
also optional, so `for (;;) { ... }` is an unconditional loop. An initializer
binding is scoped over all three clauses and the body. The iteration clause is
an assignment or expression statement without a trailing semicolon. `continue`
executes that clause before testing the condition again; `break` skips it.

As with `while`, the condition is a proof fact on the body edge. Ordinary
VerificationIR store transfer retains an incoming upper bound for an unsigned
induction place when the assigned value proves the same bound, as with
`index -= 1` or `index = index - 1`. This derives descending-loop bounds
without restating them as an `invariant`. An increasing, potentially wrapping,
or opaque write invalidates every dependent fact.

For a loop with one static backedge, the prover can additionally infer paired
positive fixed-step recurrences that start at zero. It combines the resulting
affine ratio, quotient, and congruence facts with contracts and loop conditions,
then narrows after widening. Conditional, inconsistent, wrapping, or
multiple-backedge updates are not guessed; use a genuinely additional
`invariant` when ordinary facts are insufficient.

An ordinary conditional contributes facts on both control-flow edges. When one
edge terminates, the opposite fact remains available afterward:

```rhenium
if (position >= input.len) {
    return ParseError.end_of_input;
}

const u8 byte = input[position];
```

Here the only path reaching the index has `position < input.len`. There is no
separate proof-only branch statement; proof facts follow the same `if` edges
that determine execution.

`extern` declares a native C ABI function and has no body. Exported definitions
select their foreign linkage explicitly:

```rhenium
export c u32 c_add(u32 left, u32 right) {
    wrapping { return left + right; }
}

export c++ u64 add(u32 left, u32 right) {
    return u64(left) + u64(right);
}
```

Bare `export` is shorthand for `export c`. C linkage preserves
the source symbol. C++ linkage uses the GCC/Clang Itanium ABI and maps a module
such as `interop.math` to the nested namespace `interop::math`. The compiler
can emit a joint C/C++ header and build static or shared libraries; see
[C and C++ exports](foreign-exports.md). Foreign callers of `export c` and
`export c++` functions must not pass uninitialized scalar values and must
initialize the storage behind every `out` parameter.

`inline` requests aggressive inlining, `noinline` suppresses inlining, `cold`
marks an unlikely path, and `nounroll` disables both loop unrolling and
auto-vectorization on a loop without changing semantics.

## 9. Contracts and proofs

`requires` is a caller obligation and a callee entry fact:

```rhenium
u8 first(const u8[] input)
requires input.len > 0
{
    return input[0usize];
}
```

It emits no conditional branch, trap, exception, or error return inside
`first`. Every call must establish the substituted condition. An explicit
runtime decision uses `if` before the call.

The prover owns obligations for:

- array and slice indexes and half-open sub-slice bounds;
- runtime-array allocation-size arithmetic;
- non-wrapping integer arithmetic and value-preserving conversions;
- nonzero division and remainder, plus signed division overflow;
- shift counts;
- called-function `requires` contracts, `ensures` postconditions (with
  contextual `result` and `old(...)`), and inline `assert` checkpoints;
- `modifies` / `reads` frame conditions;
- `decreases` termination measures on loops and direct recursion;
- `struct` invariants, refinement `where` predicates, and multi-clause loop
  invariants (including bounded `forall` quantifiers);
- IEEE floating-point finiteness (`finite(x)`) and rounded float-to-integer
  conversions (`trunc`, `floor`, `ceil`, `round`);
- fallible runtime-array OOM and success paths (`T[n] buf else { ... };`) and
  static call-graph stack budgets (`stack_limit N`, `--max-stack-bytes=N`);
- local view escape and linear `consume` handle ownership.

The language treats an unproved safety or specification obligation as
ill-formed. `rheniumc` always reports it as an error and returns before LLVM
generation. The LLVM backend independently checks that both type checking and
proof analysis completed, so an embedding cannot bypass the rule by calling
codegen directly. There is no relaxed proof option in either the command-line
or embedding API.

### Functional specifications: `ensures`, `old`, `modifies`, `reads`, `decreases`

Functions can declare postconditions, memory frames, and termination measures:

```rhenium
isize binary_search(const u8[] values, u8 needle)
requires values.len <= usize(isize.max)
ensures result >= -1
ensures result < isize(values.len)
ensures result < 0 || values[usize(result)] == needle
reads values
{
    usize first = 0;
    usize last = values.len;
    while (first < last)
    invariant first <= last && last <= values.len
    decreases last - first
    {
        // ...
    }
    return -1;
}
```

- `ensures` is checked on every return path and assumed at call sites. Inside
  `ensures`, `result` names the return value (for non-`void` functions) and
  `old(expr)` refers to the entry-state value of an `out` parameter or mutable
  location.
- **Opaque-by-default contracts**: when a function declares `ensures` (or is
  imported from another module via `.rhi`), callers verify strictly against its
  declared `requires`/`ensures`/`modifies` contract and never depend on its
  implementation body.
- `modifies p1, p2` (or `modifies;` for none) restricts which writable slice,
  pointer, or `out` parameters a function may mutate, letting callers preserve
  facts across unmodified slices. `reads p1, g1` (or `reads;` for none)
  similarly bounds read dependencies.
- `decreases expr` requires an integer measure that is non-negative at entry
  and strictly smaller on every loop iteration or recursive call.
- `assert expr;` is a compile-time proof checkpoint checked against reaching
  facts and erased completely before LLVM emission.

### Pure ghost `spec` functions, `lemma`s, and bounded `forall`

Programs express mathematical specifications directly in Rhenium without
hardcoded compiler intrinsics:

- `spec T name(...)` declares a pure, read-only, compile-time-only ghost
  function usable inside contracts, invariants, `assert`s, `lemma`s, and other
  `spec`s. Constant calls evaluate directly; symbolic calls unfold through
  cached summaries and checked lemmas.
- `lemma name(...) requires ... ensures ... { ... }` declares a verified proof
  helper whose body is checked at compile time and whose `ensures` is assumed
  at lemma call sites. Both `spec` and `lemma` declarations emit zero LLVM IR
  or runtime code.
- `forall (T v in lo..hi) pred` and `forall (T v in lo..=hi) pred` express
  bounded universal quantifiers over integer ranges in contracts, loop
  invariants, and `assert`s.

Loops accept multiple `invariant` clauses and an optional `decreases` clause:

```rhenium
for (u32 j = 0; j <= limit; j += 1)
invariant j <= limit + 1
invariant forall (u32 c in 0..j) dp[c] == choose_bounded(row, c, cap)
decreases limit + 1 - j
{
    // ...
}
```

Each invariant is checked at entry and on every back edge (`continue` and
fallthrough), then assumed in the body. Invariants are proof-only and emit no
runtime checks.

### Modules, visibility (`pub`), `import`, and `.rhi` interfaces

A file may begin with `module a.b;` followed by `import` declarations:

```rhenium
module demo.app;

import math.bounds;        // binds alias `bounds`
import core.util as u;     // binds explicit alias `u`
```

- Top-level declarations are module-private by default. Prefixing a function,
  `spec`, `lemma`, `type`, `struct`, `consume struct`, `union`, `enum`, or
  `const` global with `pub` exports it into the module's binary `.rhi` interface
  (orthogonal to foreign `export c` / `export c++`). Public signatures cannot
  expose private types.
- Imported types and symbols are referenced qualified as `alias.Type`,
  `alias.fn(...)`, `alias.Enum.Case`, `alias.Union.Variant(...)`, and
  `alias.global`.
- `rheniumc --emit-interface[=PATH]` emits a compact binary `.rhi` v7 file
  containing only public signatures, layouts, contracts, `target_feature`
  metadata, `spec` bodies, and a SHA-256 contract hash plus dependency hashes
  and full payload SHA-256 checksum. Editing private items or runtime function
  bodies preserves the contract hash, and downstream modules verify purely
  against `.rhi` contracts without re-proving imported modules.
- Consumers pass `-I <dir>` / `--module-path <dir>` for separate compilation
  and link `.o`/`.a` inputs, or pass multiple `.rhn` files directly to
  `rheniumc` (which topologically sorts dependencies, rejects import cycles,
  stages `.rhi` interfaces, and links the result).

## 10. Enums

Enums have an explicit integer representation:

```rhenium
enum DecodeError: u8 {
    none,
    invalid_byte,
    invalid_padding,
}
```

Cases may be written `DecodeError.invalid_byte`. In a context that expects the
enum, `.invalid_byte` is sufficient. An enum does not implicitly convert to its
underlying integer; use an explicit conversion. Enums are closed: conversion to
an enum must prove that the result is one of its declared cases. A wrapping
conversion may truncate to the enum's representation width, but the resulting
bit pattern must still name a case.

An explicit case value must be a single integer literal whose value fits the
underlying representation. An unsuffixed value is specialized by that enum
context; when a suffix is present, it must match the underlying representation
exactly. Omitted values increment from the previous case, and overflow is a
compile error.

## 11. Bit operations

`value.bits[A..B]` extracts the half-open bit interval `[A, B)`. Bounds are
compile-time values and must fit within the source width. The result is an
unsigned integer of width `B - A`:

```rhenium
const u8 byte = header.bits[8..16];
```

Extraction is endian-independent and lowers to logical shift and truncation.
It does not inspect object representation or type-pun through a union.

### First-class portable SIMD, portable assembly, runtime CPU dispatch, and `secret` types

Rhenium provides first-class verified primitives for portable vectorization,
low-level bit/carry/CLMUL arithmetic, runtime ISA multi-versioning, and
constant-time cryptography—all usable outside `unsafe { ... }` blocks and
lowering to native x86-64 (SSE2/SSSE3/AVX2/AVX-512/PCLMULQDQ/BMI2) and
AArch64 (NEON/PMULL/SHA2/RBIT) hardware instructions, with portable scalar and
vector expansions on other LLVM targets such as RISC-V RV64 (floating-point
builtins without a baseline hardware instruction, such as `vfma` without FMA,
may lower to standard `libm` calls like `fmaf`):

- **Fixed-width SIMD vectors and masks**: `{u8,i8}x{8,16,32,64}`,
  `{u16,i16}x{4,8,16,32}`, `{u32,i32,f32}x{2,4,8,16}`, `{u64,i64,f64}x{2,4,8}`,
  and `mask2`..`mask64`. Vectors support splats (`u8x16(0)`), compound literals
  (`u32x4{ 1, 2, 3, 4 }`), `.lanes`, bounds-proved lane indexing `v[i]`,
  checked/wrapping arithmetic, shifts, comparisons producing masks, and
  verified builtins:
  - Memory: `vload`, `vload_bytes`, `vload_partial`, `vstore`, `vstore_bytes`,
    `vstore_stream` (`!nontemporal`), `vstore_partial`.
  - Arithmetic/DSP: `vadd_sat`, `vsub_sat`, `vmin`, `vmax`, `vabs`, `vabs_diff`,
    `vavg` (truncating `(a+b)>>1`), `vavg_round`, `vfma`.
  - Conversions & packing: `vcast` (integer-to-integer and integer-to-float;
    float-to-integer `vcast` is rejected in all arithmetic modes including
    `wrapping` until per-lane finite range proofs exist), `vwiden_lo`,
    `vwiden_hi`, `vnarrow_sat`, `vnarrow_trunc`, `vbitcast`.
  - Masks & shuffles: `vselect`, `vmovemask`, `vany`, `vall`, `vmask_first`,
    `vmask_from_bits`, `vshuffle` (compile-time verified indices), `vpshufb`,
    `vzip_lo/hi`, `vunzip_lo/hi`, `vshift_lanes_left/right`.
  - Reductions & dot products: `vhsum`, `vhsum_wide`, `vhmin`, `vhmax`, `vsad`,
    `vdot_i16`, `vdot_u8_i8`, `vdot_u8_u8`, plus `simd_mismatch_u8x16`.
- **Portable assembly builtins**:
  - Carry-chain & wide multiply: `addc_u32/64`, `subb_u32/64` (masks `carry_in`
    to its low bit `carry_in & 1` and produces an exact `[0, 1]` carry/borrow-out),
    `mul_wide_u32/u64/i64`, `umulh_u64`, `smulh_i64`.
  - Bit manipulation & GF(2): `rotl32/64`, `rotr32/64`, `ctz32/64`, `clz32/64`,
    `popcnt32/64`, `bswap16/32/64`, `bitreverse32/64`, `pext32/64`, `pdep32/64`,
    `bzhi32/64` (clears bits at positions `>= (idx & 0xff)`, returning the input
    unchanged when `(idx & 0xff) >= width`), `clmul_u64`, `clmul_u64x2`.
  - Unaligned endian memory, constant-time select & cache hints:
    `load_le16/32/64`, `store_le16/32/64`, `load_be16/32/64`, `store_be16/32/64`,
    `ct_select`, `prefetch_read`, `prefetch_write`.
- **Verified runtime CPU feature dispatch**: functions annotated with
  `target_feature("avx2,pclmul")`, `target_feature("avx512f")`, or
  `target_feature("pmull")` receive per-function LLVM `"target-features"`.
  When any annotated feature is absent from the compilation baseline
  (`--mcpu`/`--mattr`), non-`inline` callees receive an LLVM `noinline` barrier
  so a single `--mcpu=generic` binary can dispatch safely at runtime via
  `cpu_has("...")` (cached x86-64 `cpuid`+`xgetbv` or AArch64
  `getauxval(AT_HWCAP)`) without hoisting unsupported instructions across the
  guard; when the baseline target already enables every annotated feature,
  `noinline` is omitted so LLVM can inline freely. Calling a `target_feature`
  function without a dominating `cpu_has(...)` guard or matching caller
  annotation is a compile error; cross-architecture `cpu_has` checks fold to
  `false` at codegen.
- **Constant-time `secret` type qualifier**: qualifying integers, booleans,
  integer vectors, masks, enums, structs, unions, arrays, or slice elements
  with `secret` statically rejects secret-dependent branches (`if`, `while`,
  `for`, `match`, `?:`, `&&`, `||`), secret memory/lane indices, `/` and `%`,
  and secret shift/rotate counts. The compiler also rejects `secret` masks for
  `pext32/64` and `pdep32/64`, which have variable latency on AMD Zen 1 and
  Zen 2, and `secret` bit indices for `bzhi32/64`, whose portable
  implementations may select on the index. These operations accept `secret`
  source values when the mask or index is public. Implicit conversion from a
  `secret` type to a public type is prohibited. Use bitwise `&`/`|` on
  `secret bool`, branchless masked `ct_select`
  (protected by an LLVM inline-asm optimizer barrier), `vselect`, `vpshufb`,
  and explicit `declassify(...)` at intentional public outputs.

### Compile-time feature flags (`cfg`)

`cfg("NAME")` evaluates to a compile-time `bool` configured via
`--cfg NAME[=true|false]` or `-D NAME[=true|false]` (default `false` when
unset). The compile-time boolean value propagates through `const bool`
declarations, `!`, `&&`, `||`, and `?:`. Both branches of an `if` controlled by
a compile-time boolean are type-checked, while the untaken branch is pruned
before `VerificationIR` proving and LLVM IR emission so disabled paths incur
zero proof or runtime overhead.

## 12. Compile-time lookup tables

The specified lookup-table expression is:

```rhenium
const u8[256] inverse = lut(default = 0x80u8) {
    b'A'..=b'Z' => 0u8..=25u8;
    b'a'..=b'z' => 26u8..=51u8;
    b'0'..=b'9' => 52u8..=61u8;
    b'+' => 62u8;
    b'/' => 63u8;
};
```

`lut` is a compile-time array constructor. Keys may be scalar constants or
inclusive or half-open ranges; a ranged value must have the same cardinality.
Duplicate and out-of-range keys are compile errors. The required default fills
every unlisted key. The result is an ordinary static array with no
initialization function, hashing, or runtime work.

## 13. Matching

Exhaustive value selection uses `match`, with C-familiar braced arms:

```rhenium
match (remaining) {
    0usize => { return written; }
    1usize => { /* ... */ }
    2usize => { /* ... */ }
}
```

An enum match must be exhaustive unless `_` is present. Integer matches require
`_` unless static range analysis proves the listed patterns exhaustive. Match
lowering is direct control flow and does not allocate. A matched scalar or
range also refines the prover facts within its arm.

## 14. Runtime and undefined behavior boundary

Rhenium lowers directly to LLVM IR and native objects. It has no dynamic value
runtime, exceptions, reference counting, or implicit bounds checks. A program
that does not use runtime-sized automatic arrays has no allocator requirement;
bare `T[n] buf;` uses host `calloc`, `free`, and `abort`, while fallible
`T[n] buf else { ... };` uses only `calloc` and `free` (with zero `@abort`).
Hosted programs can declare C ABI functions with `extern` / `extern unsafe` or
import target-stamped C API `.rhi` interfaces produced by `rhenium-c-import`.

Hosted builds also predeclare four byte-oriented output functions:

```rhenium
isize write_stdout(const u8[] bytes);
isize write_stderr(const u8[] bytes);
void print(const u8[] text);
void eprint(const u8[] text);
```

The write functions return the host byte count; `print` and `eprint` append one
newline. They lower directly to the system `write` ABI without an allocator or
dynamic formatting model. Formatting arguments and placeholders are outside
the current standard-library surface. See
[Standard library and hosted I/O](standard-library.md).

Foreign callers that violate exported `noalias` or `out`-disjointness promises,
or that pass uninitialized scalar arguments or uninitialized `out` storage,
are outside safe-language semantics; Rhenium-to-Rhenium calls are checked.
Escaped dead views, unproved out-of-bounds accesses, raw-pointer accesses
without an approved boundary, and all other unresolved safe-language
obligations prevent LLVM emission. The compiler does not silently insert a
bounds check or emit an unchecked GEP.

## 15. Supported surface and deliberate restrictions

Implemented and tested end to end:

- modules, `import a.b [as alias];`, `pub` visibility, compact binary `.rhi` v7
  module interfaces with SHA-256 contract and dependency hashing, and
  topologically sorted multi-file compilation/linking;
- global constants, `struct` (with `const` fields and checked `invariant`s),
  linear `consume struct`, opaque `extern struct`, tagged `union`, enum,
  type aliases and `where` refinement types, `must_use` + `_ = expr;`,
  function, ghost `spec`, checked `lemma`, `extern` / `extern unsafe`,
  C-export, and Itanium C++-export declarations;
- exact-width integers through `u65535`/`i65535`, `usize`, `isize`, C scalar
  aliases (`c_int`, `c_size_t`, etc.), signed `.min`/`.max` constants,
  signed+unsigned 128-bit prover intervals, IEEE `float16`/`float32`/`float64`/
  `float128` with `finite(x)` and proved rounded float-to-int conversions, and
  `bool`;
- fixed and runtime-sized automatic arrays (including fallible
  `T[n] buf else { ... };` and `--no-abort-alloc`), static call-graph stack
  budgets (`stack_limit N` and `--max-stack-bytes=N`), local/returned/aggregate
  slices, half-open sub-slices (`seq[start..end]`) with lexical lifetime/escape
  proofs, `noalias`, `out`, and linear `consume` parameters;
- explicit `unsafe { ... }` blocks quarantining raw pointer operations (`*p`,
  `p[i]`, `&x`, `raw_ptr`, pointer arithmetic) and `extern unsafe` C calls
  (raw pointer types `T*` and comparisons with `null` remain permitted outside
  `unsafe`), paired with standalone
  `rhenium-c-import` target-stamped `.rhi` bindings;
- local mutable and `const` declarations, contextual and typed compound
  literals (`{ .x = 1 }` / `Point{ ... }`), all augmented assignments,
  statement-only `++`/`--`, `sizeof`/`alignof`, expressions and calls;
- `if`, `while`, C-style `for`, range-`for`, exhaustive value and tagged-union
  payload `match`, `defer` (LIFO scope cleanup), `assert` proof checkpoints,
  `break`, `continue`, function-local `goto`/labels, lexical `wrapping` blocks,
  and return;
- modular `requires`, `ensures` (with `result` and `old(...)`),
  `modifies`/`reads` frame clauses, `decreases` termination measures, bounded
  `forall` quantifiers, struct `invariant`s, multi-clause loop invariants,
  opaque-by-default contract calls, parallel per-function verification, and
  mandatory proof diagnostics;
- `.len`, enum/union shorthand, `bits[A..B]`, verified portable wide/bit/SIMD
  intrinsics (`load_le*`, `store_le*`, `ctz*`, `clz*`, `bswap*`,
  `bitreverse*`, `pext*`, `pdep*`, `bzhi*`, `simd_mismatch_u8x16`),
  compile-time `cfg("NAME")` flags, and compile-time `lut` arrays;
- hosted stdout/stderr byte writes and newline-appending `print`/`eprint`;
- LLVM IR verification, `-O2` optimization pipeline, target CPU/feature
  selection (`--mcpu`, `--mattr`), DWARF debug info (`-g`), object emission,
  native linking, formatter, and async incremental LSP.

By-value array parameters/results remain outside the native ABI, and raw
pointer operations are rejected outside `unsafe { ... }`. The prover rejects
obligations outside its documented domain instead of emitting unchecked code.
See [c-interop.md](c-interop.md) for the standalone Clang-backed C API importer
and safe wrapper boundary.
