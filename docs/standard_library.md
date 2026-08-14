# Standard prelude and hosted I/O

## Specification-only functions

The prelude reserves this compile-time-only predicate:

```rhenium
bool binomial_fits(uN row, uN column, uN limit);
```

Here `uN` means one common concrete unsigned integer type through 64 bits, not
a literal source type named `uN`. The predicate is true exactly when the
mathematical binomial coefficient is no greater than `limit`, and false when
`column > row`. It is legal only inside `requires`, emits no function or
runtime work, and is represented as a formal VerificationIR operation rather
than a call recognized by source text.
Constant call sites are decided exactly with bounded two-word compiler
arithmetic; oversized coefficients fail the predicate without constructing a
large heap integer.

## Hosted byte output

Rhenium's first standard-library surface is intentionally byte-oriented. The
following functions are predeclared; source files call them without an
`extern` declaration or import:

```rhenium
isize write_stdout(const u8[] bytes);
isize write_stderr(const u8[] bytes);
void print(const u8[] text);
void eprint(const u8[] text);
```

A compatible byte array or byte-string literal converts to the slice parameter
at a call; mutable and read-only byte slices are both accepted. The complete
slice length is passed to the host, including embedded zero bytes.
`write_stdout` writes to standard output and `write_stderr` writes to standard
error. They return the host `write` result: a nonnegative byte count or a
negative error result.

`print` and `eprint` write the supplied bytes to standard output and standard
error respectively, then write one newline. Their return type is `void`.

```rhenium
i32 main() {
    print(b"hello from Rhenium");
    eprint(b"diagnostic text");

    if (write_stdout(b"no implicit newline") < 0isize) {
        return 1i32;
    }
    return 0i32;
}
```

These operations currently lower to the POSIX `write` function with file
descriptors 1 and 2. Each `write_stdout` or `write_stderr` call is one write
attempt; callers that need to recover from partial writes should inspect the
returned count. `print` and `eprint` make one attempt for the text and one for
the newline, and deliberately ignore write errors. Programs that use this
hosted surface therefore have the normal system C library dependency. Programs
that do not use it retain no Rhenium runtime dependency.

This interface is byte output, not a formatting library. `print` accepts one
byte sequence; it does not accept multiple values, `{}` placeholders, format
specifications, integers, or enums.
Floating-point formatting is likewise not yet part of the hosted surface.

The planned first numeric-formatting primitive is deliberately smaller than a
`printf`-style API: it will write a locale-independent, shortest round-tripping
representation into a caller-supplied `u8[]` and return the written length (or
an explicit destination-too-small result). It will not allocate, own a string,
or hide output. The implementation should copy the audited allocation-free
conversion core from the repository's Ryu implementation into the Rhenium
runtime, adapted to Rhenium's spelling policy for signed zero, infinity, and
NaN; Rhenium will not take a library dependency on the C++ wrapper. Binary16
can use the same integer conversion machinery with its format parameters, and
the generic path already provides the required binary128 shape. This remains a
documented next step rather than unused runtime code in the compiler today.

The identifiers `binomial_fits`, `print`, `eprint`, `write_stdout`,
`write_stderr`, and the host symbol `write` are reserved at top level. The
automatic-storage lowering also
reserves its host ABI symbols `calloc`, `free`, and `abort`; source cannot
shadow an allocator or cleanup target selected by code generation.
