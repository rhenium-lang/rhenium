# Executable examples

Every program in this directory is parsed, type-checked, lowered to verified
LLVM IR, emitted as a native object, linked, and executed by
`examples_test`. The test also requires the corpus to
contain real `requires` clauses, and native emission is proof-gated rather than
running in a relaxed example mode. Focused semantic tests cover explicit loop
invariants; examples do not add proof annotations merely to satisfy a feature
quota.

| Program | Demonstrates | Expected exit |
| --- | --- | ---: |
| `gcd.rhn` | Euclidean algorithm, mutable locals, remainder | 6 |
| `fibonacci.rhn` | iterative recurrence with an explicit modular `u32` region | 55 |
| `wildcard_match.rhn` | practical `*`/`?` wildcard matcher over slices | 0 |
| `mini_regex.rhn` | recursive `.`/`*` regular-expression matcher | 0 |
| `crc32.rhn` | range-for, bitwise operations, shifts, and explicit result truncation | 38 |
| `utf8_validate.rhn` | byte classification and short-circuit bounds logic | 0 |
| `binary_search.rhn` | logarithmic search and signed sentinel result | 4 |
| `fnv1a.rhn` | native-width hashing and wrapping multiplication | 0 |
| `base64_codec.rhn` | arbitrary-length strict Base64 encode/decode with tails, `u6`, `lut`, contracts, bit extraction, and hosted output | 0 |
| `parse_decimal.rhn` | checked multiply/add overflow, enum errors, and an `out` parameter | 255 |
| `n_choose_k.rhn` | complementary affine bounds from `k <= n`, C-style loops, runtime-sized arrays, reverse dynamic programming, and scoped cleanup | 0 |

The exit values make every example independently testable. The Base64 example
also writes its encoded and decoded data with predeclared `print`, and sends a
status line to stderr with `eprint`; the test captures and checks both streams.
These byte-oriented functions lower directly to the host `write` ABI.
