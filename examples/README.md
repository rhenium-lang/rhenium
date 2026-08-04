# Native examples

Every program in this directory is parsed, type-checked, lowered to verified
LLVM IR, emitted as a native object, linked, and executed by
`native_examples_test`. The test also requires the corpus to
contain real `requires` clauses and loop invariants, and native emission is
proof-gated rather than running in a relaxed example mode.

| Program | Demonstrates | Expected exit |
| --- | --- | ---: |
| `gcd.rhn` | Euclidean algorithm, mutable locals, remainder | 6 |
| `fibonacci.rhn` | iterative recurrence and exact `u32` arithmetic | 55 |
| `wildcard_match.rhn` | practical `*`/`?` wildcard matcher over slices | 0 |
| `mini_regex.rhn` | recursive `.`/`*` regular-expression matcher | 0 |
| `crc32.rhn` | range-for, bitwise operations, shifts, CRC-32 | 38 |
| `utf8_validate.rhn` | byte classification and short-circuit bounds logic | 0 |
| `binary_search.rhn` | logarithmic search and signed sentinel result | 4 |
| `fnv1a.rhn` | native-width hashing and wrapping multiplication | 0 |
| `base64_codec.rhn` | proof-gated one-quantum Base64 codec with `u6`, `lut`, `match`, contracts, and bit extraction | 0 |
| `parse_decimal.rhn` | enum errors, enum shorthand, and `out` parameter | 255 |

The exit values make the examples testable without introducing a language
runtime. Hosted applications may declare C ABI output functions with `extern`;
a future tiny freestanding/hosted support library will provide ergonomic
printing without reintroducing a VM.
