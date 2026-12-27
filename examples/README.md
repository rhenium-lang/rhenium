# Examples

Every executable listed below is parsed, type-checked, lowered to verified LLVM
IR, emitted as a native object, linked, and executed by
`examples_test`. The test also requires the corpus to
contain real `requires` clauses, and native emission is proof-gated rather than
running in a relaxed example mode. Focused semantic tests cover explicit loop
invariants; examples do not add proof annotations merely to satisfy a feature
quota.

All examples leave integer literals unsuffixed when a declaration, argument,
return type, or concrete operand determines the exact width. This makes the
whole corpus integration coverage for contextual typing across contracts,
indexes, shifts, lookup tables, bit masks, calls, and control flow. The sole
remaining suffixed integer literal is `7u32` in `float64(7u32)`, where the
suffix deliberately specifies the concrete source width of a cross-domain
conversion rather than repeating surrounding integer context.

| Program | Demonstrates | Expected exit |
| --- | --- | ---: |
| `gcd.rhn` | Euclidean algorithm, mutable locals, remainder | 6 |
| `fibonacci.rhn` | iterative recurrence with an explicit modular `u32` region | 55 |
| `wildcard_match.rhn` | practical `*`/`?` wildcard matcher over slices | 0 |
| `mini_regex.rhn` | recursive `.`/`*` regular-expression matcher | 0 |
| `crc32.rhn` | range-for, bitwise operations, shifts, and explicit result truncation | 38 |
| `utf8_validate.rhn` | byte classification and short-circuit bounds logic | 0 |
| `binary_search.rhn` | logarithmic search with functional `ensures`, `reads` frame, `decreases` termination, and opaque caller `assert`s | 4 |
| `fnv1a.rhn` | native-width hashing and wrapping multiplication | 0 |
| `base64_codec.rhn` | arbitrary-length strict Base64 encode/decode with tails, `u6`, `lut`, contracts, bit extraction, and hosted output | 0 |
| `parse_decimal.rhn` | checked multiply/add overflow, enum errors, and an `out` parameter | 255 |
| `n_choose_k.rhn` | user-defined ghost `spec choose_bounded`, inductive `lemma`s, `forall` loop invariants, runtime-sized arrays, and zero-runtime-overhead overflow proof | 0 |
| `gregorian_to_julian_day.rhn` | a contract-validated proleptic Gregorian date, widened calendar arithmetic, and no proof-only control flow | 0 |
| `floating_point.rhn` | all four IEEE widths, exact-width literals, arithmetic, NaN/infinity comparison, and explicit integer conversion | 0 |
| `tlv_packet.rhn` | zero-copy TLV parser using `struct` invariants, tagged `union` payload `match`, half-open sub-slices, `defer`, and linear `consume` session handles | 0 |
| `chacha20_poly1305.rhn` | constant-time RFC 8439 ChaCha20-Poly1305 AEAD using `secret` types, `secret u32x4`/`u32x8`/`u32x16` SIMD, `target_feature("avx512f")`/`target_feature("avx2")` + `cpu_has` dispatch, radix-2^64 Poly1305 (`mul_wide_u64`, `addc_u64`, branchless `ct_select`), and explicit `declassify` | 0 |

`foreign_exports.rhn` is a library rather than an executable. It demonstrates
explicit C and C++ exports, a flattened slice parameter, a C++ enum, and module
namespace mangling. `compiler_cli_test` compiles it into a
static archive and generated header, then compiles, links, and runs independent
C and C++ consumers. The same target separately exercises shared-library
generation and dynamic linking.

[`png/`](png/README.md) is a larger 5-module real-world showcase implementing a
complete RFC 1950/1951 Zlib and ISO 15948 PNG encoder/decoder (`zlib.checksum`,
`zlib.inflate`, `zlib.deflate`, `png.filters`, `png.codec`) with bidirectional
`zlib`/`libpng` cross-verification, SHA-256 byte-for-byte identity checks,
`--cfg fast_encode` compile-time mode switching, and benchmarks.

The exit values make every example independently testable. The Base64 example
also writes its encoded and decoded data with predeclared `print`, and sends a
status line to stderr with `eprint`; the test captures and checks both streams.
These byte-oriented functions lower directly to the host `write` ABI.

## Gregorian calendar design notes

`gregorian_to_julian_day` accepts Common Era years `1u32..=u32.max` and returns
the integer Julian Day Number as `u64`. Its contract rejects month zero, months
after December, day zero, and days that do not exist in the selected month.
The complete month-length and Gregorian leap-year rule is a caller obligation;
it emits no runtime check inside the conversion. The native checks cover year
1, the Gregorian reform date, an ordinary century, Unix epoch, leap days in
years divisible by 400 and by 4, and `u32.max`. Negative compilation checks
cover year zero, month zero and 13, day zero, a non-leap February 29, and April
31.

The conversion contains no proof-only branch. It uses a conditional expression
to map January and February to the end of the preceding March-based year; both
arms compute different calendar values. It then decomposes the year into
400-year eras, centuries within an era, and years within a century. A Gregorian
era has 146097 days and an ordinary century segment has 36524 days, so all leap
corrections become checked additions. Intermediates are widened before doing
calendar arithmetic, and the inferred maximum result is far below `u64.max`.

The implementation exposed several prover rough edges. The first four remain
useful targets for later relational work:

- The usual branchless `(14 - month) / 12` adjustment gives a result correlated
  with `month`, but the prover does not preserve that quotient correlation. It
  consequently cannot prove the later shifted-month subtraction.
- Naming `month > 2` as a local `bool` and selecting on that name currently
  loses the comparison fact in the conditional arms. Repeating the predicate
  in the two actual value selections retains the fact and proves `month - 3`
  without an auxiliary statement branch.
- The textbook term `year / 4 - year / 100 + year / 400` is safe, but the
  current fact domain does not order quotients that share a numerator. The era
  decomposition is an equally general mathematical formulation that needs no
  proof annotation and produces only nonnegative additive terms.
- Signed intervals remain deliberately weak. A compact API spanning
  astronomical year zero and BCE dates would therefore need proof workarounds;
  this example states the honest current boundary and supports the full
  positive `u32` year range instead.
- This work exposed and fixed two verifier hazards. Uncertified lower bounds
  from a declaration-wide return summary could incorrectly prune reachable
  caller blocks, and call-site contract checking assumed every `requires`
  expression stayed in the callee entry block. Return-summary intervals no
  longer prune callers unless the result expression is substitutable, and
  short-circuit contract CFGs are now checked from their actual reaching facts.

The calendar contract now uses the concise form
`requires day <= days_in_gregorian_month(year, month)`. The helper is pure,
total, scalar, and acyclic, so the prover caches four guarded results. A
constant call selects an exact result; a symbolic call retains the conditional
relation until normal control flow decides it. Implementing that tier exposed
and fixed four additional issues:

- Short-circuit lowering can create an acyclic edge to a numerically earlier
  block, so block IDs cannot stand in for a topological order. Summary building
  now uses a bounded Kahn traversal and rejects only real cycles.
- A nested pure helper call initially remained an opaque SSA term in its
  caller's path guard. Cached symbolic value sources now expand it without AST
  access or per-call body analysis.
- A plain `bool` used as an `if` condition was not recorded as exactly true or
  false on its outgoing edges. Those ordinary edge facts now specialize a
  conditional result after scalar assignment.
- Congruence evaluation initially re-entered interval proof through a
  conditional guard and could recurse through relation queries. Conditional
  congruences and known bits now conservatively join both arms; the
  generation-cached interval evaluator alone performs guard selection.
