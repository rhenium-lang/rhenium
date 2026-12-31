# Examples

Standalone Rhenium programs demonstrating static safety proofs, refinement types,
contracts, linear resource handling, C/C++ interoperability, and SIMD/constant-time
programming. Every executable example is self-testing: it exits with status `0`
on success and a non-zero status on failure.

## Quick start

Run these commands from the repository root with `rheniumc` and
`rhenium-verify-cert` on `PATH`:

```bash
# Type-check and prove an example without emitting a binary
rheniumc --check examples/tlv_packet.rhn

# Compile at -O2 and run
rheniumc -O2 -o /tmp/tlv_packet examples/tlv_packet.rhn
/tmp/tlv_packet

# Emit and independently verify a binary proof certificate
rheniumc --check --emit-certificate=/tmp/tlv_packet.rhcert examples/tlv_packet.rhn
rhenium-verify-cert /tmp/tlv_packet.rhcert
```

## Reading order

### Start here

- [`gcd.rhn`](gcd.rhn) — Euclidean greatest common divisor; shows mutable locals and how `while (right != 0)` statically discharges the divisor-nonzero obligation on `left % right`.
- [`parse_decimal.rhn`](parse_decimal.rhn) — Unsigned decimal `u32` parser with explicit error enums, `out` parameters, and checked overflow guards.
- [`binary_search.rhn`](binary_search.rhn) — Binary search over a sorted slice with functional `ensures` postconditions, a `reads` frame, `decreases` termination, and caller `assert`s proved from the opaque contract.

### Types and contracts

- [`gregorian_to_julian_day.rhn`](gregorian_to_julian_day.rhn) — Proleptic Gregorian calendar to Julian Day Number conversion combining refinement types (`Year`, `Month`, `Day`) with a dependent `requires day <= days_in_gregorian_month(year, month)` contract so invalid dates fail at compile time.
- [`floating_point.rhn`](floating_point.rhn) — IEEE 754 `float16`, `float32`, `float64`, and `float128` arithmetic, infinity/NaN comparisons, explicit integer-to-float conversion, and proved float-to-integer rounding (`finite(...)`).
- [`utf8_validate.rhn`](utf8_validate.rhn) — Strict RFC 3629 UTF-8 byte validator rejecting overlong encodings, UTF-16 surrogates, code points above `U+10FFFF`, and truncated sequences with statically proved slice indexing.

### Systems programming

- [`crc32.rhn`](crc32.rhn) — Bitwise IEEE 802.3 CRC-32 checksum over byte slices using range-`for` and explicit bit masks.
- [`base64_codec.rhn`](base64_codec.rhn) — Strict canonical RFC 4648 Base64 encoder and decoder showcasing `u6` sub-byte integers, compile-time `lut` tables, bit-slice extraction (`.bits[lo..hi]`), `noalias` slices, fallible runtime-sized allocation (`--no-abort-alloc`), and `print`/`eprint`.
- [`tlv_packet.rhn`](tlv_packet.rhn) — Zero-copy TLV packet parser combining `struct` invariants, tagged `union` payload `match`, half-open sub-slices, `defer`, linear `consume` session handles, and `sizeof`/`alignof` layout checks.

### C and C++ interoperability

- [`foreign_exports.rhn`](foreign_exports.rhn) — Library module (`interop.math`) exporting C (`export c`) and C++ (`export c++`) symbols, a flattened `noalias` slice parameter, and an enum lowered as `uint8_t` in C and `enum class Mode` in C++. Build a static library and generated header, then link from C11 or C++17:

```bash
rheniumc -O2 --static-library --emit-header=/tmp/foreign.h -o /tmp/libforeign.a examples/foreign_exports.rhn
```

### Advanced verification and cryptography

- [`n_choose_k.rhn`](n_choose_k.rhn) — Binomial coefficient `C(n, k)` using ghost `spec` functions, inductive `lemma`s, and `forall` loop invariants to prove exactness and overflow freedom in `u32` dynamic programming with zero runtime arithmetic or bounds checks.
- [`chacha20_poly1305.rhn`](chacha20_poly1305.rhn) — Constant-time RFC 8439 ChaCha20-Poly1305 AEAD using `secret` types, explicit `declassify`, runtime `cpu_has` dispatch across 16-block AVX-512 (`u32x16`), 8-block AVX2 (`u32x8`), and portable SIMD (`u32x4`), plus radix-2^64 Poly1305 (`mul_wide_u64`, `addc_u64`, `ct_select`).

## Larger multi-module projects

For full multi-module libraries — including an RFC 1950/1951 Zlib and ISO 15948 PNG encoder/decoder cross-verified against `zlib` and `libpng` — see [`rhenium-lang/libs`](https://github.com/rhenium-lang/libs).
