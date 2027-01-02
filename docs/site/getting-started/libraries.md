---
title: Using Rhenium Libraries
section: Get Started
---

# Using Rhenium Libraries

[rhenium-lang/libs](https://github.com/rhenium-lang/libs) ships **45 verified libraries** across **74 modules** (37 self-contained, 8 importing 1–2 sibling folders): **113,153 verification obligations** re-checked offline by the standalone proof kernel (`0 unsafe`, `0 traps`, `0` prover-trusted steps). 43 of 45 libraries have zero heap-allocator dependencies; only `zlib.deflate` v1 and `png.codec` use fallible `calloc`/`free`.

Rhenium libraries are distributed as source folders in the spirit of `stb` and [Dear ImGui](https://github.com/ocornut/imgui): copy or submodule the folders you need straight into your repository, compile them with `rheniumc` from the build system you already use, and link the resulting `.o` or `.a` into your C or C++ project.

## Why no package manager or build system

Rhenium is designed for the small, exposed parts of an existing C or C++ codebase. Adding a second package manager or build system creates friction rather than removing it:

- **Use the build system you already have.** Your project already runs on Make, CMake, Ninja, Meson, Bazel, or Buck2, with its own compiler flags, target triples, and dependency review policy. Because a Rhenium library compiles to an ordinary object file and C/C++ header with no runtime library, there is nothing for an implicit dependency resolver to fetch or manage.
- **Explicit supply-chain boundary.** A package registry with transitive dependencies and install scripts is a real supply-chain risk. Proving memory safety in your own parser leaves a gap if an implicit registry can pull unreviewed transitive code or run build-time hooks on your machine. Vendoring small, auditable source folders keeps the supply-chain boundary as explicit and minimal as the proof boundary.
- **Re-proved on your own machine.** Every time your build runs `rheniumc`, your vendored library source is re-verified locally—and can emit an offline-verifiable `.rhcert` certificate re-checked by `rhenium-verify-cert`. If a local edit breaks a bound or contract, the build stops.
- **Curated and reviewed, never an automatic open registry.** `rhenium-lang/libs` is an officially maintained, code-reviewed collection. External contributions go through human-reviewed pull requests checked by `rhenium-lang/libs` CI (`0 unsafe`, `0 traps`, offline kernel certificate replay, and differential plus adversarial tests on `x86_64` and `aarch64`)—never automatic open uploads.

## What you own when vendoring

Source vendoring is a deliberate tradeoff:

- **Compilation requires `rheniumc`.** Unlike single-header C libraries such as `stb_*.h`, Rhenium libraries are `.rhn` source folders compiled into `.o` and `.h` by `rheniumc` (a single build rule in your existing tool).
- **Updates are manual.** Record the upstream `rhenium-lang/libs` commit SHA you copied from—or track it with `git subtree` or a Git submodule—and watch repository releases when pulling fixes.
- **Preserve license notices.** Keep the root `LICENSE-APACHE`, `LICENSE-MIT`, and `THIRD_PARTY_NOTICES.md` alongside vendored folders (and `jpeg/README.ijg` when vendoring `jpeg/`).
- **Check sibling imports.** 37 of 45 libraries have zero dependencies on any other library. Eight libraries import one or two explicit sibling folders listed below.
- **Verification scope.** Verified obligations prove bounds, overflow, shifts, division, lifetimes, and stated contracts—they do not replace security review or functional testing for properties a contract does not state.

## Drop a library into your project

Take [`qoi/`](https://github.com/rhenium-lang/libs/tree/main/qoi) (a zero-allocation QOI image encoder and decoder with zero undefined object symbols):

```text
my-project/
├── src/main.c
└── third_party/rhenium-libs/
    ├── LICENSE-APACHE
    ├── LICENSE-MIT
    ├── THIRD_PARTY_NOTICES.md
    └── qoi/
        └── qoi.rhn
```

### GNU Make

```makefile
# Requires GNU Make 4.3+ for grouped targets (&:).
.DELETE_ON_ERROR:

RHENIUMC            ?= rheniumc
RHENIUM_VERIFY_CERT ?= rhenium-verify-cert
RHN_FLAGS           ?= -O2 --no-abort-alloc --verify-translation --checked-exports

build/qoi.o build/qoi.h build/qoi.rhcert build/ifaces/qoi.codec.rhi &: third_party/rhenium-libs/qoi/qoi.rhn
	@mkdir -p build/ifaces
	$(RHENIUMC) $< $(RHN_FLAGS) -I build/ifaces \
		--emit-interface=build/ifaces/qoi.codec.rhi \
		--emit-certificate=build/qoi.rhcert \
		--emit-header=build/qoi.h \
		--emit-obj=build/qoi.o
	$(RHENIUM_VERIFY_CERT) build/qoi.rhcert

app: src/main.c build/qoi.o build/qoi.h
	$(CC) -O2 -Ibuild src/main.c build/qoi.o -o app
```

### CMake

```cmake
set(RHN_QOI_SRC "${CMAKE_CURRENT_SOURCE_DIR}/third_party/rhenium-libs/qoi/qoi.rhn")
set(RHN_OUT     "${CMAKE_CURRENT_BINARY_DIR}/rhenium_qoi")

add_custom_command(
  OUTPUT  "${RHN_OUT}/qoi.o" "${RHN_OUT}/qoi.h" "${RHN_OUT}/qoi.rhcert" "${RHN_OUT}/ifaces/qoi.codec.rhi"
  COMMAND "${CMAKE_COMMAND}" -E make_directory "${RHN_OUT}/ifaces"
  COMMAND rheniumc "${RHN_QOI_SRC}" -O2 --no-abort-alloc --verify-translation --checked-exports
          -I "${RHN_OUT}/ifaces"
          "--emit-interface=${RHN_OUT}/ifaces/qoi.codec.rhi"
          "--emit-certificate=${RHN_OUT}/qoi.rhcert"
          "--emit-header=${RHN_OUT}/qoi.h"
          "--emit-obj=${RHN_OUT}/qoi.o"
  COMMAND rhenium-verify-cert "${RHN_OUT}/qoi.rhcert"
  DEPENDS "${RHN_QOI_SRC}"
  COMMENT "Verifying and compiling Rhenium qoi.codec"
  VERBATIM
)

add_library(rhenium_qoi STATIC "${RHN_OUT}/qoi.o")
set_target_properties(rhenium_qoi PROPERTIES LINKER_LANGUAGE C)
target_include_directories(rhenium_qoi PUBLIC "${RHN_OUT}")
# Link into any C or C++ target:
# target_link_libraries(my_app PRIVATE rhenium_qoi)
```

### Other build systems

Every build tool follows the same rule shape: `.rhn` (plus any imported `.rhi` interfaces) in; `.o`, `.h`, `.rhi`, and `.rhcert` out:

| Build system | Native primitive |
| --- | --- |
| **Ninja** | `rule rheniumc` with `restat = 1` emitting `$out_obj`, `$out_hdr`, `$out_rhi`, `$out_cert` |
| **Meson** | `custom_target(...)` + `declare_dependency(sources: ..., include_directories: ...)` |
| **Bazel** | `genrule` or small Starlark rule returning `CcInfo` with compiled `.o` and generated `.h` |
| **Buck2** | `genrule` or `ctx.actions.run` feeding `prebuilt_cxx_library` / `cxx_library` |

### C boundary checks (`--checked-exports`)

Passing `--checked-exports` emits a companion guarded C entry point alongside each raw `export c` symbol. The guarded entry point validates null pointers, length caps, alignment, and declared value preconditions at runtime and returns a status code instead of running the raw body. Checking memory accessibility (valid readable/writable backing storage for the supplied length) and preventing overlapping or concurrent `noalias` mutation remain the foreign C caller's responsibility; see [docs/foreign-exports.md](https://github.com/rhenium-lang/rhenium/blob/main/docs/foreign-exports.md). All `rhenium-lang/libs` build files enable `--checked-exports` by default.

## Sibling library dependencies

37 of 45 libraries are completely standalone (copy one folder, zero `-I` sibling paths). Eight libraries import one or two sibling folders; compile the dependency first so its `.rhi` interface exists, then pass `-I <sibling>/ifaces` and link the library and all required sibling archives:

| Library | Also copy | Imported module(s) |
| --- | --- | --- |
| [`archive`](https://github.com/rhenium-lang/libs/tree/main/archive) | `zlib/` | `zlib.checksum`, `zlib.inflate_v2`, `zlib.deflate_v2` |
| [`bdelta`](https://github.com/rhenium-lang/libs/tree/main/bdelta) | `hash/`, `lz4/` | `hash.xxh64`, `lz4.block` |
| [`bech32`](https://github.com/rhenium-lang/libs/tree/main/bech32) | `crypto/` | `crypto.sha256` |
| [`json_pull`](https://github.com/rhenium-lang/libs/tree/main/json_pull) | `decimal/` | `decimal.f64` |
| [`png`](https://github.com/rhenium-lang/libs/tree/main/png) | `zlib/` | `zlib.checksum`, `zlib.inflate`, `zlib.deflate` |
| [`toml`](https://github.com/rhenium-lang/libs/tree/main/toml) | `decimal/` | `decimal.f64` |
| [`vorbis`](https://github.com/rhenium-lang/libs/tree/main/vorbis) | `ogg/` | `ogg.stream` |
| [`zip`](https://github.com/rhenium-lang/libs/tree/main/zip) | `zlib/` | `zlib.checksum`, `zlib.inflate_v2` |

## Catalog of all 45 verified libraries

Browse full source, C tests, and per-module obligation counts in [rhenium-lang/libs](https://github.com/rhenium-lang/libs). Competitive codec benchmarks, compressed-size deltas, and raw runs live in [rhenium-lang/benchmarks](https://github.com/rhenium-lang/benchmarks).

### Compression, archives & binary delta

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`zlib`](https://github.com/rhenium-lang/libs/tree/main/zlib) | RFC 1950/1951 Zlib & Deflate (v1 bit-exact + v2 SIMD inflate/deflate) | — | v2: no · v1 deflate: fallible `calloc` |
| [`lz4`](https://github.com/rhenium-lang/libs/tree/main/lz4) | SIMD/SWAR LZ4 block, Frame v1.6.4, and xxHash32 | — | no |
| [`snappy`](https://github.com/rhenium-lang/libs/tree/main/snappy) | Snappy raw block & Framing Format with CRC-32C | — | no |
| [`bdelta`](https://github.com/rhenium-lang/libs/tree/main/bdelta) | Binary delta codec & Q11 adaptive range coder | `hash/`, `lz4/` | no |
| [`archive`](https://github.com/rhenium-lang/libs/tree/main/archive) | Multi-member Gzip & streaming Tar (`ustar`/PAX/GNU) with Tar-Slip checks | `zlib/` | no |
| [`zip`](https://github.com/rhenium-lang/libs/tree/main/zip) | Hardened PKWARE ZIP validator & Stored/Deflate extractor | `zlib/` | no |

### Image codecs

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`png`](https://github.com/rhenium-lang/libs/tree/main/png) | PNG encoder & decoder (15 color/depth modes, Adam7, AVX2 filters) | `zlib/` | `png.filters`: no · `png.codec`: fallible `calloc` |
| [`jpeg`](https://github.com/rhenium-lang/libs/tree/main/jpeg) | SIMD Baseline/Progressive/Arithmetic/12-bit/CMYK/streaming JPEG codec (preserve `jpeg/README.ijg`) | — | no |
| [`webp`](https://github.com/rhenium-lang/libs/tree/main/webp) | Lossless VP8L, lossy VP8, VP8X/ALPH, and animated WebP (`ANIM`) | — | no |
| [`qoi`](https://github.com/rhenium-lang/libs/tree/main/qoi) | Lossless QOI v1.0 RGB/RGBA encoder & decoder | — | no |
| [`gif`](https://github.com/rhenium-lang/libs/tree/main/gif) | Multi-frame GIF87a/89a LZW decoder with anti-bomb caps | — | no |
| [`bmp`](https://github.com/rhenium-lang/libs/tree/main/bmp) | Hardened Windows BMP v1–v5 & RLE8 decoder | — | no |

### Audio containers & codecs

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`flac`](https://github.com/rhenium-lang/libs/tree/main/flac) | RFC 9639 FLAC metadata, SIMD decoder, and adaptive L0–8 encoder | — | no |
| [`vorbis`](https://github.com/rhenium-lang/libs/tree/main/vorbis) | SIMD Ogg Vorbis I decoder (Floor 0 & 1, streaming) | `ogg/` | no |
| [`mp3`](https://github.com/rhenium-lang/libs/tree/main/mp3) | SIMD MPEG-1/2/2.5 Layer III decoder (one-shot & streaming) | — | no |
| [`ogg`](https://github.com/rhenium-lang/libs/tree/main/ogg) | RFC 3533 Ogg one-shot & chunk-streaming demuxer and writer | — | no |
| [`wav`](https://github.com/rhenium-lang/libs/tree/main/wav) | RIFF/WAVE PCM16/PCM24/F32 reader & atomic writer | — | no |

### Cryptography, PKI & hashing

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`crypto`](https://github.com/rhenium-lang/libs/tree/main/crypto) | `secret`-typed ChaCha20-Poly1305, AES-GCM, SHA-256/384/512, HMAC/HKDF, BLAKE3, X25519, Ed25519 (no independent third-party crypto audit yet) | — | no |
| [`asn1`](https://github.com/rhenium-lang/libs/tree/main/asn1) | Strict ITU-T X.690 DER cursor & RFC 5280 X.509v3 inspector | — | no |
| [`hash`](https://github.com/rhenium-lang/libs/tree/main/hash) | Castagnoli CRC-32C, xxHash64, and `secret`-typed SipHash-2-4 / 1-3 | — | no |

### Data formats & serialization

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`json`](https://github.com/rhenium-lang/libs/tree/main/json) | SIMD flat-tape RFC 8259 JSON parser & validating serializer | — | no |
| [`json_pull`](https://github.com/rhenium-lang/libs/tree/main/json_pull) | SIMD streaming JSON pull parser, NDJSON & GeoJSON bbox extractor | `decimal/` | no |
| [`cbor`](https://github.com/rhenium-lang/libs/tree/main/cbor) | RFC 8949 CBOR pull decoder, canonical/deterministic validator & encoder | — | no |
| [`protobuf`](https://github.com/rhenium-lang/libs/tree/main/protobuf) | Protobuf v2/v3 wire reader, writer & exact wire-size calculator | — | no |
| [`msgpack`](https://github.com/rhenium-lang/libs/tree/main/msgpack) | MessagePack pull decoder, validator, skipper & canonical writer | — | no |
| [`toml`](https://github.com/rhenium-lang/libs/tree/main/toml) | TOML v1.0.0 streaming pull parser, validator & unescaper | `decimal/` | no |
| [`csv`](https://github.com/rhenium-lang/libs/tree/main/csv) | SIMD RFC 4180 CSV pull parser & atomic escaping writer | — | no |
| [`ini`](https://github.com/rhenium-lang/libs/tree/main/ini) | Streaming INI / `.env` pull parser & escaping writer | — | no |

### Networking & web protocols

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`net`](https://github.com/rhenium-lang/libs/tree/main/net) | Ethernet/VLAN/ARP/IPv4/IPv6/TCP/UDP/ICMP packet parser, builder & checksum | — | no |
| [`dns`](https://github.com/rhenium-lang/libs/tree/main/dns) | RFC 1035 + EDNS0 DNS wire parser & encoder (pointer-loop proved absent) | — | no |
| [`http1`](https://github.com/rhenium-lang/libs/tree/main/http1) | Smuggling-hardened RFC 9110/9112 HTTP/1.1 & chunked decoder | — | no |
| [`hpack`](https://github.com/rhenium-lang/libs/tree/main/hpack) | RFC 7541 HTTP/2 HPACK header decoder & encoder with bomb budgets | — | no |
| [`websocket`](https://github.com/rhenium-lang/libs/tree/main/websocket) | RFC 6455 WebSocket frame codec & SIMD XOR masker | — | no |
| [`uri`](https://github.com/rhenium-lang/libs/tree/main/uri) | Strict RFC 3986 URI, IPv4/IPv6 & dot-segment normalizer | — | no |

### Text, encodings, numbers & identifiers

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`decimal`](https://github.com/rhenium-lang/libs/tree/main/decimal) | IEEE-754 binary64 decimal parser (`strtod` & strict JSON modes) | — | no |
| [`utf8`](https://github.com/rhenium-lang/libs/tree/main/utf8) | SIMD RFC 3629 UTF-8 validator, iterator & UTF-16 transcoders | — | no |
| [`regex`](https://github.com/rhenium-lang/libs/tree/main/regex) | Linear-time Thompson NFA / PikeVM regex engine (zero backtracking) | — | no |
| [`base`](https://github.com/rhenium-lang/libs/tree/main/base) | SIMD & `secret`-typed Base64, Hex, and RFC 3986 Percent-Encoding | — | no |
| [`bech32`](https://github.com/rhenium-lang/libs/tree/main/bech32) | BIP-173/350 Bech32/Bech32m, Base32/Crockford, and Base58Check | `crypto/` | no |
| [`time`](https://github.com/rhenium-lang/libs/tree/main/time) | Proleptic Gregorian civil math, RFC 3339 & HTTP-date parser/formatter | — | no |
| [`uuid`](https://github.com/rhenium-lang/libs/tree/main/uuid) | RFC 9562 UUID v1–v8 & Crockford ULID parser, builder & formatter | — | no |
| [`semver`](https://github.com/rhenium-lang/libs/tree/main/semver) | Strict SemVer 2.0.0 parser, precedence comparator & range matcher | — | no |

### Binary formats & data structures

| Library | What it does | Also copy | Heap alloc |
| --- | --- | --- | --- |
| [`elf`](https://github.com/rhenium-lang/libs/tree/main/elf) | Hardened ELF32/ELF64 (LE/BE) binary inspector & section iterators | — | no |
| [`wasm_bin`](https://github.com/rhenium-lang/libs/tree/main/wasm_bin) | Single-pass WebAssembly Core 2.0 structural binary validator | — | no |
| [`collections`](https://github.com/rhenium-lang/libs/tree/main/collections) | Caller-buffer ring buffers, bitset, Bloom filter, heaps & intrusive LRU cache | — | no |
