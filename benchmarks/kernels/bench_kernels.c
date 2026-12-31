// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room C11 vs. Rhenium microkernel benchmark harness.
//
// Verifies bit-exact output parity against independent reference oracles before timing,
// runs balanced randomized-order blocks across Clang, Rhenium, GCC, and an identical
// Clang A/A control, and reports medians, throughput/latency, and block-bootstrap 95% CIs.

#define _POSIX_C_SOURCE 200809L

#include <inttypes.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

// Auto-generated Rhenium C ABI headers (compile-checked against actual exported signatures).
#include "adler32_scalar.h"
#include "base64_decode.h"
#include "binary_search.h"
#include "crc32_scalar.h"
#include "png_paeth_unfilter.h"
#include "utf8_validate.h"

// Matching C11 declarations for Clang, Clang A/A control, and GCC separate translation units.
#define DECLARE_KERNEL_SET(P)                                                                      \
    extern uint32_t P##crc32_scalar(const uint8_t *src, size_t n);                                 \
    extern uint32_t P##adler32_scalar(const uint8_t *src, size_t n);                               \
    extern size_t P##png_paeth_unfilter(                                                           \
        const uint8_t *filtered, size_t filtered_n,                                                \
        const uint8_t *previous, size_t previous_n,                                                \
        uint8_t *dst, size_t dst_n                                                                 \
    );                                                                                             \
    extern size_t P##base64_decode(const uint8_t *src, size_t n, uint8_t *dst, size_t capacity);   \
    extern uint32_t P##utf8_validate(const uint8_t *src, size_t n);                                \
    extern size_t P##binary_search(const uint64_t *values, size_t n, uint64_t key);

DECLARE_KERNEL_SET(c_clang_)
DECLARE_KERNEL_SET(c_aa_)
DECLARE_KERNEL_SET(c_gcc_)

static volatile uint64_t g_bench_sink = 0;

// ---------------------------------------------------------------------------
// Deterministic SplitMix64 PRNG (published seed: 0x5248454E49554D31 = "RHENIUM1")
// ---------------------------------------------------------------------------

static const uint64_t kBenchSeed = UINT64_C(0x5248454E49554D31);

static uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9e3779b97f4a7c15));
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static void fill_random_bytes(uint8_t *buf, size_t n, uint64_t seed) {
    uint64_t st = seed;
    size_t i = 0;
    while (i + 8 <= n) {
        uint64_t v = splitmix64_next(&st);
        for (size_t b = 0; b < 8; ++b) {
            buf[i + b] = (uint8_t)(v >> (b * 8));
        }
        i += 8;
    }
    if (i < n) {
        uint64_t v = splitmix64_next(&st);
        for (size_t b = 0; i < n; ++i, ++b) {
            buf[i] = (uint8_t)(v >> (b * 8));
        }
    }
}

static void *alloc_aligned64(size_t bytes) {
    void *ptr = NULL;
    size_t sz = bytes == 0 ? 64 : bytes;
    if (posix_memalign(&ptr, 64, sz) != 0 || !ptr) {
        fprintf(stderr, "FATAL: posix_memalign(%zu) failed\n", sz);
        exit(2);
    }
    memset(ptr, 0, sz);
    return ptr;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC_RAW, &ts) != 0) {
        perror("clock_gettime(CLOCK_MONOTONIC_RAW)");
        exit(2);
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

// ---------------------------------------------------------------------------
// Independent Clean-Room Reference Oracles (used ONLY outside timed regions)
// ---------------------------------------------------------------------------

static uint32_t ref_crc32_bitwise(const uint8_t *src, size_t n) {
    uint32_t crc = 0xffffffffu;
    for (size_t i = 0; i < n; ++i) {
        crc ^= (uint32_t)src[i];
        for (int bit = 0; bit < 8; ++bit) {
            crc = (crc & 1u) ? ((crc >> 1) ^ 0xedb88320u) : (crc >> 1);
        }
    }
    return ~crc;
}

static uint32_t ref_adler32_simple(const uint8_t *src, size_t n) {
    uint32_t s1 = 1u;
    uint32_t s2 = 0u;
    for (size_t i = 0; i < n; ++i) {
        s1 = (s1 + src[i]) % 65521u;
        s2 = (s2 + s1) % 65521u;
    }
    return (s2 << 16) | s1;
}

static uint8_t ref_paeth_pred(uint8_t a8, uint8_t b8, uint8_t c8) {
    int a = (int)a8;
    int b = (int)b8;
    int c = (int)c8;
    int p = a + b - c;
    int pa = abs(p - a);
    int pb = abs(p - b);
    int pc = abs(p - c);
    if (pa <= pb && pa <= pc) return a8;
    if (pb <= pc) return b8;
    return c8;
}

static void ref_paeth_filter_row(const uint8_t *raw, const uint8_t *prev, uint8_t *filtered, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        uint8_t a = i >= 4 ? raw[i - 4] : 0;
        uint8_t b = prev[i];
        uint8_t c = i >= 4 ? prev[i - 4] : 0;
        filtered[i] = (uint8_t)(raw[i] - ref_paeth_pred(a, b, c));
    }
}

static size_t ref_base64_encode(const uint8_t *src, size_t n, uint8_t *dst) {
    static const char kAlpha[65] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    size_t sp = 0;
    size_t dp = 0;
    while (sp + 3 <= n) {
        uint32_t v = ((uint32_t)src[sp] << 16) | ((uint32_t)src[sp + 1] << 8) | src[sp + 2];
        dst[dp + 0] = (uint8_t)kAlpha[(v >> 18) & 63u];
        dst[dp + 1] = (uint8_t)kAlpha[(v >> 12) & 63u];
        dst[dp + 2] = (uint8_t)kAlpha[(v >> 6) & 63u];
        dst[dp + 3] = (uint8_t)kAlpha[v & 63u];
        sp += 3;
        dp += 4;
    }
    if (sp < n) {
        uint32_t a = src[sp];
        uint32_t b = (sp + 1 < n) ? src[sp + 1] : 0u;
        dst[dp + 0] = (uint8_t)kAlpha[(a >> 2) & 63u];
        dst[dp + 1] = (uint8_t)kAlpha[((a & 3u) << 4) | ((b >> 4) & 15u)];
        dst[dp + 2] = (sp + 1 < n) ? (uint8_t)kAlpha[(b & 15u) << 2] : (uint8_t)'=';
        dst[dp + 3] = (uint8_t)'=';
        dp += 4;
    }
    return dp;
}

static uint32_t ref_utf8_validate_codepoint(const uint8_t *src, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = src[i];
        uint32_t cp = 0;
        size_t len = 0;
        if (b0 < 0x80u) {
            i += 1;
            continue;
        } else if ((b0 & 0xe0u) == 0xc0u) {
            len = 2;
            cp = b0 & 0x1fu;
        } else if ((b0 & 0xf0u) == 0xe0u) {
            len = 3;
            cp = b0 & 0x0fu;
        } else if ((b0 & 0xf8u) == 0xf0u) {
            len = 4;
            cp = b0 & 0x07u;
        } else {
            return 0u;
        }
        if (i + len > n) {
            return 0u;
        }
        for (size_t k = 1; k < len; ++k) {
            if ((src[i + k] & 0xc0u) != 0x80u) {
                return 0u;
            }
            cp = (cp << 6) | (src[i + k] & 0x3fu);
        }
        if ((len == 2 && cp < 0x80u) || (len == 3 && cp < 0x800u) || (len == 4 && cp < 0x10000u)) {
            return 0u; // overlong
        }
        if (cp >= 0xd800u && cp <= 0xdfffu) {
            return 0u; // UTF-16 surrogate
        }
        if (cp > 0x10ffffu) {
            return 0u; // above Unicode max
        }
        i += len;
    }
    return 1u;
}

static size_t ref_lower_bound_linear(const uint64_t *values, size_t n, uint64_t key) {
    for (size_t i = 0; i < n; ++i) {
        if (values[i] >= key) {
            return i;
        }
    }
    return n;
}

// ---------------------------------------------------------------------------
// Deterministic Dataset Generators
// ---------------------------------------------------------------------------

static void generate_paeth_image(uint8_t *raw, uint8_t *filtered, size_t rows, size_t row_bytes, int random_mode) {
    uint64_t st = random_mode ? (kBenchSeed ^ UINT64_C(0x5041455448524E44))
                              : (kBenchSeed ^ UINT64_C(0x5041455448475244));
    if (random_mode) {
        fill_random_bytes(raw, rows * row_bytes, st);
    } else {
        // Smooth synthetic RGBA8 image with gradients, sharp edges, and small deterministic noise.
        for (size_t y = 0; y < rows; ++y) {
            for (size_t x = 0; x < row_bytes / 4; ++x) {
                uint64_t r = splitmix64_next(&st);
                int edge = ((x / 64 + y / 32) & 1) ? 40 : 0;
                size_t idx = y * row_bytes + x * 4;
                raw[idx + 0] = (uint8_t)((x / 4 + edge + (int)(r & 3u)) & 0xff);
                raw[idx + 1] = (uint8_t)((y + edge + (int)((r >> 2) & 3u)) & 0xff);
                raw[idx + 2] = (uint8_t)(((x / 4 + y) / 2 + (int)((r >> 4) & 7u)) & 0xff);
                raw[idx + 3] = 255u;
            }
        }
    }
    uint8_t *zero_row = (uint8_t *)alloc_aligned64(row_bytes);
    for (size_t y = 0; y < rows; ++y) {
        const uint8_t *prev = (y == 0) ? zero_row : (raw + (y - 1) * row_bytes);
        ref_paeth_filter_row(raw + y * row_bytes, prev, filtered + y * row_bytes, row_bytes);
    }
    free(zero_row);
}

static void generate_utf8_ascii(uint8_t *buf, size_t n) {
    uint64_t st = kBenchSeed ^ UINT64_C(0x5554463841534349);
    for (size_t i = 0; i < n; ++i) {
        uint64_t v = splitmix64_next(&st);
        uint8_t c = (uint8_t)(v % 96u);
        buf[i] = (c == 95u) ? (uint8_t)'\n' : (uint8_t)(32u + c);
    }
}

// Exact 1 MiB mixed UTF-8 corpus:
//   524,288 x 1-byte = 524,288 B
//   131,072 x 2-byte = 262,144 B
//    65,536 x 3-byte = 196,608 B
//    16,384 x 4-byte =  65,536 B
//   Total            = 1,048,576 B (exact 1 MiB)
// Arranged into variable-length deterministic runs so branch predictors cannot memorize a fixed period.
static void generate_utf8_mixed_1mib(uint8_t *buf) {
    size_t rem[4] = { 524288u, 131072u, 65536u, 16384u };
    uint64_t st = kBenchSeed ^ UINT64_C(0x555446384D495831);
    size_t pos = 0;

    while (rem[0] + rem[1] + rem[2] + rem[3] > 0) {
        size_t total = rem[0] + rem[1] + rem[2] + rem[3];
        size_t pick = (size_t)(splitmix64_next(&st) % total);
        int width = 0;
        if (pick < rem[0]) {
            width = 1;
        } else if (pick < rem[0] + rem[1]) {
            width = 2;
        } else if (pick < rem[0] + rem[1] + rem[2]) {
            width = 3;
        } else {
            width = 4;
        }
        size_t run = 1u + (size_t)(splitmix64_next(&st) % 16u);
        if (run > rem[width - 1]) {
            run = rem[width - 1];
        }
        rem[width - 1] -= run;
        for (size_t k = 0; k < run; ++k) {
            uint64_t v = splitmix64_next(&st);
            if (width == 1) {
                buf[pos++] = (uint8_t)(0x20u + (v % 95u));
            } else if (width == 2) {
                uint32_t cp = 0x80u + (uint32_t)(v % (0x7ffu - 0x80u + 1u));
                buf[pos++] = (uint8_t)(0xc0u | (cp >> 6));
                buf[pos++] = (uint8_t)(0x80u | (cp & 0x3fu));
            } else if (width == 3) {
                // Valid 3-byte code points excluding surrogates 0xD800..0xDFFF.
                uint32_t cp = 0x800u + (uint32_t)(v % (0xd7ffu - 0x800u + 1u + (0xffffu - 0xe000u + 1u)));
                if (cp >= 0xd800u) {
                    cp += 0x800u;
                }
                buf[pos++] = (uint8_t)(0xe0u | (cp >> 12));
                buf[pos++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3fu));
                buf[pos++] = (uint8_t)(0x80u | (cp & 0x3fu));
            } else {
                uint32_t cp = 0x10000u + (uint32_t)(v % (0x10ffffu - 0x10000u + 1u));
                buf[pos++] = (uint8_t)(0xf0u | (cp >> 18));
                buf[pos++] = (uint8_t)(0x80u | ((cp >> 12) & 0x3fu));
                buf[pos++] = (uint8_t)(0x80u | ((cp >> 6) & 0x3fu));
                buf[pos++] = (uint8_t)(0x80u | (cp & 0x3fu));
            }
        }
    }
    if (pos != 1048576u) {
        fprintf(stderr, "FATAL: mixed UTF-8 generator produced %zu bytes instead of 1048576\n", pos);
        exit(2);
    }
}

// ---------------------------------------------------------------------------
// Comprehensive Pre-Timing Correctness & Differential Gate
// ---------------------------------------------------------------------------

#define CHECK(cond, msg)                                                                           \
    do {                                                                                           \
        if (!(cond)) {                                                                             \
            fprintf(stderr, "CORRECTNESS FAIL at %s:%d: %s\n", __FILE__, __LINE__, (msg));         \
            exit(1);                                                                               \
        }                                                                                          \
    } while (0)

static void run_correctness_gate(void) {
    static const size_t kEdgeLengths[] = {
        0, 1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65,
        127, 128, 129, 255, 256, 257, 5551, 5552, 5553, 11104, 11105
    };
    const size_t kNumEdge = sizeof(kEdgeLengths) / sizeof(kEdgeLengths[0]);

    // 1. CRC-32 & Adler-32: known answers, all edge lengths (0x00, 0xFF, random), unaligned offset.
    {
        const uint8_t check9[] = "123456789";
        CHECK(ref_crc32_bitwise(check9, 9) == 0xcbf43926u, "ref crc32 123456789");
        CHECK(c_clang_crc32_scalar(check9, 9) == 0xcbf43926u, "clang crc32 123456789");
        CHECK(c_aa_crc32_scalar(check9, 9) == 0xcbf43926u, "aa crc32 123456789");
        CHECK(rhn_crc32_scalar(check9, 9) == 0xcbf43926u, "rhn crc32 123456789");
        CHECK(c_gcc_crc32_scalar(check9, 9) == 0xcbf43926u, "gcc crc32 123456789");

        const uint8_t adler_vec[] = "Wikipedia";
        CHECK(ref_adler32_simple(adler_vec, 9) == 0x11e60398u, "ref adler32 Wikipedia");
        CHECK(c_clang_adler32_scalar(adler_vec, 9) == 0x11e60398u, "clang adler32 Wikipedia");
        CHECK(rhn_adler32_scalar(adler_vec, 9) == 0x11e60398u, "rhn adler32 Wikipedia");
        CHECK(c_gcc_adler32_scalar(adler_vec, 9) == 0x11e60398u, "gcc adler32 Wikipedia");

        const size_t max_len = 11105u + 3u;
        uint8_t *buf = (uint8_t *)alloc_aligned64(max_len);
        for (int pattern = 0; pattern < 3; ++pattern) {
            if (pattern == 0) memset(buf, 0x00, max_len);
            else if (pattern == 1) memset(buf, 0xff, max_len);
            else fill_random_bytes(buf, max_len, kBenchSeed + (uint64_t)pattern);

            for (size_t idx = 0; idx < kNumEdge; ++idx) {
                size_t len = kEdgeLengths[idx];
                size_t off = (idx & 3u); // exercises aligned and unaligned pointers
                const uint8_t *p = buf + off;

                uint32_t rc = ref_crc32_bitwise(p, len);
                CHECK(c_clang_crc32_scalar(p, len) == rc, "clang crc32 edge parity");
                CHECK(c_aa_crc32_scalar(p, len) == rc, "aa crc32 edge parity");
                CHECK(rhn_crc32_scalar(p, len) == rc, "rhn crc32 edge parity");
                CHECK(c_gcc_crc32_scalar(p, len) == rc, "gcc crc32 edge parity");

                uint32_t ra = ref_adler32_simple(p, len);
                CHECK(c_clang_adler32_scalar(p, len) == ra, "clang adler32 edge parity");
                CHECK(c_aa_adler32_scalar(p, len) == ra, "aa adler32 edge parity");
                CHECK(rhn_adler32_scalar(p, len) == ra, "rhn adler32 edge parity");
                CHECK(c_gcc_adler32_scalar(p, len) == ra, "gcc adler32 edge parity");
            }
        }
        free(buf);
    }

    // 2. PNG Paeth unfilter: edge lengths, disjoint error cases, guard canaries, exact image reconstruction.
    {
        uint8_t dummy_f[8] = { 0 };
        uint8_t dummy_p[8] = { 0 };
        uint8_t dummy_d[8] = { 0 };
        CHECK(c_clang_png_paeth_unfilter(dummy_f, 3, dummy_p, 3, dummy_d, 3) == 0, "clang paeth <4");
        CHECK(c_aa_png_paeth_unfilter(dummy_f, 3, dummy_p, 3, dummy_d, 3) == 0, "aa paeth <4");
        CHECK(rhn_png_paeth_unfilter(dummy_f, 3, dummy_p, 3, dummy_d, 3) == 0, "rhn paeth <4");
        CHECK(c_gcc_png_paeth_unfilter(dummy_f, 3, dummy_p, 3, dummy_d, 3) == 0, "gcc paeth <4");
        CHECK(c_clang_png_paeth_unfilter(dummy_f, 8, dummy_p, 4, dummy_d, 8) == 0, "clang paeth mismatch");
        CHECK(c_aa_png_paeth_unfilter(dummy_f, 8, dummy_p, 4, dummy_d, 8) == 0, "aa paeth mismatch");
        CHECK(rhn_png_paeth_unfilter(dummy_f, 8, dummy_p, 4, dummy_d, 8) == 0, "rhn paeth mismatch");
        CHECK(c_gcc_png_paeth_unfilter(dummy_f, 8, dummy_p, 4, dummy_d, 8) == 0, "gcc paeth mismatch");

        const size_t max_row = 4096u;
        uint8_t *raw = (uint8_t *)alloc_aligned64(max_row);
        uint8_t *prev = (uint8_t *)alloc_aligned64(max_row);
        uint8_t *filt = (uint8_t *)alloc_aligned64(max_row);
        uint8_t *out_guarded = (uint8_t *)alloc_aligned64(max_row + 128u);
        fill_random_bytes(raw, max_row, kBenchSeed ^ 11u);
        fill_random_bytes(prev, max_row, kBenchSeed ^ 22u);

        static const size_t kRowLens[] = { 4, 5, 7, 8, 15, 16, 17, 32, 63, 64, 256, 4096 };
        for (size_t i = 0; i < sizeof(kRowLens) / sizeof(kRowLens[0]); ++i) {
            size_t len = kRowLens[i];
            ref_paeth_filter_row(raw, prev, filt, len);

            for (int impl = 0; impl < 4; ++impl) {
                memset(out_guarded, 0xa5, len + 128u);
                uint8_t *dst = out_guarded + 64u;
                size_t ret = 0;
                if (impl == 0) ret = c_clang_png_paeth_unfilter(filt, len, prev, len, dst, len);
                else if (impl == 1) ret = c_aa_png_paeth_unfilter(filt, len, prev, len, dst, len);
                else if (impl == 2) ret = rhn_png_paeth_unfilter(filt, len, prev, len, dst, len);
                else ret = c_gcc_png_paeth_unfilter(filt, len, prev, len, dst, len);

                CHECK(ret == len, "paeth return length");
                CHECK(memcmp(dst, raw, len) == 0, "paeth exact reconstruction");
                for (size_t c = 0; c < 64u; ++c) {
                    CHECK(out_guarded[c] == 0xa5u && dst[len + c] == 0xa5u, "paeth guard canary");
                }
            }
        }
        free(raw);
        free(prev);
        free(filt);
        free(out_guarded);
    }

    // 3. Base64 decode: empty, 1/2/3-byte tails, random binary lengths, strict invalid rejections, guard canaries.
    {
        uint8_t plain[300];
        uint8_t enc[416];
        uint8_t out_guarded[448];
        fill_random_bytes(plain, sizeof(plain), kBenchSeed ^ 33u);

        static const size_t kPlainLens[] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 63, 64, 65, 255, 256, 257, 299 };
        for (size_t i = 0; i < sizeof(kPlainLens) / sizeof(kPlainLens[0]); ++i) {
            size_t plen = kPlainLens[i];
            size_t elen = ref_base64_encode(plain, plen, enc);
            size_t cap = (elen / 4u) * 3u;
            for (int impl = 0; impl < 4; ++impl) {
                memset(out_guarded, 0x5au, sizeof(out_guarded));
                uint8_t *dst = out_guarded + 64u;
                size_t ret = 0;
                if (impl == 0) ret = c_clang_base64_decode(enc, elen, dst, cap);
                else if (impl == 1) ret = c_aa_base64_decode(enc, elen, dst, cap);
                else if (impl == 2) ret = rhn_base64_decode(enc, elen, dst, cap);
                else ret = c_gcc_base64_decode(enc, elen, dst, cap);

                CHECK(ret == plen, "base64 decoded length");
                if (plen > 0) {
                    CHECK(memcmp(dst, plain, plen) == 0, "base64 decoded bytes");
                }
                for (size_t c = 0; c < 64u; ++c) {
                    CHECK(out_guarded[c] == 0x5au && dst[cap + c] == 0x5au, "base64 guard canary");
                }
            }
        }

        // Strict invalid & non-canonical inputs must all return SIZE_MAX.
        static const char *kBadB64[] = {
            "A", "AB", "ABC", "TW$u", "TWFuTW$u", "T=Fu", "=AAA", "TQ==TQ==", "TR==", "TWF=", "TWFu ", "TW-_"
        };
        uint8_t scratch[32];
        for (size_t i = 0; i < sizeof(kBadB64) / sizeof(kBadB64[0]); ++i) {
            const uint8_t *s = (const uint8_t *)kBadB64[i];
            size_t n = strlen(kBadB64[i]);
            CHECK(c_clang_base64_decode(s, n, scratch, sizeof(scratch)) == SIZE_MAX, "clang b64 reject");
            CHECK(c_aa_base64_decode(s, n, scratch, sizeof(scratch)) == SIZE_MAX, "aa b64 reject");
            CHECK(rhn_base64_decode(s, n, scratch, sizeof(scratch)) == SIZE_MAX, "rhn b64 reject");
            CHECK(c_gcc_base64_decode(s, n, scratch, sizeof(scratch)) == SIZE_MAX, "gcc b64 reject");
        }
        // Insufficient capacity rejection.
        const uint8_t ok4[] = "TWFu";
        CHECK(c_clang_base64_decode(ok4, 4, scratch, 2) == SIZE_MAX, "clang b64 small cap");
        CHECK(rhn_base64_decode(ok4, 4, scratch, 2) == SIZE_MAX, "rhn b64 small cap");
    }

    // 4. UTF-8 validate: RFC 3629 §4 valid boundaries + all illegal classes + mixed corpus oracle check.
    {
        static const struct { const uint8_t bytes[8]; size_t len; uint32_t valid; } kUtf8Cases[] = {
            { { 0 }, 0, 1 },
            { { 'A', 'z', '0', '\n' }, 4, 1 },
            { { 0xc2, 0x80 }, 2, 1 },
            { { 0xdf, 0xbf }, 2, 1 },
            { { 0xe0, 0xa0, 0x80 }, 3, 1 },
            { { 0xed, 0x9f, 0xbf }, 3, 1 },
            { { 0xee, 0x80, 0x80 }, 3, 1 },
            { { 0xef, 0xbf, 0xbf }, 3, 1 },
            { { 0xf0, 0x90, 0x80, 0x80 }, 4, 1 },
            { { 0xf4, 0x8f, 0xbf, 0xbf }, 4, 1 },
            // Invalid cases
            { { 0x80 }, 1, 0 },
            { { 0xc0, 0x80 }, 2, 0 },
            { { 0xc1, 0xbf }, 2, 0 },
            { { 0xe0, 0x80, 0x80 }, 3, 0 },
            { { 0xe0, 0x9f, 0xbf }, 3, 0 },
            { { 0xed, 0xa0, 0x80 }, 3, 0 },
            { { 0xed, 0xbf, 0xbf }, 3, 0 },
            { { 0xf0, 0x80, 0x80, 0x80 }, 4, 0 },
            { { 0xf0, 0x8f, 0xbf, 0xbf }, 4, 0 },
            { { 0xf4, 0x90, 0x80, 0x80 }, 4, 0 },
            { { 0xf5, 0x80, 0x80, 0x80 }, 4, 0 },
            { { 0xc2 }, 1, 0 },
            { { 0xe2, 0x82 }, 2, 0 },
            { { 0xf0, 0x90, 0x80 }, 3, 0 },
        };
        for (size_t i = 0; i < sizeof(kUtf8Cases) / sizeof(kUtf8Cases[0]); ++i) {
            const uint8_t *p = kUtf8Cases[i].bytes;
            size_t len = kUtf8Cases[i].len;
            uint32_t exp = kUtf8Cases[i].valid;
            CHECK(ref_utf8_validate_codepoint(p, len) == exp, "ref utf8 case");
            CHECK(c_clang_utf8_validate(p, len) == exp, "clang utf8 case");
            CHECK(c_aa_utf8_validate(p, len) == exp, "aa utf8 case");
            CHECK(rhn_utf8_validate(p, len) == exp, "rhn utf8 case");
            CHECK(c_gcc_utf8_validate(p, len) == exp, "gcc utf8 case");
        }
    }

    // 5. Binary search: empty, duplicates, full u64 range, endpoints, random differential check.
    {
        static const uint64_t kEdgeArr[] = {
            0u, 10u, 10u, 10u, 42u, UINT64_MAX - 1u, UINT64_MAX
        };
        static const uint64_t kKeys[] = {
            0u, 1u, 9u, 10u, 11u, 42u, 43u, UINT64_MAX - 1u, UINT64_MAX
        };
        const size_t n = sizeof(kEdgeArr) / sizeof(kEdgeArr[0]);
        CHECK(c_clang_binary_search(kEdgeArr, 0, 10u) == 0, "clang bsearch empty");
        CHECK(rhn_binary_search(kEdgeArr, 0, 10u) == 0, "rhn bsearch empty");
        for (size_t i = 0; i < sizeof(kKeys) / sizeof(kKeys[0]); ++i) {
            uint64_t k = kKeys[i];
            size_t exp = ref_lower_bound_linear(kEdgeArr, n, k);
            CHECK(c_clang_binary_search(kEdgeArr, n, k) == exp, "clang bsearch edge");
            CHECK(c_aa_binary_search(kEdgeArr, n, k) == exp, "aa bsearch edge");
            CHECK(rhn_binary_search(kEdgeArr, n, k) == exp, "rhn bsearch edge");
            CHECK(c_gcc_binary_search(kEdgeArr, n, k) == exp, "gcc bsearch edge");
        }
    }
}

// ---------------------------------------------------------------------------
// Statistical Helpers (Median, IQR, p95, Paired Bootstrap 95% CI)
// ---------------------------------------------------------------------------

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

static double quantile_sorted(const double *sorted, size_t n, double q) {
    if (n == 0) return 0.0;
    if (n == 1) return sorted[0];
    double idx = q * (double)(n - 1);
    size_t lo = (size_t)idx;
    size_t hi = (lo + 1 < n) ? lo + 1 : lo;
    double frac = idx - (double)lo;
    return sorted[lo] * (1.0 - frac) + sorted[hi] * frac;
}

typedef struct {
    double median;
    double iqr;
    double min_val;
    double p95;
} Summary;

static Summary summarize_samples(const double *samples, size_t n) {
    double *tmp = (double *)malloc(n * sizeof(double));
    memcpy(tmp, samples, n * sizeof(double));
    qsort(tmp, n, sizeof(double), cmp_double);
    Summary s;
    s.min_val = tmp[0];
    s.median = quantile_sorted(tmp, n, 0.50);
    s.iqr = quantile_sorted(tmp, n, 0.75) - quantile_sorted(tmp, n, 0.25);
    s.p95 = quantile_sorted(tmp, n, 0.95);
    free(tmp);
    return s;
}

typedef struct {
    double ratio;
    double ci_lo;
    double ci_hi;
} PairedRatioCI;

// Paired median ratio (num / den) with deterministic 2,000-resample block-bootstrap 95% CI.
// Resamples whole groups of `group_size` consecutive blocks (6 for balanced 3-way permutation
// sets, 2 for balanced AB/BA A/A pairs) to preserve execution-order balance and local dependence.
static PairedRatioCI compute_paired_ratio_ci(
    const double *num,
    const double *den,
    size_t n,
    size_t group_size,
    uint64_t seed
) {
    enum { kBoot = 2000 };
    double *log_ratios = (double *)malloc(n * sizeof(double));
    for (size_t i = 0; i < n; ++i) {
        log_ratios[i] = log(num[i] / den[i]);
    }
    double *sorted_lr = (double *)malloc(n * sizeof(double));
    memcpy(sorted_lr, log_ratios, n * sizeof(double));
    qsort(sorted_lr, n, sizeof(double), cmp_double);

    PairedRatioCI out;
    out.ratio = exp(quantile_sorted(sorted_lr, n, 0.50));

    const size_t n_groups = (group_size > 0 && (n % group_size) == 0) ? (n / group_size) : n;
    const size_t gsz = (group_size > 0 && (n % group_size) == 0) ? group_size : 1u;

    double *boot_med = (double *)malloc(kBoot * sizeof(double));
    double *resample = (double *)malloc(n * sizeof(double));
    uint64_t st = seed;
    for (size_t b = 0; b < kBoot; ++b) {
        for (size_t g = 0; g < n_groups; ++g) {
            size_t src_g = (size_t)(splitmix64_next(&st) % n_groups);
            memcpy(resample + g * gsz, log_ratios + src_g * gsz, gsz * sizeof(double));
        }
        qsort(resample, n, sizeof(double), cmp_double);
        boot_med[b] = exp(quantile_sorted(resample, n, 0.50));
    }
    qsort(boot_med, kBoot, sizeof(double), cmp_double);
    out.ci_lo = quantile_sorted(boot_med, kBoot, 0.025);
    out.ci_hi = quantile_sorted(boot_med, kBoot, 0.975);

    free(log_ratios);
    free(sorted_lr);
    free(boot_med);
    free(resample);
    return out;
}

// ---------------------------------------------------------------------------
// Balanced Timing Engine (36 blocks = 6 randomized sets x 6 permutations of 3 impls,
// plus balanced AB/BA Clang vs Clang-AA noise control)
// ---------------------------------------------------------------------------

enum {
    kBlocks = 36,
    kWarmupNs = 200000000ULL, // 200 ms warmup per implementation
    kTargetBlockNs = 15000000ULL, // >= 15 ms per timed block
};

typedef uint64_t (*RunOneFn)(void *ctx, size_t iters, int verify, uint64_t *checksum_out);

static FILE *g_csv = NULL;

static void run_workload(
    const char *kernel_name,
    const char *dataset_name,
    int is_ns_per_op,
    double work_units_per_iter, // bytes for throughput, or queries for binary_search
    void *ctx,
    RunOneFn fn_clang,
    RunOneFn fn_rhn,
    RunOneFn fn_gcc,
    RunOneFn fn_aa
) {
    RunOneFn fns[4] = { fn_clang, fn_rhn, fn_gcc, fn_aa };

    // 1. Pre-timing bit-exact parity check across all 4 compiled implementations on the actual workload.
    uint64_t chk[4] = { 0, 0, 0, 0 };
    for (int i = 0; i < 4; ++i) {
        (void)fns[i](ctx, 1, 1, &chk[i]);
    }
    CHECK(chk[0] == chk[1], "workload parity: clang vs rhenium");
    CHECK(chk[0] == chk[2], "workload parity: clang vs gcc");
    CHECK(chk[0] == chk[3], "workload parity: clang vs clang-aa");

    // 2. Calibrate common iteration count so the faster of Clang/Rhenium targets >= kTargetBlockNs.
    size_t iters = 1;
    for (;;) {
        uint64_t t_clang = fn_clang(ctx, iters, 0, &chk[0]);
        uint64_t t_rhn = fn_rhn(ctx, iters, 0, &chk[1]);
        uint64_t fastest = t_clang < t_rhn ? t_clang : t_rhn;
        if (fastest >= kTargetBlockNs || iters >= (1u << 24)) {
            break;
        }
        if (fastest == 0) {
            iters *= 8;
        } else {
            double scale = (double)kTargetBlockNs / (double)fastest;
            size_t next = (size_t)ceil((double)iters * scale * 1.15);
            if (next <= iters) next = iters + 1;
            iters = next;
        }
    }

    // 3. Warmup each implementation for >= kWarmupNs.
    for (int i = 0; i < 4; ++i) {
        uint64_t start = now_ns();
        while (now_ns() - start < kWarmupNs) {
            (void)fns[i](ctx, iters, 0, &chk[i]);
        }
    }

    // 4. Balanced 3-way permutation blocks for Clang (0), Rhenium (1), GCC (2).
    static const int kPerms[6][3] = {
        { 0, 1, 2 }, { 0, 2, 1 }, { 1, 0, 2 }, { 1, 2, 0 }, { 2, 0, 1 }, { 2, 1, 0 }
    };
    static const char *kPermNames[6] = { "CRG", "CGR", "RCG", "RGC", "GCR", "GRC" };
    double samples[3][kBlocks];
    uint64_t perm_rng = kBenchSeed ^ (uint64_t)iters ^ ((uint64_t)kernel_name[0] << 16);

    for (size_t set = 0; set < kBlocks / 6; ++set) {
        int order[6] = { 0, 1, 2, 3, 4, 5 };
        for (int i = 5; i > 0; --i) {
            int j = (int)(splitmix64_next(&perm_rng) % (uint64_t)(i + 1));
            int tmp = order[i];
            order[i] = order[j];
            order[j] = tmp;
        }
        for (int p = 0; p < 6; ++p) {
            size_t blk = set * 6 + (size_t)p;
            const int *perm = kPerms[order[p]];
            for (int k = 0; k < 3; ++k) {
                int id = perm[k];
                uint64_t csum = 0;
                uint64_t dt = fns[id](ctx, iters, 0, &csum);
                CHECK(csum == chk[0], "timed checksum mismatch");
                samples[id][blk] = (double)dt;
            }
            if (g_csv) {
                CHECK(
                    fprintf(
                        g_csv,
                        "primary,%s,%s,%zu,%s,%zu,%.0f,%.0f,%.0f,\n",
                        kernel_name, dataset_name, blk, kPermNames[order[p]], iters,
                        samples[0][blk], samples[1][blk], samples[2][blk]
                    ) > 0,
                    "csv write primary"
                );
            }
        }
    }

    // 5. Balanced AB/BA A/A noise control (Clang vs identical Clang-AA).
    double aa_base[kBlocks];
    double aa_copy[kBlocks];
    for (size_t blk = 0; blk < kBlocks; ++blk) {
        uint64_t c0 = 0, c1 = 0;
        const char *ord = ((blk & 1u) == 0u) ? "AB" : "BA";
        if ((blk & 1u) == 0u) {
            aa_base[blk] = (double)fn_clang(ctx, iters, 0, &c0);
            aa_copy[blk] = (double)fn_aa(ctx, iters, 0, &c1);
        } else {
            aa_copy[blk] = (double)fn_aa(ctx, iters, 0, &c1);
            aa_base[blk] = (double)fn_clang(ctx, iters, 0, &c0);
        }
        CHECK(c0 == chk[0] && c1 == chk[0], "A/A control checksum mismatch");
        if (g_csv) {
            CHECK(
                fprintf(
                    g_csv,
                    "aa,%s,%s,%zu,%s,%zu,%.0f,,,%.0f\n",
                    kernel_name, dataset_name, blk, ord, iters,
                    aa_base[blk], aa_copy[blk]
                ) > 0,
                "csv write aa"
            );
        }
    }

    Summary sc = summarize_samples(samples[0], kBlocks);
    Summary sr = summarize_samples(samples[1], kBlocks);
    Summary sg = summarize_samples(samples[2], kBlocks);
    PairedRatioCI rc = compute_paired_ratio_ci(samples[1], samples[0], kBlocks, 6u, perm_rng ^ 0x1111u);
    PairedRatioCI aa = compute_paired_ratio_ci(aa_copy, aa_base, kBlocks, 2u, perm_rng ^ 0x2222u);

    if (is_ns_per_op) {
        double denom = (double)iters * work_units_per_iter;
        double c_ns = sc.median / denom;
        double r_ns = sr.median / denom;
        double g_ns = sg.median / denom;
        printf(
            "%-20s %-16s %7.2f ns  %7.2f ns  %7.2f ns  %6.3fx [%5.3f,%5.3f] (%+5.1f%%)  A/A %5.3fx [%5.3f,%5.3f]  (it=%zu)\n",
            kernel_name, dataset_name, c_ns, r_ns, g_ns,
            rc.ratio, rc.ci_lo, rc.ci_hi, (rc.ratio - 1.0) * 100.0,
            aa.ratio, aa.ci_lo, aa.ci_hi, iters
        );
    } else {
        double total_gib = ((double)iters * work_units_per_iter) / (1024.0 * 1024.0 * 1024.0);
        double c_gibs = total_gib / (sc.median * 1e-9);
        double r_gibs = total_gib / (sr.median * 1e-9);
        double g_gibs = total_gib / (sg.median * 1e-9);
        printf(
            "%-20s %-16s %6.2f GiB/s %6.2f GiB/s %6.2f GiB/s %6.3fx [%5.3f,%5.3f] (%+5.1f%%)  A/A %5.3fx [%5.3f,%5.3f]  (it=%zu)\n",
            kernel_name, dataset_name, c_gibs, r_gibs, g_gibs,
            rc.ratio, rc.ci_lo, rc.ci_hi, (rc.ratio - 1.0) * 100.0,
            aa.ratio, aa.ci_lo, aa.ci_hi, iters
        );
    }
    fflush(stdout);
}

// ---------------------------------------------------------------------------
// Direct-Call Workload Runners (identical macro template for every compiler)
// ---------------------------------------------------------------------------

typedef struct {
    const uint8_t *buf;
    size_t len;
} ByteBufCtx;

#define DEFINE_SCALAR_BYTES_RUNNER(TAG, FN)                                                        \
    static uint64_t run_##TAG(void *vctx, size_t iters, int verify, uint64_t *csum) {              \
        (void)verify;                                                                              \
        const ByteBufCtx *c = (const ByteBufCtx *)vctx;                                            \
        uint64_t acc = 0;                                                                          \
        uint64_t t0 = now_ns();                                                                    \
        for (size_t i = 0; i < iters; ++i) {                                                       \
            acc += (uint64_t)FN(c->buf, c->len);                                                   \
        }                                                                                          \
        uint64_t t1 = now_ns();                                                                    \
        g_bench_sink += acc;                                                                       \
        *csum = acc;                                                                               \
        return t1 - t0;                                                                            \
    }

DEFINE_SCALAR_BYTES_RUNNER(crc_clang, c_clang_crc32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(crc_rhn, rhn_crc32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(crc_gcc, c_gcc_crc32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(crc_aa, c_aa_crc32_scalar)

DEFINE_SCALAR_BYTES_RUNNER(adler_clang, c_clang_adler32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(adler_rhn, rhn_adler32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(adler_gcc, c_gcc_adler32_scalar)
DEFINE_SCALAR_BYTES_RUNNER(adler_aa, c_aa_adler32_scalar)

DEFINE_SCALAR_BYTES_RUNNER(utf8_clang, c_clang_utf8_validate)
DEFINE_SCALAR_BYTES_RUNNER(utf8_rhn, rhn_utf8_validate)
DEFINE_SCALAR_BYTES_RUNNER(utf8_gcc, c_gcc_utf8_validate)
DEFINE_SCALAR_BYTES_RUNNER(utf8_aa, c_aa_utf8_validate)

typedef struct {
    const uint8_t *filtered;
    const uint8_t *raw_expected;
    const uint8_t *zero_row;
    uint8_t *recon;
    size_t rows;
    size_t row_bytes;
} PaethCtx;

#define DEFINE_PAETH_RUNNER(TAG, FN)                                                               \
    static uint64_t run_##TAG(void *vctx, size_t iters, int verify, uint64_t *csum) {              \
        PaethCtx *c = (PaethCtx *)vctx;                                                            \
        if (verify) {                                                                              \
            memset(c->recon, 0xaa, c->rows * c->row_bytes);                                        \
        }                                                                                          \
        uint64_t acc = 0;                                                                          \
        uint64_t t0 = now_ns();                                                                    \
        for (size_t it = 0; it < iters; ++it) {                                                    \
            for (size_t y = 0; y < c->rows; ++y) {                                                 \
                const uint8_t *prev = (y == 0) ? c->zero_row : (c->recon + (y - 1) * c->row_bytes);\
                acc += (uint64_t)FN(                                                               \
                    c->filtered + y * c->row_bytes, c->row_bytes,                                  \
                    prev, c->row_bytes,                                                            \
                    c->recon + y * c->row_bytes, c->row_bytes                                      \
                );                                                                                 \
            }                                                                                      \
        }                                                                                          \
        uint64_t t1 = now_ns();                                                                    \
        g_bench_sink += acc;                                                                       \
        if (verify) {                                                                              \
            CHECK(memcmp(c->recon, c->raw_expected, c->rows * c->row_bytes) == 0, "paeth image");  \
        }                                                                                          \
        *csum = acc ^ (uint64_t)c->recon[c->rows * c->row_bytes - 1];                              \
        return t1 - t0;                                                                            \
    }

DEFINE_PAETH_RUNNER(paeth_clang, c_clang_png_paeth_unfilter)
DEFINE_PAETH_RUNNER(paeth_rhn, rhn_png_paeth_unfilter)
DEFINE_PAETH_RUNNER(paeth_gcc, c_gcc_png_paeth_unfilter)
DEFINE_PAETH_RUNNER(paeth_aa, c_aa_png_paeth_unfilter)

typedef struct {
    const uint8_t *encoded;
    size_t encoded_len;
    const uint8_t *expected;
    size_t expected_len;
    uint8_t *dst;
    size_t dst_cap;
} Base64Ctx;

#define DEFINE_BASE64_RUNNER(TAG, FN)                                                              \
    static uint64_t run_##TAG(void *vctx, size_t iters, int verify, uint64_t *csum) {              \
        Base64Ctx *c = (Base64Ctx *)vctx;                                                          \
        if (verify) {                                                                              \
            memset(c->dst, 0x55, c->dst_cap);                                                      \
        }                                                                                          \
        uint64_t acc = 0;                                                                          \
        uint64_t t0 = now_ns();                                                                    \
        for (size_t i = 0; i < iters; ++i) {                                                       \
            acc += (uint64_t)FN(c->encoded, c->encoded_len, c->dst, c->dst_cap);                   \
        }                                                                                          \
        uint64_t t1 = now_ns();                                                                    \
        g_bench_sink += acc;                                                                       \
        if (verify) {                                                                              \
            CHECK(acc == c->expected_len, "base64 decoded len");                                   \
            CHECK(memcmp(c->dst, c->expected, c->expected_len) == 0, "base64 decoded payload");    \
        }                                                                                          \
        *csum = acc ^ (uint64_t)c->dst[c->expected_len - 1];                                       \
        return t1 - t0;                                                                            \
    }

DEFINE_BASE64_RUNNER(b64_clang, c_clang_base64_decode)
DEFINE_BASE64_RUNNER(b64_rhn, rhn_base64_decode)
DEFINE_BASE64_RUNNER(b64_gcc, c_gcc_base64_decode)
DEFINE_BASE64_RUNNER(b64_aa, c_aa_base64_decode)

typedef struct {
    const uint64_t *table;
    size_t table_len;
    const uint64_t *queries;
    const size_t *expected_indices;
    size_t query_count;
    uint64_t expected_sum;
} BSearchCtx;

#define DEFINE_BSEARCH_RUNNER(TAG, FN)                                                             \
    static uint64_t run_##TAG(void *vctx, size_t iters, int verify, uint64_t *csum) {              \
        const BSearchCtx *c = (const BSearchCtx *)vctx;                                            \
        uint64_t acc = 0;                                                                          \
        if (verify) {                                                                              \
            for (size_t q = 0; q < c->query_count; ++q) {                                          \
                size_t got = FN(c->table, c->table_len, c->queries[q]);                            \
                CHECK(got == c->expected_indices[q], "binary_search exact query oracle");          \
                acc += (uint64_t)got;                                                              \
            }                                                                                      \
            CHECK(acc == c->expected_sum, "binary_search oracle sum");                             \
            *csum = acc;                                                                           \
            return 0;                                                                              \
        }                                                                                          \
        uint64_t t0 = now_ns();                                                                    \
        for (size_t it = 0; it < iters; ++it) {                                                    \
            for (size_t q = 0; q < c->query_count; ++q) {                                          \
                acc += (uint64_t)FN(c->table, c->table_len, c->queries[q]);                        \
            }                                                                                      \
        }                                                                                          \
        uint64_t t1 = now_ns();                                                                    \
        g_bench_sink += acc;                                                                       \
        *csum = acc;                                                                               \
        return t1 - t0;                                                                            \
    }

DEFINE_BSEARCH_RUNNER(bs_clang, c_clang_binary_search)
DEFINE_BSEARCH_RUNNER(bs_rhn, rhn_binary_search)
DEFINE_BSEARCH_RUNNER(bs_gcc, c_gcc_binary_search)
DEFINE_BSEARCH_RUNNER(bs_aa, c_aa_binary_search)

static void bench_binary_search_size(const char *label, size_t table_len) {
    const size_t qcount = 262144u;
    uint64_t *table = (uint64_t *)alloc_aligned64(table_len * sizeof(uint64_t));
    uint64_t *queries = (uint64_t *)alloc_aligned64(qcount * sizeof(uint64_t));
    size_t *expected_indices = (size_t *)alloc_aligned64(qcount * sizeof(size_t));
    for (size_t i = 0; i < table_len; ++i) {
        table[i] = 2u * (uint64_t)i + 1u;
    }
    uint64_t st = kBenchSeed ^ ((uint64_t)table_len * UINT64_C(0x9e3779b97f4a7c15));
    uint64_t expected_sum = 0;
    for (size_t q = 0; q < qcount; ++q) {
        uint64_t r = splitmix64_next(&st);
        uint64_t idx = (r >> 1) % (uint64_t)table_len;
        // 50% hits (2*idx + 1), 50% misses (2*idx); lower_bound == idx in both cases.
        queries[q] = 2u * idx + (r & 1u);
        expected_indices[q] = (size_t)idx;
        expected_sum += idx;
    }
    BSearchCtx ctx = { table, table_len, queries, expected_indices, qcount, expected_sum };
    run_workload(
        "binary_search", label, 1, (double)qcount, &ctx,
        run_bs_clang, run_bs_rhn, run_bs_gcc, run_bs_aa
    );
    free(table);
    free(queries);
    free(expected_indices);
}

int main(int argc, char **argv) {
    int check_only = 0;
    const char *csv_path = NULL;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--check-only") == 0) {
            check_only = 1;
        } else if (strncmp(argv[i], "--csv=", 6) == 0) {
            csv_path = argv[i] + 6;
        } else {
            fprintf(stderr, "Usage: %s [--check-only] [--csv=PATH]\n", argv[0]);
            return 2;
        }
    }

    run_correctness_gate();
    printf("Correctness & differential gate: PASS (all 6 kernels x Clang/Rhenium/GCC/A-A vs independent oracles)\n");
    if (check_only) {
        return 0;
    }

    if (csv_path) {
        g_csv = fopen(csv_path, "w");
        if (!g_csv) {
            perror("fopen csv");
            return 2;
        }
        CHECK(
            fprintf(g_csv, "phase,kernel,dataset,block,order,iters,clang_ns,rhenium_ns,gcc_ns,aa_ns\n") > 0,
            "csv header write"
        );
    }

    printf("\n%-20s %-16s %12s %12s %12s %-28s %-20s\n",
           "Kernel", "Dataset", "Clang -O2", "Rhenium -O2", "GCC -O2",
           "Rhenium/Clang [95% CI]", "Clang A/A [95% CI]");
    printf("----------------------------------------------------------------------------------------------------------------------------------\n");

    const size_t kOneMiB = 1048576u;

    // 1. crc32_scalar (1 MiB) & 2. adler32_scalar (1 MiB)
    {
        uint8_t *buf = (uint8_t *)alloc_aligned64(kOneMiB);
        fill_random_bytes(buf, kOneMiB, kBenchSeed ^ UINT64_C(0x435243333241444C));
        ByteBufCtx ctx = { buf, kOneMiB };
        run_workload("crc32_scalar", "1 MiB random", 0, (double)kOneMiB, &ctx,
                     run_crc_clang, run_crc_rhn, run_crc_gcc, run_crc_aa);
        run_workload("adler32_scalar", "1 MiB random", 0, (double)kOneMiB, &ctx,
                     run_adler_clang, run_adler_rhn, run_adler_gcc, run_adler_aa);
        free(buf);
    }

    // 3. png_paeth_unfilter (1024 x 256 RGBA8 = 1 MiB, gradient + random)
    {
        const size_t rows = 256u;
        const size_t row_bytes = 4096u;
        const size_t img_bytes = rows * row_bytes;
        uint8_t *raw = (uint8_t *)alloc_aligned64(img_bytes);
        uint8_t *filt = (uint8_t *)alloc_aligned64(img_bytes);
        uint8_t *recon = (uint8_t *)alloc_aligned64(img_bytes);
        uint8_t *zero_row = (uint8_t *)alloc_aligned64(row_bytes);

        generate_paeth_image(raw, filt, rows, row_bytes, 0);
        PaethCtx ctx = { filt, raw, zero_row, recon, rows, row_bytes };
        run_workload("png_paeth_unfilter", "1024x256 grad", 0, (double)img_bytes, &ctx,
                     run_paeth_clang, run_paeth_rhn, run_paeth_gcc, run_paeth_aa);

        generate_paeth_image(raw, filt, rows, row_bytes, 1);
        run_workload("png_paeth_unfilter", "1024x256 rand", 0, (double)img_bytes, &ctx,
                     run_paeth_clang, run_paeth_rhn, run_paeth_gcc, run_paeth_aa);

        free(raw);
        free(filt);
        free(recon);
        free(zero_row);
    }

    // 4. base64_decode (1 MiB encoded -> 768 KiB decoded)
    {
        const size_t plain_len = 786432u; // 768 KiB -> exactly 1,048,576 encoded bytes
        uint8_t *plain = (uint8_t *)alloc_aligned64(plain_len);
        uint8_t *encoded = (uint8_t *)alloc_aligned64(kOneMiB);
        uint8_t *decoded = (uint8_t *)alloc_aligned64(plain_len);
        fill_random_bytes(plain, plain_len, kBenchSeed ^ UINT64_C(0x4241534536344445));
        size_t elen = ref_base64_encode(plain, plain_len, encoded);
        CHECK(elen == kOneMiB, "1 MiB base64 encoded length");
        Base64Ctx ctx = { encoded, elen, plain, plain_len, decoded, plain_len };
        run_workload("base64_decode", "1 MiB encoded", 0, (double)elen, &ctx,
                     run_b64_clang, run_b64_rhn, run_b64_gcc, run_b64_aa);
        free(plain);
        free(encoded);
        free(decoded);
    }

    // 5. utf8_validate (1 MiB ASCII + 1 MiB exact mixed UTF-8)
    {
        uint8_t *buf = (uint8_t *)alloc_aligned64(kOneMiB);
        ByteBufCtx ctx = { buf, kOneMiB };

        generate_utf8_ascii(buf, kOneMiB);
        CHECK(ref_utf8_validate_codepoint(buf, kOneMiB) == 1u, "ascii corpus valid");
        run_workload("utf8_validate", "1 MiB ASCII", 0, (double)kOneMiB, &ctx,
                     run_utf8_clang, run_utf8_rhn, run_utf8_gcc, run_utf8_aa);

        generate_utf8_mixed_1mib(buf);
        CHECK(ref_utf8_validate_codepoint(buf, kOneMiB) == 1u, "mixed corpus valid");
        run_workload("utf8_validate", "1 MiB mixed", 0, (double)kOneMiB, &ctx,
                     run_utf8_clang, run_utf8_rhn, run_utf8_gcc, run_utf8_aa);
        free(buf);
    }

    // 6. binary_search (L1-friendly 2,000 keys, L2-friendly 50,000 keys, LLC-exceeding 8,000,000 keys)
    bench_binary_search_size("2K keys (L1)", 2000u);
    bench_binary_search_size("50K keys (L2)", 50000u);
    bench_binary_search_size("8M keys (>LLC)", 8000000u);

    if (g_csv) {
        CHECK(fclose(g_csv) == 0, "csv close");
    }
    return 0;
}
