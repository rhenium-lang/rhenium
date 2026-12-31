// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room strict canonical RFC 4648 Base64 decoder.

#include <stddef.h>
#include <stdint.h>

#ifndef KERNEL_SYM_PREFIX
#define KERNEL_SYM_PREFIX c_
#endif
#define KERNEL_CAT2(a, b) a##b
#define KERNEL_CAT(a, b) KERNEL_CAT2(a, b)
#define KERNEL_FN(name) KERNEL_CAT(KERNEL_SYM_PREFIX, name)

enum {
    B64_INVALID = 0x80u,
};

// 256-byte inverse lookup table for the RFC 4648 standard Base64 alphabet:
// 'A'..'Z' -> 0..25, 'a'..'z' -> 26..51, '0'..'9' -> 52..61, '+' -> 62, '/' -> 63, else 0x80.
static const uint8_t kBase64Inverse[256] = {
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,   62, 0x80, 0x80, 0x80,   63,
      52,   53,   54,   55,   56,   57,   58,   59,   60,   61, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80,    0,    1,    2,    3,    4,    5,    6,    7,    8,    9,   10,   11,   12,   13,   14,
      15,   16,   17,   18,   19,   20,   21,   22,   23,   24,   25, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80,   26,   27,   28,   29,   30,   31,   32,   33,   34,   35,   36,   37,   38,   39,   40,
      41,   42,   43,   44,   45,   46,   47,   48,   49,   50,   51, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
    0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
};

size_t KERNEL_FN(base64_decode)(
    const uint8_t *restrict src,
    size_t n,
    uint8_t *restrict dst,
    size_t capacity
) {
    if (n == 0) {
        return 0;
    }
    if (n < 4u || n % 4u != 0u || n > SIZE_MAX / 4u - 4u || capacity > SIZE_MAX / 4u - 4u || capacity * 4u < n * 3u) {
        return SIZE_MAX;
    }

    const size_t limit = n - 4u;
    size_t sp = 0;
    size_t dp = 0;

    // Non-final quanta: padding '=' maps to B64_INVALID (0x80) and is rejected in one check.
    while (sp + 4u <= limit) {
        const uint8_t v0 = kBase64Inverse[src[sp + 0]];
        const uint8_t v1 = kBase64Inverse[src[sp + 1]];
        const uint8_t v2 = kBase64Inverse[src[sp + 2]];
        const uint8_t v3 = kBase64Inverse[src[sp + 3]];
        if (((v0 | v1 | v2 | v3) & B64_INVALID) != 0u) {
            return SIZE_MAX;
        }
        const uint32_t acc =
            ((uint32_t)v0 << 18) | ((uint32_t)v1 << 12) | ((uint32_t)v2 << 6) | (uint32_t)v3;
        dst[dp + 0] = (uint8_t)(acc >> 16);
        dst[dp + 1] = (uint8_t)(acc >> 8);
        dst[dp + 2] = (uint8_t)acc;
        sp += 4u;
        dp += 3u;
    }

    // Final quantum (sp == n - 4, dp + 3 <= capacity).
    const uint8_t c0 = src[sp + 0];
    const uint8_t c1 = src[sp + 1];
    const uint8_t c2 = src[sp + 2];
    const uint8_t c3 = src[sp + 3];
    const uint8_t v0 = kBase64Inverse[c0];
    const uint8_t v1 = kBase64Inverse[c1];
    if (((v0 | v1) & B64_INVALID) != 0u) {
        return SIZE_MAX;
    }
    const uint32_t prefix = ((uint32_t)v0 << 18) | ((uint32_t)v1 << 12);
    if (c2 == (uint8_t)'=') {
        if (c3 != (uint8_t)'=' || (v1 & 0x0fu) != 0u) {
            return SIZE_MAX;
        }
        dst[dp + 0] = (uint8_t)(prefix >> 16);
        return dp + 1u;
    }
    const uint8_t v2 = kBase64Inverse[c2];
    if ((v2 & B64_INVALID) != 0u) {
        return SIZE_MAX;
    }
    const uint32_t first_three = prefix | ((uint32_t)v2 << 6);
    if (c3 == (uint8_t)'=') {
        if ((v2 & 0x03u) != 0u) {
            return SIZE_MAX;
        }
        dst[dp + 0] = (uint8_t)(first_three >> 16);
        dst[dp + 1] = (uint8_t)(first_three >> 8);
        return dp + 2u;
    }
    const uint8_t v3 = kBase64Inverse[c3];
    if ((v3 & B64_INVALID) != 0u) {
        return SIZE_MAX;
    }
    const uint32_t all_four = first_three | (uint32_t)v3;
    dst[dp + 0] = (uint8_t)(all_four >> 16);
    dst[dp + 1] = (uint8_t)(all_four >> 8);
    dst[dp + 2] = (uint8_t)all_four;
    return dp + 3u;
}
