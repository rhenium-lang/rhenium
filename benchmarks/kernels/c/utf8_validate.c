// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room strict RFC 3629 Section 4 scalar UTF-8 validator.

#include <stddef.h>
#include <stdint.h>

#ifndef KERNEL_SYM_PREFIX
#define KERNEL_SYM_PREFIX c_
#endif
#define KERNEL_CAT2(a, b) a##b
#define KERNEL_CAT(a, b) KERNEL_CAT2(a, b)
#define KERNEL_FN(name) KERNEL_CAT(KERNEL_SYM_PREFIX, name)

static inline int is_cont(uint8_t b) {
    return b >= 0x80u && b <= 0xbfu;
}

uint32_t KERNEL_FN(utf8_validate)(const uint8_t *restrict src, size_t n) {
    if (n > SIZE_MAX - 4u) {
        return 0u;
    }
    size_t i = 0;
    while (i < n) {
        const uint8_t b0 = src[i];
        if (b0 < 0x80u) {
            i += 1u;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 1u >= n || !is_cont(src[i + 1u])) {
                return 0u;
            }
            i += 2u;
        } else if (b0 == 0xe0u) {
            if (i + 2u >= n || src[i + 1u] < 0xa0u || src[i + 1u] > 0xbfu || !is_cont(src[i + 2u])) {
                return 0u;
            }
            i += 3u;
        } else if ((b0 >= 0xe1u && b0 <= 0xecu) || (b0 >= 0xeeu && b0 <= 0xefu)) {
            if (i + 2u >= n || !is_cont(src[i + 1u]) || !is_cont(src[i + 2u])) {
                return 0u;
            }
            i += 3u;
        } else if (b0 == 0xedu) {
            if (i + 2u >= n || src[i + 1u] < 0x80u || src[i + 1u] > 0x9fu || !is_cont(src[i + 2u])) {
                return 0u;
            }
            i += 3u;
        } else if (b0 == 0xf0u) {
            if (
                i + 3u >= n || src[i + 1u] < 0x90u || src[i + 1u] > 0xbfu || !is_cont(src[i + 2u]) || !is_cont(src[i + 3u])
            ) {
                return 0u;
            }
            i += 4u;
        } else if (b0 >= 0xf1u && b0 <= 0xf3u) {
            if (i + 3u >= n || !is_cont(src[i + 1u]) || !is_cont(src[i + 2u]) || !is_cont(src[i + 3u])) {
                return 0u;
            }
            i += 4u;
        } else if (b0 == 0xf4u) {
            if (
                i + 3u >= n || src[i + 1u] < 0x80u || src[i + 1u] > 0x8fu || !is_cont(src[i + 2u]) || !is_cont(src[i + 3u])
            ) {
                return 0u;
            }
            i += 4u;
        } else {
            return 0u;
        }
    }
    return 1u;
}
