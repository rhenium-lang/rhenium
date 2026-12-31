// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room RFC 2083 Section 6.6 PNG Paeth scanline unfilter (RGBA8, bpp = 4).

#include <stddef.h>
#include <stdint.h>

#ifndef KERNEL_SYM_PREFIX
#define KERNEL_SYM_PREFIX c_
#endif
#define KERNEL_CAT2(a, b) a##b
#define KERNEL_CAT(a, b) KERNEL_CAT2(a, b)
#define KERNEL_FN(name) KERNEL_CAT(KERNEL_SYM_PREFIX, name)

size_t KERNEL_FN(png_paeth_unfilter)(
    const uint8_t *restrict filtered,
    size_t filtered_n,
    const uint8_t *restrict previous,
    size_t previous_n,
    uint8_t *restrict dst,
    size_t dst_n
) {
    if (filtered_n != previous_n || filtered_n != dst_n || filtered_n < 4) {
        return 0;
    }

    // First pixel (bpp = 4): left (a) and upper-left (c) are 0, so Paeth(0, b, 0) == b.
    for (size_t i = 0; i < 4; ++i) {
        dst[i] = (uint8_t)(filtered[i] + previous[i]);
    }

    for (size_t i = 4; i < filtered_n; ++i) {
        const int32_t a = (int32_t)dst[i - 4];
        const int32_t b = (int32_t)previous[i];
        const int32_t c = (int32_t)previous[i - 4];
        const int32_t p = a + b - c;
        int32_t pa = p - a;
        if (pa < 0) {
            pa = -pa;
        }
        int32_t pb = p - b;
        if (pb < 0) {
            pb = -pb;
        }
        int32_t pc = p - c;
        if (pc < 0) {
            pc = -pc;
        }
        const int32_t pred = (pa <= pb && pa <= pc) ? a : (pb <= pc ? b : c);
        dst[i] = (uint8_t)(filtered[i] + (uint8_t)pred);
    }

    return filtered_n;
}
