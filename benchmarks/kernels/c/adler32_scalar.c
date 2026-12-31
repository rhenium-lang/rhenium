// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room RFC 1950 Section 8 scalar Adler-32 checksum (5552-byte chunks).

#include <stddef.h>
#include <stdint.h>

#ifndef KERNEL_SYM_PREFIX
#define KERNEL_SYM_PREFIX c_
#endif
#define KERNEL_CAT2(a, b) a##b
#define KERNEL_CAT(a, b) KERNEL_CAT2(a, b)
#define KERNEL_FN(name) KERNEL_CAT(KERNEL_SYM_PREFIX, name)

enum {
    ADLER32_MOD = 65521u,
    // Maximum chunk length before uint32_t s2 can overflow:
    // after n=5552 bytes from s1,s2 <= 65520, s2 <= 5553*65520 + 255*5552*5553/2 = 4,294,690,200 <= UINT32_MAX.
    ADLER32_NMAX = 5552u,
};

uint32_t KERNEL_FN(adler32_scalar)(const uint8_t *restrict src, size_t n) {
    uint32_t s1 = 1u;
    uint32_t s2 = 0u;
    size_t pos = 0;

    while (pos < n) {
        size_t rem = n - pos;
        size_t chunk = rem < ADLER32_NMAX ? rem : ADLER32_NMAX;
        size_t end = pos + chunk;
        for (size_t i = pos; i < end; ++i) {
            s1 += src[i];
            s2 += s1;
        }
        s1 %= ADLER32_MOD;
        s2 %= ADLER32_MOD;
        pos = end;
    }

    return (s2 << 16) | s1;
}
