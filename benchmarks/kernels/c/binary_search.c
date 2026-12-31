// SPDX-License-Identifier: Apache-2.0 OR MIT
// Clean-room half-open lower-bound binary search over sorted uint64_t[].

#include <stddef.h>
#include <stdint.h>

#ifndef KERNEL_SYM_PREFIX
#define KERNEL_SYM_PREFIX c_
#endif
#define KERNEL_CAT2(a, b) a##b
#define KERNEL_CAT(a, b) KERNEL_CAT2(a, b)
#define KERNEL_FN(name) KERNEL_CAT(KERNEL_SYM_PREFIX, name)

size_t KERNEL_FN(binary_search)(const uint64_t *restrict values, size_t n, uint64_t key) {
    size_t lo = 0;
    size_t hi = n;
    while (lo < hi) {
        const size_t mid = lo + (hi - lo) / 2u;
        if (values[mid] < key) {
            lo = mid + 1u;
        } else {
            hi = mid;
        }
    }
    return lo;
}
