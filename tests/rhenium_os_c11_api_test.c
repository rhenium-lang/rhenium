/* Strict C11 compatibility smoke test for `runtime/rhenium_os.h`.
 * Verifies ordinary `char** argv` and `uint16_t** wargv` bind cleanly to
 * `rhn_os_set_args` / `rhn_os_set_wargs` under `-std=c11 -Wall -Wextra -Wpedantic -Werror`.
 */
#include "rhenium_os.h"

#include <stdint.h>
#include <string.h>

int main(int argc, char** argv) {
    uint16_t  w0[2]    = {'a', 0};
    uint16_t* wargv[2] = {w0, NULL};
    rhn_os_set_wargs(1, wargv);
    rhn_os_set_args(argc, argv);

    if (argc > 0 && rhn_os_arg_count() != (size_t)argc) {
        return 1;
    }
    uint8_t buf[256];
    size_t  n = 0;
    if (argc > 0 && argv != NULL && argv[0] != NULL) {
        size_t  need = strlen(argv[0]);
        int32_t rc   = rhn_os_arg_copy(0, buf, sizeof(buf), &n);
        if (need <= sizeof(buf) && (rc != RHN_OS_OK || n != need)) {
            return 2;
        }
    }
    uint64_t ts = 0;
    if (rhn_os_monotonic_ns(&ts) != RHN_OS_OK || ts == 0) {
        return 3;
    }
    return 0;
}
