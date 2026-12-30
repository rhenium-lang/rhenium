#ifndef RHENIUM_RUNTIME_OS_H
#define RHENIUM_RUNTIME_OS_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status codes matching `std.io.IoError` (`0` = ok). */
enum {
    RHN_IO_OK                 = 0,
    RHN_IO_INVALID_ARG        = 1,
    RHN_IO_NOT_FOUND          = 2,
    RHN_IO_PERMISSION_DENIED  = 3,
    RHN_IO_ALREADY_EXISTS     = 4,
    RHN_IO_NOT_DIRECTORY      = 5,
    RHN_IO_IS_DIRECTORY       = 6,
    RHN_IO_NAME_TOO_LONG      = 7,
    RHN_IO_BAD_HANDLE         = 8,
    RHN_IO_BUFFER_TOO_SMALL   = 9,
    RHN_IO_NO_SPACE           = 10,
    RHN_IO_RESOURCE_EXHAUSTED = 11,
    RHN_IO_UNSUPPORTED        = 12,
    RHN_IO_IO_ERROR           = 13
};

/* Status codes matching `std.os.OsError` (`0` = ok). */
enum {
    RHN_OS_OK               = 0,
    RHN_OS_INVALID_ARG      = 1,
    RHN_OS_OUT_OF_RANGE     = 2,
    RHN_OS_NOT_FOUND        = 3,
    RHN_OS_BUFFER_TOO_SMALL = 4,
    RHN_OS_INVALID_ENCODING = 5,
    RHN_OS_NOT_INITIALIZED  = 6,
    RHN_OS_SYSTEM_ERROR     = 7
};

/* File & standard-stream operations (backed by POSIX or Win32). */
int32_t rhn_os_open_read(const uint8_t* path, size_t path_len, uint64_t* out_handle);
int32_t rhn_os_create_truncate(const uint8_t* path, size_t path_len, uint64_t* out_handle);
int32_t rhn_os_close(uint64_t handle);
int32_t rhn_os_read(uint64_t handle, uint8_t* dst, size_t dst_len, size_t* out_n);
int32_t rhn_os_write(uint64_t handle, const uint8_t* src, size_t src_len, size_t* out_n);
int32_t rhn_os_write_std(int32_t which, const uint8_t* src, size_t src_len, size_t* out_n);
int32_t rhn_os_file_size(uint64_t handle, uint64_t* out_size);
int32_t rhn_os_mkdir_all(const uint8_t* path, size_t path_len);

/* Process arguments, environment, and monotonic clock. */
void    rhn_os_set_args(int32_t argc, char* const* argv);
void    rhn_os_set_wargs(int32_t argc, uint16_t* const* wargv);
size_t  rhn_os_arg_count(void);
int32_t rhn_os_arg_copy(size_t idx, uint8_t* dst, size_t dst_len, size_t* out_n);
int32_t rhn_os_env_copy(
    const uint8_t* name,
    size_t         name_len,
    uint8_t*       dst,
    size_t         dst_len,
    size_t*        out_n
);
int32_t rhn_os_monotonic_ns(uint64_t* out_ns);

#ifdef __cplusplus
}
#endif

#endif /* RHENIUM_RUNTIME_OS_H */
