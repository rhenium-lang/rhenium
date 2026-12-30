/* Opt-in portable C11 OS runtime shim for Rhenium `std.io` and `std.os`.
 * Supports POSIX (Linux/macOS/BSD) and Win32 (MinGW64/MSVC) with zero hidden
 * constructors, zero procfs dependencies, and strict `-Wall -Wextra -Wpedantic -Werror`.
 */
#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "rhenium_os.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#else
#include <errno.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#endif

enum {
    RHN_MAX_PATH_BYTES  = 65536,
    RHN_STACK_BUF_BYTES = 1024,
    RHN_IO_CHUNK_MAX    = 0x7fff0000
};

/* Saved process arguments registered once from `main` or `wmain`. */
static int32_t          g_args_mode = 0; /* 0 = uninit, 1 = char**, 2 = wchar_t** */
static int32_t          g_argc      = 0;
static char* const*     g_argv      = NULL;
static uint16_t* const* g_wargv     = NULL;

void rhn_os_set_args(int32_t argc, char* const* argv) {
    g_wargv     = NULL;
    g_args_mode = 1;
    if (argc <= 0 || argv == NULL) {
        g_argc = 0;
        g_argv = NULL;
        return;
    }
    g_argc = argc;
    g_argv = argv;
}

void rhn_os_set_wargs(int32_t argc, uint16_t* const* wargv) {
    g_argv      = NULL;
    g_args_mode = 2;
    if (argc <= 0 || wargv == NULL) {
        g_argc  = 0;
        g_wargv = NULL;
        return;
    }
    g_argc  = argc;
    g_wargv = wargv;
}

size_t rhn_os_arg_count(void) {
    if (g_args_mode == 0 || g_argc <= 0) {
        return 0;
    }
    return (size_t)g_argc;
}

static int rhn_has_embedded_nul(const uint8_t* ptr, size_t len) {
    return len > 0 && memchr(ptr, '\0', len) != NULL;
}

/* =========================================================================
 * Platform-specific implementation: Win32 vs POSIX
 * ========================================================================= */
#ifdef _WIN32

static int32_t rhn_map_win32_io_error(DWORD err) {
    switch (err) {
        case ERROR_SUCCESS:
            return RHN_IO_OK;
        case ERROR_FILE_NOT_FOUND:
        case ERROR_PATH_NOT_FOUND:
        case ERROR_INVALID_DRIVE:
            return RHN_IO_NOT_FOUND;
        case ERROR_ACCESS_DENIED:
        case ERROR_SHARING_VIOLATION:
        case ERROR_LOCK_VIOLATION:
        case ERROR_WRITE_PROTECT:
            return RHN_IO_PERMISSION_DENIED;
        case ERROR_ALREADY_EXISTS:
        case ERROR_FILE_EXISTS:
            return RHN_IO_ALREADY_EXISTS;
        case ERROR_DIRECTORY:
            return RHN_IO_NOT_DIRECTORY;
        case ERROR_FILENAME_EXCED_RANGE:
            return RHN_IO_NAME_TOO_LONG;
        case ERROR_INVALID_HANDLE:
            return RHN_IO_BAD_HANDLE;
        case ERROR_DISK_FULL:
        case ERROR_HANDLE_DISK_FULL:
            return RHN_IO_NO_SPACE;
        case ERROR_TOO_MANY_OPEN_FILES:
        case ERROR_NOT_ENOUGH_MEMORY:
        case ERROR_OUTOFMEMORY:
            return RHN_IO_RESOURCE_EXHAUSTED;
        case ERROR_INVALID_NAME:
        case ERROR_BAD_PATHNAME:
        case ERROR_INVALID_PARAMETER:
            return RHN_IO_INVALID_ARG;
        default:
            return RHN_IO_IO_ERROR;
    }
}

static int rhn_decode_win32_handle(uint64_t handle, HANDLE* out_h) {
    if (handle == 0 || handle == (uint64_t)(uintptr_t)INVALID_HANDLE_VALUE) {
        return 0;
    }
    *out_h = (HANDLE)(uintptr_t)handle;
    return 1;
}

/* Strictly converts a non-empty UTF-8 byte slice (no embedded NUL) into a
 * NUL-terminated UTF-16 buffer. Caller frees `*out_heap` if non-NULL.
 */
static int32_t rhn_utf8_to_wide(
    const uint8_t* src,
    size_t         src_len,
    wchar_t*       stack_buf,
    size_t         stack_cap,
    wchar_t**      out_ptr,
    wchar_t**      out_heap,
    size_t*        out_wlen
) {
    *out_ptr  = NULL;
    *out_heap = NULL;
    if (out_wlen != NULL) {
        *out_wlen = 0;
    }
    if (src_len == 0 || src == NULL || rhn_has_embedded_nul(src, src_len)) {
        return RHN_IO_INVALID_ARG;
    }
    if (src_len > RHN_MAX_PATH_BYTES || src_len > (size_t)INT_MAX) {
        return RHN_IO_NAME_TOO_LONG;
    }
    int need = MultiByteToWideChar(
        CP_UTF8, MB_ERR_INVALID_CHARS, (const char*)src, (int)src_len, NULL, 0
    );
    if (need <= 0) {
        return RHN_IO_INVALID_ARG;
    }
    size_t   total = (size_t)need + 1;
    wchar_t* dst   = stack_buf;
    if (total > stack_cap) {
        dst = (wchar_t*)malloc(total * sizeof(wchar_t));
        if (dst == NULL) {
            return RHN_IO_RESOURCE_EXHAUSTED;
        }
        *out_heap = dst;
    }
    int wrote = MultiByteToWideChar(
        CP_UTF8, MB_ERR_INVALID_CHARS, (const char*)src, (int)src_len, dst, need
    );
    if (wrote <= 0 || wrote != need) {
        free(*out_heap);
        *out_heap = NULL;
        return RHN_IO_INVALID_ARG;
    }
    dst[wrote] = L'\0';
    *out_ptr   = dst;
    if (out_wlen != NULL) {
        *out_wlen = (size_t)wrote;
    }
    return RHN_IO_OK;
}

static int rhn_win32_is_dir(const wchar_t* wpath) {
    DWORD attr = GetFileAttributesW(wpath);
    return attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) != 0;
}

int32_t rhn_os_open_read(const uint8_t* path, size_t path_len, uint64_t* out_handle) {
    if (out_handle == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_handle = 0;

    wchar_t  stack_buf[RHN_STACK_BUF_BYTES];
    wchar_t* wpath = NULL;
    wchar_t* heap  = NULL;
    int32_t  rc    = rhn_utf8_to_wide(
        path, path_len, stack_buf, RHN_STACK_BUF_BYTES, &wpath, &heap, NULL
    );
    if (rc != RHN_IO_OK) {
        return rc;
    }
    HANDLE h = CreateFileW(
        wpath,
        GENERIC_READ,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        NULL,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL,
        NULL
    );
    if (h == INVALID_HANDLE_VALUE || h == NULL) {
        DWORD err = GetLastError();
        int   dir = rhn_win32_is_dir(wpath);
        free(heap);
        return dir ? RHN_IO_IS_DIRECTORY : rhn_map_win32_io_error(err);
    }
    free(heap);
    *out_handle = (uint64_t)(uintptr_t)h;
    return RHN_IO_OK;
}

int32_t rhn_os_create_truncate(const uint8_t* path, size_t path_len, uint64_t* out_handle) {
    if (out_handle == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_handle = 0;

    wchar_t  stack_buf[RHN_STACK_BUF_BYTES];
    wchar_t* wpath = NULL;
    wchar_t* heap  = NULL;
    int32_t  rc    = rhn_utf8_to_wide(
        path, path_len, stack_buf, RHN_STACK_BUF_BYTES, &wpath, &heap, NULL
    );
    if (rc != RHN_IO_OK) {
        return rc;
    }
    HANDLE h = CreateFileW(
        wpath, GENERIC_WRITE, FILE_SHARE_READ, NULL, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, NULL
    );
    if (h == INVALID_HANDLE_VALUE || h == NULL) {
        DWORD err = GetLastError();
        int   dir = rhn_win32_is_dir(wpath);
        free(heap);
        return dir ? RHN_IO_IS_DIRECTORY : rhn_map_win32_io_error(err);
    }
    free(heap);
    *out_handle = (uint64_t)(uintptr_t)h;
    return RHN_IO_OK;
}

int32_t rhn_os_close(uint64_t handle) {
    HANDLE h = INVALID_HANDLE_VALUE;
    if (!rhn_decode_win32_handle(handle, &h)) {
        return RHN_IO_BAD_HANDLE;
    }
    if (!CloseHandle(h)) {
        return rhn_map_win32_io_error(GetLastError());
    }
    return RHN_IO_OK;
}

int32_t rhn_os_read(uint64_t handle, uint8_t* dst, size_t dst_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (dst_len > 0 && dst == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    HANDLE h = INVALID_HANDLE_VALUE;
    if (!rhn_decode_win32_handle(handle, &h)) {
        return RHN_IO_BAD_HANDLE;
    }
    if (dst_len == 0) {
        return RHN_IO_OK;
    }
    DWORD chunk = dst_len > RHN_IO_CHUNK_MAX ? (DWORD)RHN_IO_CHUNK_MAX : (DWORD)dst_len;
    DWORD got   = 0;
    if (!ReadFile(h, dst, chunk, &got, NULL)) {
        DWORD err = GetLastError();
        if (err == ERROR_BROKEN_PIPE || err == ERROR_HANDLE_EOF) {
            *out_n = 0;
            return RHN_IO_OK;
        }
        return rhn_map_win32_io_error(err);
    }
    *out_n = (size_t)got;
    return RHN_IO_OK;
}

static int32_t rhn_win32_write_handle(
    HANDLE h, const uint8_t* src, size_t src_len, size_t* out_n
) {
    *out_n = 0;
    if (src_len == 0) {
        return RHN_IO_OK;
    }
    DWORD chunk = src_len > RHN_IO_CHUNK_MAX ? (DWORD)RHN_IO_CHUNK_MAX : (DWORD)src_len;
    DWORD wrote = 0;
    if (!WriteFile(h, src, chunk, &wrote, NULL)) {
        return rhn_map_win32_io_error(GetLastError());
    }
    *out_n = (size_t)wrote;
    return RHN_IO_OK;
}

int32_t rhn_os_write(uint64_t handle, const uint8_t* src, size_t src_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (src_len > 0 && src == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    HANDLE h = INVALID_HANDLE_VALUE;
    if (!rhn_decode_win32_handle(handle, &h)) {
        return RHN_IO_BAD_HANDLE;
    }
    return rhn_win32_write_handle(h, src, src_len, out_n);
}

int32_t rhn_os_write_std(int32_t which, const uint8_t* src, size_t src_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (src_len > 0 && src == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    DWORD std_id = 0;
    if (which == 1) {
        std_id = STD_OUTPUT_HANDLE;
    } else if (which == 2) {
        std_id = STD_ERROR_HANDLE;
    } else {
        return RHN_IO_INVALID_ARG;
    }
    HANDLE h = GetStdHandle(std_id);
    if (h == NULL || h == INVALID_HANDLE_VALUE) {
        return RHN_IO_BAD_HANDLE;
    }
    return rhn_win32_write_handle(h, src, src_len, out_n);
}

int32_t rhn_os_file_size(uint64_t handle, uint64_t* out_size) {
    if (out_size == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_size = 0;
    HANDLE h  = INVALID_HANDLE_VALUE;
    if (!rhn_decode_win32_handle(handle, &h)) {
        return RHN_IO_BAD_HANDLE;
    }
    if (GetFileType(h) != FILE_TYPE_DISK) {
        return RHN_IO_UNSUPPORTED;
    }
    LARGE_INTEGER li;
    if (!GetFileSizeEx(h, &li)) {
        return rhn_map_win32_io_error(GetLastError());
    }
    if (li.QuadPart < 0) {
        return RHN_IO_UNSUPPORTED;
    }
    *out_size = (uint64_t)li.QuadPart;
    return RHN_IO_OK;
}

static int rhn_win32_is_sep(wchar_t c) {
    return c == L'/' || c == L'\\';
}

static int32_t rhn_win32_mkdir_one(const wchar_t* wpath) {
    if (CreateDirectoryW(wpath, NULL)) {
        return RHN_IO_OK;
    }
    DWORD err = GetLastError();
    if (err == ERROR_ALREADY_EXISTS || err == ERROR_ACCESS_DENIED) {
        if (rhn_win32_is_dir(wpath)) {
            return RHN_IO_OK;
        }
        if (err == ERROR_ALREADY_EXISTS) {
            return RHN_IO_NOT_DIRECTORY;
        }
    }
    return rhn_map_win32_io_error(err);
}

int32_t rhn_os_mkdir_all(const uint8_t* path, size_t path_len) {
    wchar_t  stack_buf[RHN_STACK_BUF_BYTES];
    wchar_t* wpath = NULL;
    wchar_t* heap  = NULL;
    size_t   wlen  = 0;
    int32_t  rc    = rhn_utf8_to_wide(
        path, path_len, stack_buf, RHN_STACK_BUF_BYTES, &wpath, &heap, &wlen
    );
    if (rc != RHN_IO_OK) {
        return rc;
    }

    /* Determine non-creatable prefix (drive root `C:\` or UNC `\\server\share\`). */
    size_t start = 0;
    if (wlen >= 2 && rhn_win32_is_sep(wpath[0]) && rhn_win32_is_sep(wpath[1])) {
        size_t p = 2;
        while (p < wlen && !rhn_win32_is_sep(wpath[p])) {
            ++p;
        }
        while (p < wlen && rhn_win32_is_sep(wpath[p])) {
            ++p;
        }
        while (p < wlen && !rhn_win32_is_sep(wpath[p])) {
            ++p;
        }
        start = p;
    } else if (wlen >= 2 && wpath[1] == L':') {
        start = 2;
    }
    while (start < wlen && rhn_win32_is_sep(wpath[start])) {
        ++start;
    }
    while (wlen > start && rhn_win32_is_sep(wpath[wlen - 1])) {
        wpath[--wlen] = L'\0';
    }
    if (wlen <= start) {
        /* For root-only UNC share paths (`\\server\share`), `GetFileAttributesW`
         * requires a trailing backslash to query the share root cleanly. */
        int ok = 0;
        if (wlen >= 2 && rhn_win32_is_sep(wpath[0]) && rhn_win32_is_sep(wpath[1])
            && !rhn_win32_is_sep(wpath[wlen - 1])) {
            wchar_t* unc = (wchar_t*)malloc((wlen + 2) * sizeof(wchar_t));
            if (unc == NULL) {
                free(heap);
                return RHN_IO_RESOURCE_EXHAUSTED;
            }
            memcpy(unc, wpath, wlen * sizeof(wchar_t));
            unc[wlen]     = L'\\';
            unc[wlen + 1] = L'\0';
            ok            = rhn_win32_is_dir(unc);
            free(unc);
        } else {
            ok = rhn_win32_is_dir(wpath);
        }
        free(heap);
        return ok ? RHN_IO_OK : RHN_IO_NOT_FOUND;
    }

    for (size_t i = start; i < wlen; ++i) {
        if (rhn_win32_is_sep(wpath[i])) {
            wchar_t saved = wpath[i];
            wpath[i]      = L'\0';
            rc            = rhn_win32_mkdir_one(wpath);
            wpath[i]      = saved;
            if (rc != RHN_IO_OK) {
                free(heap);
                return rc;
            }
            while (i + 1 < wlen && rhn_win32_is_sep(wpath[i + 1])) {
                ++i;
            }
        }
    }
    rc = rhn_win32_mkdir_one(wpath);
    free(heap);
    return rc;
}

static int32_t rhn_wide_to_utf8_copy(
    const wchar_t* ws, size_t wlen, uint8_t* dst, size_t dst_len, size_t* out_n
) {
    *out_n = 0;
    if (wlen == 0) {
        return RHN_OS_OK;
    }
    if (wlen > (size_t)INT_MAX) {
        return RHN_OS_INVALID_ENCODING;
    }
    int need = WideCharToMultiByte(
        CP_UTF8, WC_ERR_INVALID_CHARS, ws, (int)wlen, NULL, 0, NULL, NULL
    );
    if (need <= 0) {
        return RHN_OS_INVALID_ENCODING;
    }
    if ((size_t)need > dst_len) {
        return RHN_OS_BUFFER_TOO_SMALL;
    }
    int wrote = WideCharToMultiByte(
        CP_UTF8, WC_ERR_INVALID_CHARS, ws, (int)wlen, (char*)dst, need, NULL, NULL
    );
    if (wrote <= 0 || wrote != need) {
        return RHN_OS_INVALID_ENCODING;
    }
    *out_n = (size_t)wrote;
    return RHN_OS_OK;
}

int32_t rhn_os_arg_copy(size_t idx, uint8_t* dst, size_t dst_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_n = 0;
    if (dst_len > 0 && dst == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    if (g_args_mode == 0) {
        return RHN_OS_NOT_INITIALIZED;
    }
    if (g_argc <= 0 || idx >= (size_t)g_argc) {
        return RHN_OS_OUT_OF_RANGE;
    }
    if (g_args_mode == 1) {
        const char* s = g_argv[idx];
        if (s == NULL) {
            return RHN_OS_INVALID_ARG;
        }
        size_t len = strlen(s);
        if (len > dst_len) {
            return RHN_OS_BUFFER_TOO_SMALL;
        }
        if (len > 0) {
            memcpy(dst, s, len);
        }
        *out_n = len;
        return RHN_OS_OK;
    }
    const wchar_t* ws = (const wchar_t*)g_wargv[idx];
    if (ws == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    return rhn_wide_to_utf8_copy(ws, wcslen(ws), dst, dst_len, out_n);
}

int32_t rhn_os_env_copy(
    const uint8_t* name, size_t name_len, uint8_t* dst, size_t dst_len, size_t* out_n
) {
    if (out_n == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_n = 0;
    if (name_len == 0 || name == NULL || (dst_len > 0 && dst == NULL)) {
        return RHN_OS_INVALID_ARG;
    }
    if (rhn_has_embedded_nul(name, name_len) || memchr(name, '=', name_len) != NULL) {
        return RHN_OS_INVALID_ARG;
    }
    wchar_t  name_stack[RHN_STACK_BUF_BYTES];
    wchar_t* wname = NULL;
    wchar_t* heap  = NULL;
    int32_t  rc    = rhn_utf8_to_wide(
        name, name_len, name_stack, RHN_STACK_BUF_BYTES, &wname, &heap, NULL
    );
    if (rc != RHN_IO_OK) {
        return rc == RHN_IO_RESOURCE_EXHAUSTED ? RHN_OS_SYSTEM_ERROR : RHN_OS_INVALID_ARG;
    }

    DWORD    cap     = 0;
    wchar_t* val_buf = NULL;
    DWORD    got     = 0;
    int32_t  conv_rc = RHN_OS_SYSTEM_ERROR;

    for (int attempt = 0; attempt < 4; ++attempt) {
        SetLastError(ERROR_SUCCESS);
        DWORD need = GetEnvironmentVariableW(wname, val_buf, cap);
        DWORD err  = GetLastError();
        if (need == 0) {
            free(val_buf);
            free(heap);
            if (err == ERROR_ENVVAR_NOT_FOUND) {
                return RHN_OS_NOT_FOUND;
            }
            return err == ERROR_SUCCESS ? RHN_OS_OK : RHN_OS_SYSTEM_ERROR;
        }
        if (val_buf != NULL && need < cap) {
            got     = need;
            conv_rc = rhn_wide_to_utf8_copy(val_buf, (size_t)got, dst, dst_len, out_n);
            free(val_buf);
            free(heap);
            return conv_rc;
        }
        wchar_t* next_buf = (wchar_t*)malloc((size_t)need * sizeof(wchar_t));
        free(val_buf);
        val_buf = next_buf;
        if (val_buf == NULL) {
            free(heap);
            return RHN_OS_SYSTEM_ERROR;
        }
        cap = need;
    }
    free(val_buf);
    free(heap);
    return RHN_OS_SYSTEM_ERROR;
}

/* Exact overflow-free floor((rem * mult) / denom) for rem < denom and denom > 0. */
static uint64_t rhn_muldiv_u64(uint64_t rem, uint64_t mult, uint64_t denom) {
    uint64_t q = 0;
    uint64_t r = 0;
    for (int bit = 63; bit >= 0; --bit) {
        uint64_t mbit = (mult >> (unsigned)bit) & UINT64_C(1);
        /* Double (q, r) with carry out of r handled without overflow: */
        uint64_t add_r = (mbit != 0) ? rem : 0;
        /* r = 2*r + add_r; reduce modulo denom at each step. */
        q <<= 1;
        if (r >= denom - r) {
            r = r - (denom - r);
            q += 1;
        } else {
            r = r + r;
        }
        if (add_r >= denom - r) {
            r = add_r - (denom - r);
            q += 1;
        } else {
            r = r + add_r;
        }
    }
    return q;
}

int32_t rhn_os_monotonic_ns(uint64_t* out_ns) {
    if (out_ns == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_ns = 0;
    LARGE_INTEGER freq;
    LARGE_INTEGER ctr;
    if (!QueryPerformanceFrequency(&freq) || !QueryPerformanceCounter(&ctr)) {
        return RHN_OS_SYSTEM_ERROR;
    }
    if (freq.QuadPart <= 0 || ctr.QuadPart < 0) {
        return RHN_OS_SYSTEM_ERROR;
    }
    uint64_t       t      = (uint64_t)ctr.QuadPart;
    uint64_t       f      = (uint64_t)freq.QuadPart;
    const uint64_t kNsSec = UINT64_C(1000000000);
    uint64_t       sec    = t / f;
    uint64_t       rem    = t % f;
    uint64_t       sub_ns = rhn_muldiv_u64(rem, kNsSec, f);
    if (sec > (UINT64_MAX - sub_ns) / kNsSec) {
        return RHN_OS_SYSTEM_ERROR;
    }
    *out_ns = sec * kNsSec + sub_ns;
    return RHN_OS_OK;
}

#else /* POSIX */

static int32_t rhn_map_errno_io(int err) {
    switch (err) {
        case 0:
            return RHN_IO_OK;
        case ENOENT:
            return RHN_IO_NOT_FOUND;
        case EACCES:
        case EPERM:
        case EROFS:
            return RHN_IO_PERMISSION_DENIED;
        case EEXIST:
            return RHN_IO_ALREADY_EXISTS;
        case ENOTDIR:
            return RHN_IO_NOT_DIRECTORY;
        case EISDIR:
            return RHN_IO_IS_DIRECTORY;
        case ENAMETOOLONG:
            return RHN_IO_NAME_TOO_LONG;
        case EBADF:
            return RHN_IO_BAD_HANDLE;
        case ENOSPC:
#ifdef EDQUOT
        case EDQUOT:
#endif
            return RHN_IO_NO_SPACE;
        case EMFILE:
        case ENFILE:
        case ENOMEM:
            return RHN_IO_RESOURCE_EXHAUSTED;
        case EINVAL:
            return RHN_IO_INVALID_ARG;
        case ESPIPE:
#ifdef EOPNOTSUPP
        case EOPNOTSUPP:
#endif
            return RHN_IO_UNSUPPORTED;
        default:
            return RHN_IO_IO_ERROR;
    }
}

static uint64_t rhn_encode_fd(int fd) {
    return fd < 0 ? 0 : (uint64_t)fd + UINT64_C(1);
}

static int rhn_decode_fd(uint64_t handle, int* out_fd) {
    if (handle == 0 || handle > (uint64_t)INT_MAX + UINT64_C(1)) {
        return 0;
    }
    *out_fd = (int)(handle - UINT64_C(1));
    return 1;
}

/* Copies a non-empty byte slice without embedded NUL into a NUL-terminated C string. */
static int32_t rhn_copy_cstr(
    const uint8_t* src,
    size_t         src_len,
    char*          stack_buf,
    size_t         stack_cap,
    char**         out_ptr,
    char**         out_heap
) {
    *out_ptr  = NULL;
    *out_heap = NULL;
    if (src_len == 0 || src == NULL || rhn_has_embedded_nul(src, src_len)) {
        return RHN_IO_INVALID_ARG;
    }
    if (src_len > RHN_MAX_PATH_BYTES) {
        return RHN_IO_NAME_TOO_LONG;
    }
    char* dst = stack_buf;
    if (src_len + 1 > stack_cap) {
        dst = (char*)malloc(src_len + 1);
        if (dst == NULL) {
            return RHN_IO_RESOURCE_EXHAUSTED;
        }
        *out_heap = dst;
    }
    memcpy(dst, src, src_len);
    dst[src_len] = '\0';
    *out_ptr     = dst;
    return RHN_IO_OK;
}

int32_t rhn_os_open_read(const uint8_t* path, size_t path_len, uint64_t* out_handle) {
    if (out_handle == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_handle = 0;

    char  stack_buf[RHN_STACK_BUF_BYTES];
    char* cpath = NULL;
    char* heap  = NULL;
    int32_t rc  = rhn_copy_cstr(path, path_len, stack_buf, sizeof(stack_buf), &cpath, &heap);
    if (rc != RHN_IO_OK) {
        return rc;
    }

    int fd = -1;
    do {
        fd = open(cpath, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    int saved_err = errno;
    free(heap);
    if (fd < 0) {
        return rhn_map_errno_io(saved_err);
    }

    struct stat st;
    if (fstat(fd, &st) != 0) {
        saved_err = errno;
        (void)close(fd);
        return rhn_map_errno_io(saved_err);
    }
    if (S_ISDIR(st.st_mode)) {
        (void)close(fd);
        return RHN_IO_IS_DIRECTORY;
    }

    *out_handle = rhn_encode_fd(fd);
    return RHN_IO_OK;
}

int32_t rhn_os_create_truncate(const uint8_t* path, size_t path_len, uint64_t* out_handle) {
    if (out_handle == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_handle = 0;

    char  stack_buf[RHN_STACK_BUF_BYTES];
    char* cpath = NULL;
    char* heap  = NULL;
    int32_t rc  = rhn_copy_cstr(path, path_len, stack_buf, sizeof(stack_buf), &cpath, &heap);
    if (rc != RHN_IO_OK) {
        return rc;
    }

    int fd = -1;
    do {
        fd = open(cpath, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, (mode_t)0666);
    } while (fd < 0 && errno == EINTR);
    int saved_err = errno;
    free(heap);
    if (fd < 0) {
        return rhn_map_errno_io(saved_err);
    }
    *out_handle = rhn_encode_fd(fd);
    return RHN_IO_OK;
}

int32_t rhn_os_close(uint64_t handle) {
    int fd = -1;
    if (!rhn_decode_fd(handle, &fd)) {
        return RHN_IO_BAD_HANDLE;
    }
    /* Do not retry `close` on EINTR: on Linux the descriptor is already released. */
    if (close(fd) != 0) {
        return rhn_map_errno_io(errno);
    }
    return RHN_IO_OK;
}

int32_t rhn_os_read(uint64_t handle, uint8_t* dst, size_t dst_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (dst_len > 0 && dst == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    int fd = -1;
    if (!rhn_decode_fd(handle, &fd)) {
        return RHN_IO_BAD_HANDLE;
    }
    if (dst_len == 0) {
        return RHN_IO_OK;
    }
    size_t  chunk = dst_len > RHN_IO_CHUNK_MAX ? (size_t)RHN_IO_CHUNK_MAX : dst_len;
    ssize_t got   = 0;
    do {
        got = read(fd, dst, chunk);
    } while (got < 0 && errno == EINTR);
    if (got < 0) {
        return rhn_map_errno_io(errno);
    }
    *out_n = (size_t)got;
    return RHN_IO_OK;
}

static int32_t rhn_posix_write_fd(int fd, const uint8_t* src, size_t src_len, size_t* out_n) {
    *out_n = 0;
    if (src_len == 0) {
        return RHN_IO_OK;
    }
    size_t  chunk = src_len > RHN_IO_CHUNK_MAX ? (size_t)RHN_IO_CHUNK_MAX : src_len;
    ssize_t wrote = 0;
    do {
        wrote = write(fd, src, chunk);
    } while (wrote < 0 && errno == EINTR);
    if (wrote < 0) {
        return rhn_map_errno_io(errno);
    }
    *out_n = (size_t)wrote;
    return RHN_IO_OK;
}

int32_t rhn_os_write(uint64_t handle, const uint8_t* src, size_t src_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (src_len > 0 && src == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    int fd = -1;
    if (!rhn_decode_fd(handle, &fd)) {
        return RHN_IO_BAD_HANDLE;
    }
    return rhn_posix_write_fd(fd, src, src_len, out_n);
}

int32_t rhn_os_write_std(int32_t which, const uint8_t* src, size_t src_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_n = 0;
    if (src_len > 0 && src == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    int fd = -1;
    if (which == 1) {
        fd = STDOUT_FILENO;
    } else if (which == 2) {
        fd = STDERR_FILENO;
    } else {
        return RHN_IO_INVALID_ARG;
    }
    return rhn_posix_write_fd(fd, src, src_len, out_n);
}

int32_t rhn_os_file_size(uint64_t handle, uint64_t* out_size) {
    if (out_size == NULL) {
        return RHN_IO_INVALID_ARG;
    }
    *out_size = 0;
    int fd    = -1;
    if (!rhn_decode_fd(handle, &fd)) {
        return RHN_IO_BAD_HANDLE;
    }
    struct stat st;
    if (fstat(fd, &st) != 0) {
        return rhn_map_errno_io(errno);
    }
    if (S_ISDIR(st.st_mode)) {
        return RHN_IO_IS_DIRECTORY;
    }
    if (!S_ISREG(st.st_mode) || st.st_size < 0) {
        return RHN_IO_UNSUPPORTED;
    }
    *out_size = (uint64_t)st.st_size;
    return RHN_IO_OK;
}

static int32_t rhn_posix_mkdir_one(const char* cpath) {
    if (mkdir(cpath, (mode_t)0777) == 0) {
        return RHN_IO_OK;
    }
    int saved_err = errno;
    if (saved_err == EEXIST || saved_err == EISDIR) {
        struct stat st;
        if (stat(cpath, &st) == 0) {
            return S_ISDIR(st.st_mode) ? RHN_IO_OK : RHN_IO_NOT_DIRECTORY;
        }
        return rhn_map_errno_io(errno);
    }
    return rhn_map_errno_io(saved_err);
}

int32_t rhn_os_mkdir_all(const uint8_t* path, size_t path_len) {
    char  stack_buf[RHN_STACK_BUF_BYTES];
    char* cpath = NULL;
    char* heap  = NULL;
    int32_t rc  = rhn_copy_cstr(path, path_len, stack_buf, sizeof(stack_buf), &cpath, &heap);
    if (rc != RHN_IO_OK) {
        return rc;
    }

    size_t len = path_len;
    while (len > 1 && cpath[len - 1] == '/') {
        cpath[--len] = '\0';
    }
    if (len == 1 && cpath[0] == '/') {
        free(heap);
        return RHN_IO_OK;
    }

    size_t start = (cpath[0] == '/') ? 1 : 0;
    for (size_t i = start; i < len; ++i) {
        if (cpath[i] == '/') {
            cpath[i] = '\0';
            rc       = rhn_posix_mkdir_one(cpath);
            cpath[i] = '/';
            if (rc != RHN_IO_OK) {
                free(heap);
                return rc;
            }
            while (i + 1 < len && cpath[i + 1] == '/') {
                ++i;
            }
        }
    }
    rc = rhn_posix_mkdir_one(cpath);
    free(heap);
    return rc;
}

int32_t rhn_os_arg_copy(size_t idx, uint8_t* dst, size_t dst_len, size_t* out_n) {
    if (out_n == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_n = 0;
    if (dst_len > 0 && dst == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    if (g_args_mode == 0) {
        return RHN_OS_NOT_INITIALIZED;
    }
    if (g_args_mode != 1) {
        return RHN_OS_INVALID_ENCODING;
    }
    if (g_argc <= 0 || idx >= (size_t)g_argc) {
        return RHN_OS_OUT_OF_RANGE;
    }
    const char* s = g_argv[idx];
    if (s == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    size_t len = strlen(s);
    if (len > dst_len) {
        return RHN_OS_BUFFER_TOO_SMALL;
    }
    if (len > 0) {
        memcpy(dst, s, len);
    }
    *out_n = len;
    return RHN_OS_OK;
}

int32_t rhn_os_env_copy(
    const uint8_t* name, size_t name_len, uint8_t* dst, size_t dst_len, size_t* out_n
) {
    if (out_n == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_n = 0;
    if (name_len == 0 || name == NULL || (dst_len > 0 && dst == NULL)) {
        return RHN_OS_INVALID_ARG;
    }
    if (rhn_has_embedded_nul(name, name_len) || memchr(name, '=', name_len) != NULL) {
        return RHN_OS_INVALID_ARG;
    }
    char  stack_buf[RHN_STACK_BUF_BYTES];
    char* cname = NULL;
    char* heap  = NULL;
    int32_t rc  = rhn_copy_cstr(name, name_len, stack_buf, sizeof(stack_buf), &cname, &heap);
    if (rc != RHN_IO_OK) {
        return rc == RHN_IO_RESOURCE_EXHAUSTED ? RHN_OS_SYSTEM_ERROR : RHN_OS_INVALID_ARG;
    }
    const char* val = getenv(cname);
    free(heap);
    if (val == NULL) {
        return RHN_OS_NOT_FOUND;
    }
    size_t vlen = strlen(val);
    if (vlen > dst_len) {
        return RHN_OS_BUFFER_TOO_SMALL;
    }
    if (vlen > 0) {
        memcpy(dst, val, vlen);
    }
    *out_n = vlen;
    return RHN_OS_OK;
}

int32_t rhn_os_monotonic_ns(uint64_t* out_ns) {
    if (out_ns == NULL) {
        return RHN_OS_INVALID_ARG;
    }
    *out_ns = 0;
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return RHN_OS_SYSTEM_ERROR;
    }
    if (ts.tv_sec < 0 || ts.tv_nsec < 0 || ts.tv_nsec >= 1000000000L) {
        return RHN_OS_SYSTEM_ERROR;
    }
    const uint64_t kNsSec = UINT64_C(1000000000);
    uint64_t       sec    = (uint64_t)ts.tv_sec;
    uint64_t       nsec   = (uint64_t)ts.tv_nsec;
    if (sec > (UINT64_MAX - nsec) / kNsSec) {
        return RHN_OS_SYSTEM_ERROR;
    }
    *out_ns = sec * kNsSec + nsec;
    return RHN_OS_OK;
}

#endif /* _WIN32 */
