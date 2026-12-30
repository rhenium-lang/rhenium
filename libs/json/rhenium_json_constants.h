#ifndef RHENIUM_JSON_CONSTANTS_H
#define RHENIUM_JSON_CONSTANTS_H

#include "rhenium_json.h"

#include <stddef.h>
#include <stdint.h>

/* Hard static resource limits enforced by `rhn_json_parse` and `rhn_json_serialize`. */
#define RHN_JSON_MAX_DEPTH        64u
#define RHN_JSON_MAX_INPUT_BYTES  67108864u  /* 64 MiB */
#define RHN_JSON_MAX_TOKENS       16777216u  /* 16M tokens */
#define RHN_JSON_MAX_OUTPUT_BYTES 268435456u /* 256 MiB */

/* Backing-buffer provenance flags stored in `JsonToken.flags` for STRING, KEY, and FLOAT. */
#define RHN_JSON_SRC_INPUT 0u
#define RHN_JSON_SRC_POOL  1u

/* Serializer flags passed to `rhn_json_serialize(..., flags, ...)`. */
#define RHN_JSON_WRITE_STRICT_UTF8          0u
#define RHN_JSON_WRITE_REPLACE_INVALID_UTF8 1u

/* Canonical flat-tape token tags stored in `JsonToken.tag`. */
#define RHN_JSON_TOK_NULL         0u
#define RHN_JSON_TOK_BOOL         1u
#define RHN_JSON_TOK_INT          2u
#define RHN_JSON_TOK_UINT         3u
#define RHN_JSON_TOK_FLOAT        4u
#define RHN_JSON_TOK_STRING       5u
#define RHN_JSON_TOK_KEY          6u
#define RHN_JSON_TOK_ARRAY_BEGIN  7u
#define RHN_JSON_TOK_ARRAY_END    8u
#define RHN_JSON_TOK_OBJECT_BEGIN 9u
#define RHN_JSON_TOK_OBJECT_END   10u

/* Status / error codes returned by `rhn_json_parse` and `rhn_json_serialize`. */
#define RHN_JSON_OK                    0u
#define RHN_JSON_ERR_BUF_TOO_SMALL     1u
#define RHN_JSON_ERR_UNEXPECTED_EOF    2u
#define RHN_JSON_ERR_UNEXPECTED_TOKEN  3u
#define RHN_JSON_ERR_TRAILING_DATA     4u
#define RHN_JSON_ERR_DEPTH_LIMIT       5u
#define RHN_JSON_ERR_INVALID_ESCAPE    6u
#define RHN_JSON_ERR_INVALID_SURROGATE 7u
#define RHN_JSON_ERR_UNESCAPED_CONTROL 8u
#define RHN_JSON_ERR_INVALID_UTF8      9u
#define RHN_JSON_ERR_INVALID_NUMBER    10u
#define RHN_JSON_ERR_LIMIT_EXCEEDED    11u
#define RHN_JSON_ERR_MALFORMED_TAPE    12u

/*
 * Foreign Caller Contract (64-bit ABI):
 * 1. Every nonempty slice must address live, aligned storage for at least its declared count
 *    (with `tokens_len <= SIZE_MAX / sizeof(JsonToken)`).
 * 2. All writable output regions (`tokens`, `str_pool`, `output`, `out_info`) must be mutually
 *    disjoint and disjoint from all read-only input slices (`noalias`).
 * 3. For empty slices (`len == 0`), pass non-null typed sentinel storage (writable for mutable).
 * 4. Keep `input`, `str_pool`, and `tokens` immutable between a `RHN_JSON_ERR_BUF_TOO_SMALL`
 *    measurement pass and its retry pass.
 * 5. Input-backed tokens (`flags == RHN_JSON_SRC_INPUT`) remain valid only while `input` stays
 *    alive and unmodified.
 * 6. Both entrypoints initialize all fields of `*out_info` (including `reserved = 0`) before any
 *    return; output buffers must be treated as uncommitted on any non-`RHN_JSON_OK` return.
 */

#ifdef __cplusplus
#define RHN_JSON_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#define RHN_JSON_ALIGNOF(T)               alignof(T)
#else
#define RHN_JSON_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#define RHN_JSON_ALIGNOF(T)               _Alignof(T)
#endif

RHN_JSON_STATIC_ASSERT(sizeof(size_t) == 8, "Rhenium JSON ABI requires 64-bit size_t");
RHN_JSON_STATIC_ASSERT(sizeof(JsonToken) == 24, "JsonToken must be 24 bytes with zero padding");
RHN_JSON_STATIC_ASSERT(RHN_JSON_ALIGNOF(JsonToken) == 8, "JsonToken must be 8-byte aligned");
RHN_JSON_STATIC_ASSERT(offsetof(JsonToken, tag) == 0, "JsonToken.tag offset mismatch");
RHN_JSON_STATIC_ASSERT(offsetof(JsonToken, flags) == 4, "JsonToken.flags offset mismatch");
RHN_JSON_STATIC_ASSERT(offsetof(JsonToken, a) == 8, "JsonToken.a offset mismatch");
RHN_JSON_STATIC_ASSERT(offsetof(JsonToken, b) == 16, "JsonToken.b offset mismatch");

RHN_JSON_STATIC_ASSERT(sizeof(JsonParseInfo) == 32, "JsonParseInfo must be 32 bytes");
RHN_JSON_STATIC_ASSERT(RHN_JSON_ALIGNOF(JsonParseInfo) == 8, "JsonParseInfo must be 8-byte aligned");
RHN_JSON_STATIC_ASSERT(offsetof(JsonParseInfo, token_count) == 0, "JsonParseInfo.token_count offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonParseInfo, string_bytes) == 8, "JsonParseInfo.string_bytes offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonParseInfo, error_offset) == 16, "JsonParseInfo.error_offset offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonParseInfo, max_depth_seen) == 24, "JsonParseInfo.max_depth_seen offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonParseInfo, reserved) == 28, "JsonParseInfo.reserved offset");

RHN_JSON_STATIC_ASSERT(sizeof(JsonWriteInfo) == 32, "JsonWriteInfo must be 32 bytes");
RHN_JSON_STATIC_ASSERT(RHN_JSON_ALIGNOF(JsonWriteInfo) == 8, "JsonWriteInfo must be 8-byte aligned");
RHN_JSON_STATIC_ASSERT(offsetof(JsonWriteInfo, bytes_needed) == 0, "JsonWriteInfo.bytes_needed offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonWriteInfo, bytes_written) == 8, "JsonWriteInfo.bytes_written offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonWriteInfo, error_index) == 16, "JsonWriteInfo.error_index offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonWriteInfo, error_byte) == 24, "JsonWriteInfo.error_byte offset");
RHN_JSON_STATIC_ASSERT(offsetof(JsonWriteInfo, reserved) == 28, "JsonWriteInfo.reserved offset");

#undef RHN_JSON_ALIGNOF
#undef RHN_JSON_STATIC_ASSERT

#endif /* RHENIUM_JSON_CONSTANTS_H */
