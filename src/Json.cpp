#include "Json.h"

#include "rhenium_json.h"
#include "rhenium_json_constants.h"

#include <algorithm>
#include <charconv>
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <limits>
#include <locale>
#include <ostream>
#include <sstream>
#include <type_traits>
#include <utility>

#if defined(__APPLE__)
#include <xlocale.h>
#elif !defined(_WIN32)
#include <locale.h>
#endif

namespace Rhenium
{
	struct JsonTapeHelper
	{
		static JsonValue MakeSortedObject(JsonValue::ObjectStorage members) noexcept
		{
			return JsonValue::FromSortedObject(std::move(members));
		}
	};

	namespace
	{
		const char* StatusMessage(std::uint32_t code) noexcept
		{
			switch (code)
			{
				case RHN_JSON_OK: return "ok";
				case RHN_JSON_ERR_BUF_TOO_SMALL: return "buffer too small";
				case RHN_JSON_ERR_UNEXPECTED_EOF: return "unexpected end of input";
				case RHN_JSON_ERR_UNEXPECTED_TOKEN: return "unexpected token";
				case RHN_JSON_ERR_TRAILING_DATA: return "trailing data after JSON value";
				case RHN_JSON_ERR_DEPTH_LIMIT: return "maximum nesting depth exceeded";
				case RHN_JSON_ERR_INVALID_ESCAPE: return "invalid string escape sequence";
				case RHN_JSON_ERR_INVALID_SURROGATE: return "invalid UTF-16 surrogate pair";
				case RHN_JSON_ERR_UNESCAPED_CONTROL: return "unescaped control character in string";
				case RHN_JSON_ERR_INVALID_UTF8: return "invalid UTF-8 byte sequence";
				case RHN_JSON_ERR_INVALID_NUMBER: return "invalid JSON number";
				case RHN_JSON_ERR_LIMIT_EXCEEDED: return "JSON size or token limit exceeded";
				case RHN_JSON_ERR_MALFORMED_TAPE: return "malformed JSON token tape";
				default: return "unknown JSON error";
			}
		}

		bool CheckedMul(std::size_t a, std::size_t b, std::size_t& out) noexcept
		{
			if (a != 0 && b > std::numeric_limits<std::size_t>::max() / a)
				return false;
			out = a * b;
			return true;
		}

		bool CheckedAdd(std::size_t a, std::size_t b, std::size_t& out) noexcept
		{
			if (b > std::numeric_limits<std::size_t>::max() - a)
				return false;
			out = a + b;
			return true;
		}

		template<typename T, typename = void>
		struct HasFloatFromChars : std::false_type
		{};

		template<typename T>
		struct HasFloatFromChars<
			T,
			std::void_t<decltype(std::from_chars(
				std::declval<const char*>(),
				std::declval<const char*>(),
				std::declval<T&>()
			))>> : std::true_type
		{};

		template<typename T, typename = void>
		struct HasFloatToChars : std::false_type
		{};

		template<typename T>
		struct HasFloatToChars<
			T,
			std::void_t<decltype(std::to_chars(
				std::declval<char*>(),
				std::declval<char*>(),
				std::declval<T>()
			))>> : std::true_type
		{};

// On macOS, newer upstream/Homebrew libc++ headers declare floating-point
// `std::from_chars`/`std::to_chars` backed by out-of-line runtime symbols
// (`std::__1::__from_chars_floating_point`) absent from Apple's system `/usr/lib/libc++.1.dylib`,
// and older Apple SDK deployment targets fail availability checks even when SFINAE detects
// the declarations. Use the locale-independent C-locale fallback unconditionally on `__APPLE__`.
#if defined(__APPLE__) && defined(_LIBCPP_VERSION)
#define RHENIUM_LIBCPP_CAN_FLOAT_FROM_CHARS 0
#elif defined(_LIBCPP_VERSION) && defined(_LIBCPP_AVAILABILITY_HAS_FROM_CHARS_FLOATING_POINT)
#define RHENIUM_LIBCPP_CAN_FLOAT_FROM_CHARS (_LIBCPP_AVAILABILITY_HAS_FROM_CHARS_FLOATING_POINT)
#else
#define RHENIUM_LIBCPP_CAN_FLOAT_FROM_CHARS 1
#endif

#if defined(__APPLE__) && defined(_LIBCPP_VERSION)
#define RHENIUM_LIBCPP_CAN_FLOAT_TO_CHARS 0
#elif defined(_LIBCPP_VERSION) && defined(_LIBCPP_AVAILABILITY_HAS_TO_CHARS_FLOATING_POINT)
#define RHENIUM_LIBCPP_CAN_FLOAT_TO_CHARS (_LIBCPP_AVAILABILITY_HAS_TO_CHARS_FLOATING_POINT)
#else
#define RHENIUM_LIBCPP_CAN_FLOAT_TO_CHARS 1
#endif

		bool MantissaHasNonZeroDigit(std::string_view lexeme) noexcept
		{
			for (char c: lexeme)
			{
				if (c == 'e' || c == 'E')
					break;
				if (c >= '1' && c <= '9')
					return true;
			}
			return false;
		}

		template<typename FloatT>
		bool TryFromCharsFloat(
			std::string_view lexeme,
			FloatT&          out_val,
			bool&            attempted,
			bool&            out_of_range
		) noexcept
		{
			out_of_range = false;
#if RHENIUM_LIBCPP_CAN_FLOAT_FROM_CHARS
			if constexpr (HasFloatFromChars<FloatT>::value)
			{
				attempted               = true;
				const char* const first = lexeme.data();
				const char* const last  = first + lexeme.size();
				FloatT            val   = 0;
				const auto        res   = std::from_chars(first, last, val);
				if (res.ec == std::errc::result_out_of_range)
				{
					// GCC 11 libstdc++ (PR102247) returns `result_out_of_range` for valid
					// nonzero binary64 subnormals such as `1e-308` and `5e-324`.
					out_of_range = true;
					return false;
				}
				if (res.ec != std::errc{} || res.ptr != last || !std::isfinite(val))
					return false;
				out_val = val;
				return true;
			}
#endif
			(void)lexeme;
			(void)out_val;
			attempted = false;
			return false;
		}

		template<typename FloatT>
		bool TryToCharsFloat(FloatT value, std::string& out_text)
		{
#if RHENIUM_LIBCPP_CAN_FLOAT_TO_CHARS
			if constexpr (HasFloatToChars<FloatT>::value)
			{
				char       buf[64];
				const auto res = std::to_chars(buf, buf + sizeof(buf), value);
				if (res.ec == std::errc{})
				{
					out_text.assign(buf, static_cast<std::size_t>(res.ptr - buf));
					return true;
				}
			}
#endif
			(void)value;
			(void)out_text;
			return false;
		}

		bool ParseValidatedFloat(std::string_view lexeme, double& out_val)
		{
			if (lexeme.empty())
				return false;
			double parsed       = 0.0;
			bool   attempted    = false;
			bool   out_of_range = false;
			if (TryFromCharsFloat<double>(lexeme, parsed, attempted, out_of_range))
			{
				out_val = parsed;
				return true;
			}
			if (attempted && !out_of_range)
				return false;

#if !defined(_WIN32)
			// C-locale `strtod_l` returns correctly rounded nonzero subnormals (e.g. `1e-308`,
			// `5e-324`) even while setting `errno = ERANGE`, covering both older Apple libc++
			// (no float `from_chars`) and GCC 11 libstdc++ PR102247 (subnormal `result_out_of_range`).
			char        stack_buf[128];
			std::string heap_buf;
			const char* cstr = nullptr;
			if (lexeme.size() < sizeof(stack_buf))
			{
				std::memcpy(stack_buf, lexeme.data(), lexeme.size());
				stack_buf[lexeme.size()] = '\0';
				cstr                     = stack_buf;
			}
			else
			{
				heap_buf.assign(lexeme.data(), lexeme.size());
				cstr = heap_buf.c_str();
			}
			char* end = nullptr;
#if defined(__APPLE__)
			parsed = strtod_l(cstr, &end, nullptr);
#else
			struct CLocaleGuard
			{
				locale_t loc = static_cast<locale_t>(0);
				CLocaleGuard() noexcept : loc(newlocale(LC_NUMERIC_MASK, "C", static_cast<locale_t>(0))) {}
				~CLocaleGuard() noexcept
				{
					if (loc != static_cast<locale_t>(0))
						freelocale(loc);
				}
			};
			static const CLocaleGuard c_locale;
			if (c_locale.loc == static_cast<locale_t>(0))
				return false;
			parsed = strtod_l(cstr, &end, c_locale.loc);
#endif
			if (end != cstr + lexeme.size() || !std::isfinite(parsed))
				return false;
#else
			std::istringstream iss(std::string(lexeme.data(), lexeme.size()));
			iss.imbue(std::locale::classic());
			iss >> parsed;
			if (iss.fail() || !iss.eof() || !std::isfinite(parsed))
				return false;
#endif
			// Match `std::from_chars` underflow rejection when a nonzero mantissa underflows to 0.
			if (parsed == 0.0 && MantissaHasNonZeroDigit(lexeme))
				return false;
			out_val = parsed;
			return true;
		}

		std::string FormatFiniteDouble(double value)
		{
			if (value == 0.0)
				return std::signbit(value) ? "-0.0" : "0.0";

			std::string text;
			(void)TryToCharsFloat<double>(value, text);
			if (text.empty())
			{
				std::ostringstream oss;
				oss.imbue(std::locale::classic());
				oss << std::setprecision(std::numeric_limits<double>::max_digits10) << value;
				text = oss.str();
			}
			if (text.find('.') == std::string::npos && text.find('e') == std::string::npos
			    && text.find('E') == std::string::npos)
				text += ".0";
			return text;
		}

		bool ResolveTokenSpan(
			const JsonToken&    tok,
			std::string_view    input,
			const std::uint8_t* pool,
			std::size_t         pool_len,
			std::string_view&   out_span
		) noexcept
		{
			if (tok.flags == RHN_JSON_SRC_INPUT)
			{
				if (tok.a > input.size() || tok.b > input.size() - tok.a)
					return false;
				out_span = std::string_view(
					input.data() + static_cast<std::size_t>(tok.a),
					static_cast<std::size_t>(tok.b)
				);
				return true;
			}
			if (tok.flags == RHN_JSON_SRC_POOL)
			{
				if (tok.a > pool_len || tok.b > pool_len - tok.a)
					return false;
				out_span = std::string_view(
					reinterpret_cast<const char*>(pool + static_cast<std::size_t>(tok.a)),
					static_cast<std::size_t>(tok.b)
				);
				return true;
			}
			return false;
		}

		struct IndexedMember
		{
			JsonValue::Member member;
			std::size_t       ordinal = 0;
		};

		JsonValue::ObjectStorage CanonicalizeIndexedMembers(std::vector<IndexedMember>& items)
		{
			std::sort(
				items.begin(),
				items.end(),
				[](const IndexedMember& lhs, const IndexedMember& rhs)
				{
					if (lhs.member.key != rhs.member.key)
						return lhs.member.key < rhs.member.key;
					return lhs.ordinal < rhs.ordinal;
				}
			);
			JsonValue::ObjectStorage out;
			out.reserve(items.size());
			for (std::size_t i = 0; i < items.size(); ++i)
			{
				if (i + 1 < items.size() && items[i].member.key == items[i + 1].member.key)
					continue;
				out.push_back(std::move(items[i].member));
			}
			return out;
		}

		struct ParseFrame
		{
			bool                       is_object = false;
			JsonValue::ArrayStorage    array_items;
			std::vector<IndexedMember> object_items;
			std::string                pending_key;
			bool                       has_pending_key = false;
		};

		bool MaterializeFromTape(
			const JsonToken*    tokens,
			std::size_t         token_count,
			std::string_view    input,
			const std::uint8_t* pool,
			std::size_t         pool_len,
			std::size_t         initial_budget_used,
			std::size_t         max_dom_bytes,
			JsonValue&          out_root,
			JsonParseResult*    diag
		)
		{
			auto fail = [&](std::uint32_t code, std::size_t offset, std::string msg)
			{
				if (diag != nullptr)
				{
					diag->ok            = false;
					diag->error_code    = code;
					diag->error_offset  = offset;
					diag->error_message = std::move(msg);
				}
				return false;
			};

			if (initial_budget_used > max_dom_bytes)
				return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
			std::size_t used_dom_bytes = initial_budget_used;
			auto charge_dom = [&](std::size_t delta) -> bool
			{
				std::size_t next = 0;
				if (!CheckedAdd(used_dom_bytes, delta, next) || next > max_dom_bytes)
					return false;
				used_dom_bytes = next;
				return true;
			};

			std::vector<ParseFrame> stack;
			stack.reserve(8);
			bool has_root = false;

			auto attach_value = [&](JsonValue val) -> bool
			{
				if (stack.empty())
				{
					if (has_root)
						return false;
					out_root = std::move(val);
					has_root = true;
					return true;
				}
				ParseFrame& top = stack.back();
				if (top.is_object)
				{
					if (!top.has_pending_key)
						return false;
					const std::size_t ord = top.object_items.size();
					top.object_items.push_back(
						IndexedMember{
							JsonValue::Member{std::move(top.pending_key), std::move(val)},
							ord
						}
					);
					top.has_pending_key = false;
					return true;
				}
				top.array_items.push_back(std::move(val));
				return true;
			};

			// Charge the root value slot (array elements charge `sizeof(JsonValue)` on attachment;
			// object members charge `sizeof(JsonValue::Member)` on `TOK_KEY`).
			auto charge_slot_if_non_object_member = [&]() -> bool
			{
				if (!stack.empty() && stack.back().is_object)
					return true;
				return charge_dom(sizeof(JsonValue));
			};

			for (std::size_t i = 0; i < token_count; ++i)
			{
				const JsonToken& tok = tokens[i];
				switch (tok.tag)
				{
					case RHN_JSON_TOK_NULL:
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						if (!attach_value(JsonValue(nullptr)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					case RHN_JSON_TOK_BOOL:
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						if (!attach_value(JsonValue(tok.a != 0)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					case RHN_JSON_TOK_INT:
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						if (!attach_value(JsonValue(static_cast<std::int64_t>(tok.a))))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					case RHN_JSON_TOK_UINT:
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						if (!attach_value(JsonValue(tok.a)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					case RHN_JSON_TOK_FLOAT:
					{
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						std::string_view span;
						if (!ResolveTokenSpan(tok, input, pool, pool_len, span))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "invalid float span");
						double parsed = 0.0;
						if (!ParseValidatedFloat(span, parsed))
							return fail(
								RHN_JSON_ERR_INVALID_NUMBER,
								tok.flags == RHN_JSON_SRC_INPUT ? static_cast<std::size_t>(tok.a) : 0,
								"floating-point number out of IEEE 754 binary64 range"
							);
						if (!attach_value(JsonValue(parsed)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					}
					case RHN_JSON_TOK_STRING:
					{
						std::string_view span;
						if (!ResolveTokenSpan(tok, input, pool, pool_len, span))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "invalid string span");
						if (!charge_slot_if_non_object_member() || !charge_dom(span.size()))
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						if (!attach_value(JsonValue(std::string(span.data(), span.size()))))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					}
					case RHN_JSON_TOK_KEY:
					{
						if (stack.empty() || !stack.back().is_object || stack.back().has_pending_key)
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "misplaced object key");
						std::string_view span;
						if (!ResolveTokenSpan(tok, input, pool, pool_len, span))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "invalid key span");
						// Account for simultaneous `IndexedMember` staging and canonical
						// `JsonValue::Member` storage during `CanonicalizeIndexedMembers`.
						if (!charge_dom(sizeof(IndexedMember) + sizeof(JsonValue::Member))
						    || !charge_dom(span.size()))
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						stack.back().pending_key.assign(span.data(), span.size());
						stack.back().has_pending_key = true;
						break;
					}
					case RHN_JSON_TOK_ARRAY_BEGIN:
					{
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						ParseFrame frame;
						frame.is_object = false;
						if (tok.a <= token_count)
							frame.array_items.reserve(static_cast<std::size_t>(tok.a));
						stack.push_back(std::move(frame));
						break;
					}
					case RHN_JSON_TOK_ARRAY_END:
					{
						if (stack.empty() || stack.back().is_object)
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "mismatched array end");
						JsonValue arr = JsonValue::Array(std::move(stack.back().array_items));
						stack.pop_back();
						if (!attach_value(std::move(arr)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					}
					case RHN_JSON_TOK_OBJECT_BEGIN:
					{
						if (!charge_slot_if_non_object_member())
							return fail(RHN_JSON_ERR_LIMIT_EXCEEDED, 0, "JSON DOM memory limit exceeded");
						ParseFrame frame;
						frame.is_object = true;
						if (tok.a <= token_count)
							frame.object_items.reserve(static_cast<std::size_t>(tok.a));
						stack.push_back(std::move(frame));
						break;
					}
					case RHN_JSON_TOK_OBJECT_END:
					{
						if (stack.empty() || !stack.back().is_object || stack.back().has_pending_key)
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "mismatched object end");
						JsonValue::ObjectStorage members =
							CanonicalizeIndexedMembers(stack.back().object_items);
						stack.pop_back();
						JsonValue obj = JsonTapeHelper::MakeSortedObject(std::move(members));
						if (!attach_value(std::move(obj)))
							return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "malformed token tape");
						break;
					}
					default:
						return fail(RHN_JSON_ERR_MALFORMED_TAPE, i, "unknown token tag");
				}
			}

			if (!stack.empty() || !has_root)
				return fail(RHN_JSON_ERR_MALFORMED_TAPE, token_count, "incomplete token tape");
			return true;
		}

		struct FlattenFrame
		{
			const JsonValue* container     = nullptr;
			std::size_t      begin_tok_idx = 0;
			std::size_t      next_child    = 0;
			bool             is_object     = false;
		};

		void FlattenToTape(
			const JsonValue&           root,
			std::vector<JsonToken>&    tokens,
			std::vector<std::uint8_t>& pool
		)
		{
			auto push_token = [&](JsonToken tok)
			{
				if (tokens.size() >= RHN_JSON_MAX_TOKENS)
					throw JsonError("JSON serialization exceeded maximum token limit");
				tokens.push_back(tok);
			};

			auto append_pool = [&](std::string_view bytes, std::uint64_t& off, std::uint64_t& len)
			{
				if (bytes.size() > RHN_JSON_MAX_OUTPUT_BYTES
				    || pool.size() > RHN_JSON_MAX_OUTPUT_BYTES - bytes.size())
					throw JsonError("JSON serialization exceeded maximum output byte limit");
				off = static_cast<std::uint64_t>(pool.size());
				len = static_cast<std::uint64_t>(bytes.size());
				if (!bytes.empty())
				{
					const auto* raw = reinterpret_cast<const std::uint8_t*>(bytes.data());
					pool.insert(pool.end(), raw, raw + bytes.size());
				}
			};

			std::vector<FlattenFrame> stack;
			stack.reserve(16);

			auto emit_value = [&](const JsonValue& val)
			{
				if (val.IsNull())
				{
					push_token(JsonToken{RHN_JSON_TOK_NULL, 0, 0, 0});
				}
				else if (val.IsBool())
				{
					push_token(JsonToken{RHN_JSON_TOK_BOOL, 0, val.AsBool() ? 1u : 0u, 0});
				}
				else if (val.IsInt64())
				{
					push_token(
						JsonToken{
							RHN_JSON_TOK_INT,
							0,
							static_cast<std::uint64_t>(val.AsInt64()),
							0
						}
					);
				}
				else if (val.IsUInt64())
				{
					const std::uint64_t uv = val.AsUInt64();
					if (uv <= static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))
						push_token(JsonToken{RHN_JSON_TOK_INT, 0, uv, 0});
					else
						push_token(JsonToken{RHN_JSON_TOK_UINT, 0, uv, 0});
				}
				else if (val.IsFloat())
				{
					const double d = val.AsDouble();
					if (!std::isfinite(d))
					{
						push_token(JsonToken{RHN_JSON_TOK_NULL, 0, 0, 0});
					}
					else
					{
						const std::string formatted = FormatFiniteDouble(d);
						std::uint64_t     off       = 0;
						std::uint64_t     len       = 0;
						append_pool(formatted, off, len);
						push_token(JsonToken{RHN_JSON_TOK_FLOAT, RHN_JSON_SRC_POOL, off, len});
					}
				}
				else if (val.IsString())
				{
					std::uint64_t off = 0;
					std::uint64_t len = 0;
					append_pool(val.AsString(), off, len);
					push_token(JsonToken{RHN_JSON_TOK_STRING, RHN_JSON_SRC_POOL, off, len});
				}
				else if (val.IsArray())
				{
					if (stack.size() >= RHN_JSON_MAX_DEPTH)
						throw JsonError("JSON serialization exceeded maximum nesting depth (64)");
					const std::size_t begin_idx = tokens.size();
					push_token(JsonToken{RHN_JSON_TOK_ARRAY_BEGIN, 0, 0, 0});
					stack.push_back(FlattenFrame{&val, begin_idx, 0, false});
				}
				else if (val.IsObject())
				{
					if (stack.size() >= RHN_JSON_MAX_DEPTH)
						throw JsonError("JSON serialization exceeded maximum nesting depth (64)");
					const std::size_t begin_idx = tokens.size();
					push_token(JsonToken{RHN_JSON_TOK_OBJECT_BEGIN, 0, 0, 0});
					stack.push_back(FlattenFrame{&val, begin_idx, 0, true});
				}
			};

			emit_value(root);

			while (!stack.empty())
			{
				FlattenFrame& frame = stack.back();
				if (!frame.is_object)
				{
					const auto& arr = frame.container->AsArray();
					if (frame.next_child < arr.size())
					{
						const std::size_t idx = frame.next_child++;
						emit_value(arr[idx]);
					}
					else
					{
						const std::size_t begin_idx = frame.begin_tok_idx;
						const std::size_t end_idx   = tokens.size();
						tokens[begin_idx].a         = static_cast<std::uint64_t>(arr.size());
						tokens[begin_idx].b         = static_cast<std::uint64_t>(end_idx);
						push_token(
							JsonToken{
								RHN_JSON_TOK_ARRAY_END,
								0,
								static_cast<std::uint64_t>(begin_idx),
								0
							}
						);
						stack.pop_back();
					}
				}
				else
				{
					const auto& obj = frame.container->AsObject();
					if (frame.next_child < obj.size())
					{
						const std::size_t idx = frame.next_child++;
						std::uint64_t     off = 0;
						std::uint64_t     len = 0;
						append_pool(obj[idx].key, off, len);
						push_token(JsonToken{RHN_JSON_TOK_KEY, RHN_JSON_SRC_POOL, off, len});
						emit_value(obj[idx].value);
					}
					else
					{
						const std::size_t begin_idx = frame.begin_tok_idx;
						const std::size_t end_idx   = tokens.size();
						tokens[begin_idx].a         = static_cast<std::uint64_t>(obj.size());
						tokens[begin_idx].b         = static_cast<std::uint64_t>(end_idx);
						push_token(
							JsonToken{
								RHN_JSON_TOK_OBJECT_END,
								0,
								static_cast<std::uint64_t>(begin_idx),
								0
							}
						);
						stack.pop_back();
					}
				}
			}
		}
	}  // namespace

	bool JsonValue::Member::operator==(const Member& other) const
	{
		return key == other.key && value == other.value;
	}

	JsonValue::JsonValue() noexcept                         = default;
	JsonValue::JsonValue(const JsonValue&)                  = default;
	JsonValue::JsonValue(JsonValue&&) noexcept              = default;

	JsonValue& JsonValue::operator=(const JsonValue& other)
	{
		if (this != &other)
		{
			JsonValue copy(other);
			m_data.swap(copy.m_data);
		}
		return *this;
	}

	JsonValue& JsonValue::operator=(JsonValue&& other) noexcept
	{
		if (this != &other)
		{
			JsonValue moved(std::move(other));
			m_data.swap(moved.m_data);
		}
		return *this;
	}

	JsonValue::~JsonValue()                                 = default;

	JsonValue::JsonValue(std::nullptr_t) noexcept : m_data(nullptr) {}
	JsonValue::JsonValue(bool value) noexcept : m_data(value) {}
	JsonValue::JsonValue(double value) noexcept : m_data(value) {}

	JsonValue::JsonValue(UnsignedTag, std::uint64_t value) noexcept
		: m_data(
			  value <= static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max())
				  ? decltype(m_data)(
						std::in_place_type<std::int64_t>,
						static_cast<std::int64_t>(value)
					)
				  : decltype(m_data)(std::in_place_type<std::uint64_t>, value)
		  )
	{}

	JsonValue::JsonValue(const char* value)
	{
		if (value == nullptr)
			throw JsonError("cannot construct JSON string from null pointer");
		m_data.emplace<std::string>(value);
	}

	JsonValue::JsonValue(std::string_view value)
		: m_data(std::in_place_type<std::string>, value.data(), value.size())
	{}

	JsonValue::JsonValue(std::string value) noexcept : m_data(std::move(value)) {}

	JsonValue::JsonValue(std::initializer_list<Member> members)
	{
		std::vector<Member> owned;
		owned.reserve(members.size());
		for (const Member& m: members)
			owned.push_back(m);
		m_data = CanonicalizeMembers(std::move(owned));
	}

	JsonValue::ObjectStorage JsonValue::CanonicalizeMembers(std::vector<Member> members)
	{
		std::vector<IndexedMember> indexed;
		indexed.reserve(members.size());
		for (std::size_t i = 0; i < members.size(); ++i)
			indexed.push_back(IndexedMember{std::move(members[i]), i});
		return CanonicalizeIndexedMembers(indexed);
	}

	JsonValue JsonValue::FromSortedObject(ObjectStorage members) noexcept
	{
		JsonValue v;
		v.m_data = std::move(members);
		return v;
	}

	JsonValue JsonValue::Object()
	{
		JsonValue v;
		v.m_data.emplace<ObjectStorage>();
		return v;
	}

	JsonValue JsonValue::Object(std::vector<Member> members)
	{
		JsonValue v;
		v.m_data = CanonicalizeMembers(std::move(members));
		return v;
	}

	JsonValue JsonValue::Array()
	{
		JsonValue v;
		v.m_data.emplace<ArrayStorage>();
		return v;
	}

	JsonValue JsonValue::Array(std::initializer_list<JsonValue> elements)
	{
		JsonValue v;
		v.m_data.emplace<ArrayStorage>(elements);
		return v;
	}

	JsonValue JsonValue::Array(std::vector<JsonValue> elements)
	{
		JsonValue v;
		v.m_data = std::move(elements);
		return v;
	}

	std::optional<JsonValue> JsonValue::TryParse(
		std::string_view       input,
		JsonParseResult*       diag,
		const JsonParseLimits& limits
	)
	{
		auto fail = [&](std::uint32_t code, std::size_t offset, std::string msg)
		{
			if (diag != nullptr)
			{
				diag->ok            = false;
				diag->error_code    = code;
				diag->error_offset  = offset;
				diag->error_message = std::move(msg);
			}
			return std::optional<JsonValue>{};
		};

		const std::size_t hard_max_in =
			std::min<std::size_t>(limits.max_input_bytes, RHN_JSON_MAX_INPUT_BYTES);
		if (input.size() > hard_max_in)
			return fail(
				RHN_JSON_ERR_LIMIT_EXCEEDED,
				hard_max_in,
				"JSON input exceeds configured byte limit"
			);

		const std::size_t hard_max_toks =
			std::min<std::size_t>(limits.max_tokens, RHN_JSON_MAX_TOKENS);
		const std::uint32_t eff_depth =
			(limits.max_depth == 0 || limits.max_depth > RHN_JSON_MAX_DEPTH)
				? RHN_JSON_MAX_DEPTH
				: limits.max_depth;

		std::uint8_t        empty_in_sentinel = 0;
		const std::uint8_t* in_ptr =
			input.empty() ? &empty_in_sentinel
						  : reinterpret_cast<const std::uint8_t*>(input.data());

		JsonToken    stack_toks[128];
		std::uint8_t stack_pool[4096];
		JsonParseInfo info{};

		std::uint32_t rc = rhn_json_parse(
			in_ptr,
			input.size(),
			stack_toks,
			128,
			stack_pool,
			4096,
			eff_depth,
			&info
		);

		auto check_budget = [&](const JsonParseInfo& pi) -> bool
		{
			if (pi.token_count > hard_max_toks)
				return false;
			std::size_t tape_bytes = 0;
			std::size_t dom_bytes  = 0;
			std::size_t sum1       = 0;
			std::size_t total      = 0;
			if (!CheckedMul(pi.token_count, sizeof(JsonToken), tape_bytes)
			    || !CheckedMul(pi.token_count, sizeof(JsonValue), dom_bytes)
			    || !CheckedAdd(tape_bytes, pi.string_bytes, sum1)
			    || !CheckedAdd(sum1, dom_bytes, total))
				return false;
			return total <= limits.max_dom_bytes;
		};

		std::vector<JsonToken>    heap_toks;
		std::vector<std::uint8_t> heap_pool;
		const JsonToken*          final_toks     = stack_toks;
		std::size_t               final_tok_cnt  = info.token_count;
		const std::uint8_t*       final_pool     = stack_pool;
		std::size_t               final_pool_len = info.string_bytes;

		if (rc == RHN_JSON_ERR_BUF_TOO_SMALL)
		{
			if (!check_budget(info))
				return fail(
					RHN_JSON_ERR_LIMIT_EXCEEDED,
					0,
					"JSON document exceeds configured token or DOM memory limit"
				);

			heap_toks.resize(info.token_count);
			heap_pool.resize(info.string_bytes);
			JsonToken    empty_tok_sentinel{};
			std::uint8_t empty_pool_sentinel = 0;
			JsonParseInfo info2{};

			rc = rhn_json_parse(
				in_ptr,
				input.size(),
				heap_toks.empty() ? &empty_tok_sentinel : heap_toks.data(),
				heap_toks.size(),
				heap_pool.empty() ? &empty_pool_sentinel : heap_pool.data(),
				heap_pool.size(),
				eff_depth,
				&info2
			);
			if (rc != RHN_JSON_OK || info2.token_count != info.token_count
			    || info2.string_bytes != info.string_bytes)
				return fail(
					rc == RHN_JSON_OK ? RHN_JSON_ERR_MALFORMED_TAPE : rc,
					info2.error_offset,
					"JSON parser retry mismatch"
				);
			final_toks     = heap_toks.data();
			final_tok_cnt  = info2.token_count;
			final_pool     = heap_pool.data();
			final_pool_len = info2.string_bytes;
		}
		else if (rc != RHN_JSON_OK)
		{
			return fail(rc, info.error_offset, StatusMessage(rc));
		}
		else
		{
			if (!check_budget(info))
				return fail(
					RHN_JSON_ERR_LIMIT_EXCEEDED,
					0,
					"JSON document exceeds configured token or DOM memory limit"
				);
		}

		if (limits.require_object_root)
		{
			if (final_tok_cnt == 0 || final_toks[0].tag != RHN_JSON_TOK_OBJECT_BEGIN)
				return fail(RHN_JSON_ERR_UNEXPECTED_TOKEN, 0, "expected JSON object root");
		}

		std::size_t tape_bytes          = 0;
		std::size_t initial_budget_used = 0;
		if (!CheckedMul(final_tok_cnt, sizeof(JsonToken), tape_bytes)
		    || !CheckedAdd(tape_bytes, final_pool_len, initial_budget_used))
			return fail(
				RHN_JSON_ERR_LIMIT_EXCEEDED,
				0,
				"JSON document exceeds configured token or DOM memory limit"
			);

		JsonValue root;
		if (!MaterializeFromTape(
				final_toks,
				final_tok_cnt,
				input,
				final_pool,
				final_pool_len,
				initial_budget_used,
				limits.max_dom_bytes,
				root,
				diag
			))
			return std::nullopt;

		if (diag != nullptr)
		{
			diag->ok           = true;
			diag->error_code   = RHN_JSON_OK;
			diag->error_offset = 0;
			diag->error_message.clear();
		}
		return root;
	}

	JsonValue JsonValue::Parse(std::string_view input, const JsonParseLimits& limits)
	{
		JsonParseResult diag;
		auto            parsed = TryParse(input, &diag, limits);
		if (!parsed)
		{
			throw JsonError(
				"JSON parse error at offset " + std::to_string(diag.error_offset) + ": "
				+ diag.error_message
			);
		}
		return std::move(*parsed);
	}

	std::string JsonValue::Dump(JsonUtf8Mode utf8_mode) const
	{
		std::vector<JsonToken>    tokens;
		std::vector<std::uint8_t> pool;
		tokens.reserve(32);
		pool.reserve(128);
		FlattenToTape(*this, tokens, pool);

		const std::uint32_t flags = utf8_mode == JsonUtf8Mode::ReplaceInvalid
		                              ? RHN_JSON_WRITE_REPLACE_INVALID_UTF8
		                              : RHN_JSON_WRITE_STRICT_UTF8;

		JsonToken    empty_tok_sentinel{};
		std::uint8_t empty_in_sentinel   = 0;
		std::uint8_t empty_pool_sentinel = 0;
		std::uint8_t stack_out[4096];
		JsonWriteInfo info{};

		const JsonToken*    tok_ptr  = tokens.empty() ? &empty_tok_sentinel : tokens.data();
		const std::uint8_t* pool_ptr = pool.empty() ? &empty_pool_sentinel : pool.data();

		std::uint32_t rc = rhn_json_serialize(
			tok_ptr,
			tokens.size(),
			&empty_in_sentinel,
			0,
			pool_ptr,
			pool.size(),
			flags,
			stack_out,
			sizeof(stack_out),
			&info
		);

		if (rc == RHN_JSON_OK)
			return std::string(reinterpret_cast<const char*>(stack_out), info.bytes_written);

		if (rc == RHN_JSON_ERR_BUF_TOO_SMALL)
		{
			std::string   out(info.bytes_needed, '\0');
			std::uint8_t  empty_out_sentinel = 0;
			std::uint8_t* out_ptr =
				out.empty() ? &empty_out_sentinel : reinterpret_cast<std::uint8_t*>(out.data());
			JsonWriteInfo info2{};
			rc = rhn_json_serialize(
				tok_ptr,
				tokens.size(),
				&empty_in_sentinel,
				0,
				pool_ptr,
				pool.size(),
				flags,
				out_ptr,
				out.size(),
				&info2
			);
			if (rc == RHN_JSON_OK && info2.bytes_written == out.size())
				return out;
			throw JsonError(
				"JSON serialize retry failed (code " + std::to_string(rc) + "): "
				+ StatusMessage(rc)
			);
		}

		throw JsonError(
			"JSON serialize error at token " + std::to_string(info.error_index) + " (byte "
			+ std::to_string(info.error_byte) + "): " + StatusMessage(rc)
		);
	}

	std::string JsonValue::DumpReplaceInvalidUtf8() const
	{
		return Dump(JsonUtf8Mode::ReplaceInvalid);
	}

	bool JsonValue::IsNull() const noexcept { return std::holds_alternative<std::nullptr_t>(m_data); }
	bool JsonValue::IsBool() const noexcept { return std::holds_alternative<bool>(m_data); }
	bool JsonValue::IsInt64() const noexcept { return std::holds_alternative<std::int64_t>(m_data); }

	bool JsonValue::IsUInt64() const noexcept
	{
		if (std::holds_alternative<std::uint64_t>(m_data))
			return true;
		if (const auto* iv = std::get_if<std::int64_t>(&m_data))
			return *iv >= 0;
		return false;
	}

	bool JsonValue::IsInteger() const noexcept
	{
		return std::holds_alternative<std::int64_t>(m_data)
		    || std::holds_alternative<std::uint64_t>(m_data);
	}

	bool JsonValue::IsFloat() const noexcept { return std::holds_alternative<double>(m_data); }
	bool JsonValue::IsNumber() const noexcept { return IsInteger() || IsFloat(); }
	bool JsonValue::IsString() const noexcept { return std::holds_alternative<std::string>(m_data); }
	bool JsonValue::IsArray() const noexcept { return std::holds_alternative<ArrayStorage>(m_data); }
	bool JsonValue::IsObject() const noexcept { return std::holds_alternative<ObjectStorage>(m_data); }

	bool JsonValue::AsBool() const
	{
		if (const auto* v = std::get_if<bool>(&m_data))
			return *v;
		throw JsonError("JSON value is not a boolean");
	}

	int JsonValue::AsInt() const { return Get<int>(); }

	std::int64_t JsonValue::AsInt64() const
	{
		if (const auto* v = std::get_if<std::int64_t>(&m_data))
			return *v;
		if (const auto* uv = std::get_if<std::uint64_t>(&m_data))
		{
			if (*uv <= static_cast<std::uint64_t>(std::numeric_limits<std::int64_t>::max()))
				return static_cast<std::int64_t>(*uv);
			throw JsonError("JSON unsigned integer overflows int64_t");
		}
		throw JsonError("JSON value is not an integer");
	}

	std::uint64_t JsonValue::AsUInt64() const
	{
		if (const auto* uv = std::get_if<std::uint64_t>(&m_data))
			return *uv;
		if (const auto* iv = std::get_if<std::int64_t>(&m_data))
		{
			if (*iv < 0)
				throw JsonError("JSON signed integer is negative");
			return static_cast<std::uint64_t>(*iv);
		}
		throw JsonError("JSON value is not an unsigned integer");
	}

	std::size_t JsonValue::AsSizeT() const { return Get<std::size_t>(); }

	double JsonValue::AsDouble() const
	{
		if (const auto* d = std::get_if<double>(&m_data))
			return *d;
		if (const auto* iv = std::get_if<std::int64_t>(&m_data))
			return static_cast<double>(*iv);
		if (const auto* uv = std::get_if<std::uint64_t>(&m_data))
			return static_cast<double>(*uv);
		throw JsonError("JSON value is not a number");
	}

	const std::string& JsonValue::AsString() const
	{
		if (const auto* s = std::get_if<std::string>(&m_data))
			return *s;
		throw JsonError("JSON value is not a string");
	}

	const JsonValue::ArrayStorage& JsonValue::AsArray() const
	{
		if (const auto* a = std::get_if<ArrayStorage>(&m_data))
			return *a;
		throw JsonError("JSON value is not an array");
	}

	JsonValue::ArrayStorage& JsonValue::AsArray()
	{
		if (auto* a = std::get_if<ArrayStorage>(&m_data))
			return *a;
		throw JsonError("JSON value is not an array");
	}

	const JsonValue::ObjectStorage& JsonValue::AsObject() const
	{
		if (const auto* o = std::get_if<ObjectStorage>(&m_data))
			return *o;
		throw JsonError("JSON value is not an object");
	}

	const JsonValue* JsonValue::FindMember(std::string_view key) const noexcept
	{
		const auto* obj = std::get_if<ObjectStorage>(&m_data);
		if (obj == nullptr)
			return nullptr;
		const auto it = std::lower_bound(
			obj->begin(),
			obj->end(),
			key,
			[](const Member& m, std::string_view k) { return m.key < k; }
		);
		if (it != obj->end() && it->key == key)
			return &it->value;
		return nullptr;
	}

	JsonValue* JsonValue::FindMember(std::string_view key) noexcept
	{
		auto* obj = std::get_if<ObjectStorage>(&m_data);
		if (obj == nullptr)
			return nullptr;
		const auto it = std::lower_bound(
			obj->begin(),
			obj->end(),
			key,
			[](const Member& m, std::string_view k) { return m.key < k; }
		);
		if (it != obj->end() && it->key == key)
			return &it->value;
		return nullptr;
	}

	bool JsonValue::Contains(std::string_view key) const noexcept
	{
		return FindMember(key) != nullptr;
	}

	const JsonValue& JsonValue::At(std::string_view key) const
	{
		if (!IsObject())
			throw JsonError("JSON value is not an object");
		const JsonValue* found = FindMember(key);
		if (found == nullptr)
			throw JsonError("JSON object missing key `" + std::string(key) + "`");
		return *found;
	}

	JsonValue& JsonValue::At(std::string_view key)
	{
		if (!IsObject())
			throw JsonError("JSON value is not an object");
		JsonValue* found = FindMember(key);
		if (found == nullptr)
			throw JsonError("JSON object missing key `" + std::string(key) + "`");
		return *found;
	}

	const JsonValue& JsonValue::operator[](std::string_view key) const { return At(key); }

	JsonValue& JsonValue::operator[](std::string_view key)
	{
		if (IsNull())
			m_data.emplace<ObjectStorage>();
		auto* obj = std::get_if<ObjectStorage>(&m_data);
		if (obj == nullptr)
			throw JsonError("JSON value is not an object");
		const auto it = std::lower_bound(
			obj->begin(),
			obj->end(),
			key,
			[](const Member& m, std::string_view k) { return m.key < k; }
		);
		if (it != obj->end() && it->key == key)
			return it->value;
		return obj->insert(it, Member{std::string(key), JsonValue()})->value;
	}

	const JsonValue& JsonValue::operator[](std::size_t index) const
	{
		const auto& arr = AsArray();
		if (index >= arr.size())
			throw JsonError("JSON array index out of bounds");
		return arr[index];
	}

	JsonValue& JsonValue::operator[](std::size_t index)
	{
		auto& arr = AsArray();
		if (index >= arr.size())
			throw JsonError("JSON array index out of bounds");
		return arr[index];
	}

	std::string JsonValue::Value(std::string_view key, const char* default_value) const
	{
		return Value(key, std::string_view(default_value ? default_value : ""));
	}

	std::string JsonValue::Value(std::string_view key, std::string_view default_value) const
	{
		if (!IsObject())
			throw JsonError("JSON value is not an object");
		const JsonValue* found = FindMember(key);
		if (found == nullptr)
			return std::string(default_value.data(), default_value.size());
		return found->AsString();
	}

	std::string JsonValue::Value(std::string_view key, std::string default_value) const
	{
		if (!IsObject())
			throw JsonError("JSON value is not an object");
		const JsonValue* found = FindMember(key);
		if (found == nullptr)
			return default_value;
		return found->AsString();
	}

	JsonValue JsonValue::Value(std::string_view key, JsonValue default_value) const
	{
		if (!IsObject())
			throw JsonError("JSON value is not an object");
		const JsonValue* found = FindMember(key);
		if (found == nullptr)
			return default_value;
		return *found;
	}

	bool JsonValue::Empty() const
	{
		if (IsNull())
			return true;
		if (const auto* a = std::get_if<ArrayStorage>(&m_data))
			return a->empty();
		if (const auto* o = std::get_if<ObjectStorage>(&m_data))
			return o->empty();
		if (const auto* s = std::get_if<std::string>(&m_data))
			return s->empty();
		throw JsonError("JSON value does not have emptiness");
	}

	std::size_t JsonValue::Size() const
	{
		if (IsNull())
			return 0;
		if (const auto* a = std::get_if<ArrayStorage>(&m_data))
			return a->size();
		if (const auto* o = std::get_if<ObjectStorage>(&m_data))
			return o->size();
		if (const auto* s = std::get_if<std::string>(&m_data))
			return s->size();
		throw JsonError("JSON value does not have size");
	}

	const JsonValue& JsonValue::Front() const
	{
		const auto& arr = AsArray();
		if (arr.empty())
			throw JsonError("JSON array is empty");
		return arr.front();
	}

	JsonValue& JsonValue::Front()
	{
		auto& arr = AsArray();
		if (arr.empty())
			throw JsonError("JSON array is empty");
		return arr.front();
	}

	const JsonValue& JsonValue::Back() const
	{
		const auto& arr = AsArray();
		if (arr.empty())
			throw JsonError("JSON array is empty");
		return arr.back();
	}

	JsonValue& JsonValue::Back()
	{
		auto& arr = AsArray();
		if (arr.empty())
			throw JsonError("JSON array is empty");
		return arr.back();
	}

	void JsonValue::PushBack(JsonValue element)
	{
		if (IsNull())
			m_data.emplace<ArrayStorage>();
		AsArray().push_back(std::move(element));
	}

	bool operator==(const JsonValue& lhs, const JsonValue& rhs)
	{
		return lhs.m_data == rhs.m_data;
	}

	bool operator!=(const JsonValue& lhs, const JsonValue& rhs) { return !(lhs == rhs); }

	std::ostream& operator<<(std::ostream& os, const JsonValue& value)
	{
		try
		{
			return os << value.DumpReplaceInvalidUtf8();
		}
		catch (const JsonError&)
		{
			return os << "<unserializable JsonValue>";
		}
	}
}  // namespace Rhenium
