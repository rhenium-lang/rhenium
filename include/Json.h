#pragma once

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <iosfwd>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <variant>
#include <vector>

namespace Rhenium
{
	class JsonError final : public std::runtime_error
	{
	public:
		using std::runtime_error::runtime_error;
	};

	enum class JsonUtf8Mode : std::uint8_t
	{
		Strict         = 0,
		ReplaceInvalid = 1,
	};

	struct JsonParseLimits
	{
		std::size_t   max_input_bytes     = 64u * 1024u * 1024u;
		std::uint32_t max_depth           = 64u;
		std::size_t   max_tokens          = 16u * 1024u * 1024u;
		std::size_t   max_dom_bytes       = 256u * 1024u * 1024u;
		bool          require_object_root = false;
	};

	struct JsonParseResult
	{
		bool          ok           = false;
		std::uint32_t error_code   = 0;
		std::size_t   error_offset = 0;
		std::string   error_message;
	};

	class JsonValue
	{
	public:
		struct Member;
		using ArrayStorage  = std::vector<JsonValue>;
		using ObjectStorage = std::vector<Member>;  // Canonically sorted by bytewise UTF-8 `key`

		// Declared here and defined after `Member` is complete (C++17 N4510).
		JsonValue() noexcept;
		JsonValue(const JsonValue&);
		JsonValue(JsonValue&&) noexcept;
		JsonValue& operator=(const JsonValue&);
		JsonValue& operator=(JsonValue&&) noexcept;
		~JsonValue();

		JsonValue(std::nullptr_t) noexcept;
		JsonValue(bool value) noexcept;

		template<
			typename T,
			std::enable_if_t<std::is_integral_v<T> && std::is_signed_v<T>, int> = 0>
		JsonValue(T value) noexcept
			: m_data(std::in_place_type<std::int64_t>, static_cast<std::int64_t>(value))
		{}

		template<
			typename T,
			std::enable_if_t<
				std::is_integral_v<T> && std::is_unsigned_v<T> && !std::is_same_v<T, bool>,
				int> = 0>
		JsonValue(T value) noexcept
			: JsonValue(UnsignedTag{}, static_cast<std::uint64_t>(value))
		{}

		JsonValue(double value) noexcept;
		JsonValue(const char* value);
		JsonValue(std::string_view value);
		JsonValue(std::string value) noexcept;

		// Object-only implicit initializer list; arrays remain explicit via `JsonValue::Array(...)`.
		JsonValue(std::initializer_list<Member> members);

		static JsonValue Object();
		static JsonValue Object(std::vector<Member> members);
		static JsonValue Array();
		static JsonValue Array(std::initializer_list<JsonValue> elements);
		static JsonValue Array(std::vector<JsonValue> elements);

		static std::optional<JsonValue> TryParse(
			std::string_view       input,
			JsonParseResult*       diag   = nullptr,
			const JsonParseLimits& limits = {}
		);
		static JsonValue Parse(std::string_view input, const JsonParseLimits& limits = {});

		std::string Dump(JsonUtf8Mode utf8_mode = JsonUtf8Mode::Strict) const;
		std::string DumpReplaceInvalidUtf8() const;

		// Type predicates (canonical integer partition: [INT64_MIN..INT64_MAX] -> int64_t,
		// [INT64_MAX+1..UINT64_MAX] -> uint64_t).
		bool IsNull() const noexcept;
		bool IsBool() const noexcept;
		bool IsInt64() const noexcept;
		bool IsUInt64() const noexcept;
		bool IsInteger() const noexcept;
		bool IsFloat() const noexcept;
		bool IsNumber() const noexcept;
		bool IsString() const noexcept;
		bool IsArray() const noexcept;
		bool IsObject() const noexcept;

		// Checked extractors (throw JsonError on type or range mismatch).
		bool                 AsBool() const;
		int                  AsInt() const;
		std::int64_t         AsInt64() const;
		std::uint64_t        AsUInt64() const;
		std::size_t          AsSizeT() const;
		double               AsDouble() const;
		const std::string&   AsString() const;
		const ArrayStorage&  AsArray() const;
		ArrayStorage&        AsArray();
		const ObjectStorage& AsObject() const;

		template<typename T>
		T Get() const
		{
			if constexpr (std::is_reference_v<T>)
			{
				if constexpr (std::is_same_v<T, const JsonValue&>)
					return *this;
				else if constexpr (std::is_same_v<T, const std::string&>)
					return AsString();
				else if constexpr (std::is_same_v<T, const ArrayStorage&>)
					return AsArray();
				else if constexpr (std::is_same_v<T, const ObjectStorage&>)
					return AsObject();
				else
					static_assert(
						std::is_same_v<T, void>,
						"JsonValue::Get<T>() only supports const references to stored DOM types"
					);
			}
			else
			{
				using Decayed = std::decay_t<T>;
				if constexpr (std::is_same_v<Decayed, JsonValue>)
				{
					return *this;
				}
				else if constexpr (std::is_same_v<Decayed, bool>)
				{
					return AsBool();
				}
				else if constexpr (std::is_same_v<Decayed, std::string>)
				{
					return AsString();
				}
				else if constexpr (std::is_floating_point_v<Decayed>)
				{
					const double  d   = AsDouble();
					const Decayed out = static_cast<Decayed>(d);
					if ((std::isfinite(d) && !std::isfinite(out))
					    || (d != 0.0 && out == Decayed{0}))
						throw JsonError("JSON number out of range for requested floating-point type");
					return out;
				}
				else if constexpr (std::is_integral_v<Decayed> && std::is_signed_v<Decayed>)
				{
					const std::int64_t v = AsInt64();
					if (v < static_cast<std::int64_t>(std::numeric_limits<Decayed>::min())
					    || v > static_cast<std::int64_t>(std::numeric_limits<Decayed>::max()))
						throw JsonError("JSON integer out of range for requested signed type");
					return static_cast<Decayed>(v);
				}
				else if constexpr (std::is_integral_v<Decayed> && std::is_unsigned_v<Decayed>)
				{
					const std::uint64_t v = AsUInt64();
					if (v > static_cast<std::uint64_t>(std::numeric_limits<Decayed>::max()))
						throw JsonError("JSON integer out of range for requested unsigned type");
					return static_cast<Decayed>(v);
				}
				else
				{
					static_assert(std::is_same_v<Decayed, void>, "Unsupported JsonValue::Get<T> type");
				}
			}
		}

		// Object & array accessors.
		bool             Contains(std::string_view key) const noexcept;
		const JsonValue& At(std::string_view key) const;
		JsonValue&       At(std::string_view key);
		const JsonValue& operator[](std::string_view key) const;
		JsonValue&       operator[](std::string_view key);
		const JsonValue& operator[](std::size_t index) const;
		JsonValue&       operator[](std::size_t index);

		// Optional lookup: throws if `*this` is not an object or if key exists with incompatible
		// type; returns `default_value` when key is absent.
		std::string Value(std::string_view key, const char* default_value) const;
		std::string Value(std::string_view key, std::string_view default_value) const;
		std::string Value(std::string_view key, std::string default_value) const;
		JsonValue   Value(std::string_view key, JsonValue default_value) const;

		template<typename T>
		T Value(std::string_view key, T default_value) const
		{
			if (!IsObject())
				throw JsonError("JSON value is not an object");
			const JsonValue* found = FindMember(key);
			if (found == nullptr)
				return default_value;
			return found->Get<T>();
		}

		bool             Empty() const;
		std::size_t      Size() const;
		const JsonValue& Front() const;
		JsonValue&       Front();
		const JsonValue& Back() const;
		JsonValue&       Back();
		void             PushBack(JsonValue element);

		friend bool          operator==(const JsonValue& lhs, const JsonValue& rhs);
		friend bool          operator!=(const JsonValue& lhs, const JsonValue& rhs);
		friend std::ostream& operator<<(std::ostream& os, const JsonValue& value);

	private:
		struct UnsignedTag
		{};

		JsonValue(UnsignedTag, std::uint64_t value) noexcept;

		const JsonValue* FindMember(std::string_view key) const noexcept;
		JsonValue*       FindMember(std::string_view key) noexcept;

		static ObjectStorage CanonicalizeMembers(std::vector<Member> members);
		static JsonValue     FromSortedObject(ObjectStorage members) noexcept;
		friend struct JsonTapeHelper;

		std::variant<
			std::nullptr_t,
			bool,
			std::int64_t,
			std::uint64_t,
			double,
			std::string,
			ArrayStorage,
			ObjectStorage>
			m_data;
	};

	struct JsonValue::Member
	{
		std::string key;
		JsonValue   value;

		bool operator==(const Member& other) const;
	};
}  // namespace Rhenium
